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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (lf 4228259887) (lf 15101206733) (lf 17114783975)) (node (node (lf 87420906365063) (lf 1597608) (lf 87420906365063) (lf 87420906365063)) (lf 9076653868811560468630) (lf 1843297) (lf 141304358772929)) (node (node (lf 17044376608787) (lf 16644595832) (lf 17044376608787) (lf 17044376608787)) (lf 96111964126363120197550110) (lf 136905372803241) (lf 3473717)) (node (lf 10773132750418740527108) (lf 8486466157489704943750) (lf 141303419347153) (lf 3408231))) (node (node (node (lf 2483101701) (lf 100066161770526) (lf 2483101701) (lf 2483101701)) (lf 62126769446957) (lf 1998996) (lf 8389615707)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 8254906427) (lf 107598382910851810972958756) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 15033262176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260913) (lf 68727060930605) (lf 3522881)) (node (lf 96218610196615) (lf 1679555) (lf 1007715) (lf 3359091))) (node (node (node (lf 2617434119) (lf 12080021539) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 1794203) (lf 114852565098911132447113276)) (node (node (lf 810733704834072708) (lf 12214689846) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661785629) (lf 128108608413863) (lf 3293455)) (node (node (lf 6509830175) (lf 138553901154406) (lf 6509830175) (lf 6509830175)) (lf 565315) (lf 62129856897103) (lf 3178833)) (node (lf 15637749925) (lf 14027432133) (lf 2007157) (lf 3441021))) (node (node (node (lf 9731907719) (lf 15436374118) (lf 9731907719) (lf 9731907719)) (lf 11363716799950764785700) (lf 17114603735) (lf 141304358985967)) (node (node (lf 118208171532435) (lf 138551351017536) (lf 118208171532435) (lf 118208171532435)) (lf 1564735) (lf 136904835916005) (lf 3522847)) (node (lf 123708011454621) (lf 13758931077) (lf 9372026984762365821102) (lf 3342685)) (node (lf 1417261) (lf 16040714439) (lf 2007221) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 123709085556881) (lf 16577781943)) (node (node (lf 927837191354310790) (lf 15436415078) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953510057) (lf 15101206689) (lf 141304224686305)) (node (node (lf 10404369013426501156891) (lf 17047249022) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200686117047) (lf 909419) (lf 3408183)) (node (lf 125906229469349) (lf 14027366537) (lf 8892402629997261095088) (lf 3539303))) (node (node (node (lf 4630814725) (lf 117658348077086) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 5839052823) (lf 17114833147)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 9003074085041039229124) (lf 3318163)) (node (node (lf 846764701413179532) (lf 138553498501216) (lf 846764701413179532) (lf 846764701413179532)) (lf 11806208975238779502624) (lf 132507057823949) (lf 3342661)) (node (lf 127005875364007) (lf 1794255) (lf 679987) (lf 3252619))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 68725987057741) (lf 9445872513900345131196)) (node (node (lf 5838659603) (lf 138550679928886) (lf 5838659603) (lf 5838659603)) (lf 95509714830349899919622172) (lf 9076870068535266394278) (lf 3375385)) (node (node (lf 4362346525) (lf 16643981419) (lf 4362346525) (lf 4362346525)) (lf 1614019) (lf 69826438291535) (lf 3342675)) (node (lf 385069) (lf 1062963875027648652) (lf 8389566565) (lf 3359103))) (node (node (node (lf 11342585993) (lf 16107044899) (lf 11342585993) (lf 11342585993)) (lf 11363716799950764670996) (lf 17114603679) (lf 17249067199)) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (lf 35738356211759) (lf 16175145191) (lf 3227943)) (node (lf 1335331) (lf 47834057990151) (lf 62129856946225) (lf 3473761)) (node (lf 4094009381) (lf 1712209) (lf 8121147479) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 132506252353681) (lf 17249018103)) (node (node (lf 82209907429028706310520840) (lf 16644374648) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16711688373) (lf 6913040483) (lf 141303956250817)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 105015642808479) (lf 1958123) (lf 3522871)) (node (lf 6641602578041397330052) (lf 127556637982856) (lf 974965) (lf 3285391))) (node (node (node (lf 10000375941) (lf 10604077086) (lf 10000375941) (lf 10000375941)) (lf 106114751766697) (lf 991319) (lf 17114816699)) (node (node (lf 3557007381) (lf 139650057355316) (lf 3557007381) (lf 3557007381)) (lf 33539064504349) (lf 9003074085041038983332) (lf 3449251)) (node (node (lf 10805829783) (lf 15772450916) (lf 10805829783) (lf 10805829783)) (lf 12953575601) (lf 132507057627309) (lf 3293511)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 2007267) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 12839366271999406604316) (lf 1153060609204256956)) (node (node (lf 3691175943) (lf 117660629778496) (lf 3691175943) (lf 3691175943)) (lf 139100906021021) (lf 9076870067985174806694) (lf 3522841)) (node (node (lf 53330676293661) (lf 17046683755) (lf 53330676293661) (lf 53330676293661)) (lf 1459208065340948484) (lf 132507192058063) (lf 3539287)) (node (lf 1532077) (lf 7449731143) (lf 16712114405) (lf 3473791))) (node (node (node (lf 9887797121271134789636) (lf 16912449571) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 9002857884217955877012) (lf 17114521807) (lf 141304359002353)) (node (node (lf 963870386419851410) (lf 15435874371) (lf 963870386419851410) (lf 963870386419851410)) (lf 69823350956079) (lf 15638257833) (lf 3260715)) (node (lf 811043) (lf 14430101703) (lf 13577312605488510992464) (lf 3195235)) (node (lf 12685025453) (lf 62127843418129) (lf 8523800631) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 10603487262) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 12470404365078690807826) (lf 17249018089)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136352328237236) (lf 1876069) (lf 9482770506747171569856)) (node (node (lf 51131384569883) (lf 138552827412566) (lf 51131384569883) (lf 51131384569883)) (lf 9371810785588751548574) (lf 68727060930661) (lf 3375425)) (node (lf 56628540137479) (lf 745549) (lf 1007735) (lf 3441009))) (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 6241869907) (lf 14020088513050675347548)) (node (node (lf 12147925139) (lf 117659958689846) (lf 12147925139) (lf 12147925139)) (lf 35738221977629) (lf 108203214782563847118798886) (lf 3178761)) (node (node (lf 18144022470673) (lf 139653278580836) (lf 18144022470673) (lf 18144022470673)) (lf 12953460897) (lf 9298240007368015970476) (lf 3244363)) (node (lf 11342766217) (lf 6241755205) (lf 2056419) (lf 3219847))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (lf 6863008549520194945170) (lf 15101288663) (lf 1720444884832141374)) (node (node (lf 47832446984211) (lf 12885778496) (lf 47832446984211) (lf 47832446984211)) (lf 139100905971885) (lf 66528037642343) (lf 3440925)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 1876165) (lf 140203773452495) (lf 3195229)) (node (lf 1925295) (lf 1712335) (lf 2072821) (lf 86871082516496))) (node (node (node (lf 1171471) (lf 12080971828) (lf 1171471) (lf 1171471)) (lf 11437512784544503578646) (lf 1144037465285902494) (lf 141304358969569)) (node (node (lf 270359) (lf 1925315) (lf 270359) (lf 270359)) (lf 69823216705567) (lf 16712016101) (lf 3309873)) (node (lf 1859747) (lf 14430036103) (lf 13577312604388730732592) (lf 3424613)) (node (lf 15906349229) (lf 16174948559) (lf 17114800375) (lf 10940022812))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 3288719375) (lf 16174948557) (lf 17114783959)) (node (node (lf 96217938911367) (lf 14362673238) (lf 96217938911367) (lf 96217938911367)) (lf 12953510069) (lf 6510321745) (lf 141304224751857)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 96114251522628260181950494) (lf 16175145129) (lf 3506485)) (node (lf 10773348923200854310916) (lf 14027382981) (lf 141303419117745) (lf 3424615))) (node (node (node (lf 4630585349) (lf 105563719991326) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 16376168596) (lf 8389615675)) (node (node (lf 82814444134824463330082835) (lf 125356405981236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 107598678058756990325784612) (lf 3227907)) (node (node (lf 103914654638229) (lf 15772418144) (lf 103914654638229) (lf 103914654638229)) (lf 11806208975238779502624) (lf 68726792429645) (lf 3547567)) (node (lf 127005338443943) (lf 1794253) (lf 1007699) (lf 3391859))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 16846119067) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 15772074038) (lf 1237015) (lf 1237015)) (lf 68723570810925) (lf 127008828350631) (lf 3522833)) (node (node (lf 35736342749201) (lf 139653412798566) (lf 35736342749201) (lf 35736342749201)) (lf 581699) (lf 62129856897071) (lf 3211601)) (node (lf 11879653513) (lf 15906513101) (lf 8389599349) (lf 3473789))) (node (node (node (lf 11342520455) (lf 1925155) (lf 11342520455) (lf 11342520455)) (lf 11363716799950764785684) (lf 15101255839) (lf 17249067259)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244535) (lf 15638257893) (lf 3178789)) (node (lf 123708011454609) (lf 15369543813) (lf 9372022478413690945710) (lf 3318163)) (node (lf 3288703013) (lf 1958095) (lf 2023543) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 16175079633) (lf 16577650871)) (node (node (lf 26939175854089) (lf 1376363) (lf 26939175854089) (lf 26939175854089)) (lf 16711688375) (lf 17248821409) (lf 141304224686273)) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200686117039) (lf 876643) (lf 3424567)) (node (lf 125905424130181) (lf 15637979273) (lf 9445818464107209818288) (lf 3178857))) (node (node (node (lf 10000343173) (lf 123155906297886) (lf 10000343173) (lf 10000343173)) (lf 97318524493969) (lf 12618104419007622332438) (lf 16980599003)) (node (node (lf 801725406134829203) (lf 131953475846196) (lf 801725406134829203) (lf 801725406134829203)) (lf 1548349) (lf 9003074085041039229092) (lf 3326211)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 1441187619047604256) (lf 132507057823917) (lf 3162439)) (node (lf 127005875298439) (lf 1925327) (lf 111830139851395718072385586) (lf 3375481))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 68725987057693) (lf 1153060609606975676)) (node (node (lf 2080563207) (lf 139650191573046) (lf 2080563207) (lf 2080563207)) (lf 95509714816837451367415836) (lf 8781695141208057757862) (lf 3408153)) (node (node (lf 6509830173) (lf 16644923512) (lf 6509830173) (lf 6509830173)) (lf 1630403) (lf 69826438291503) (lf 3359063)) (node (lf 10994736881380318609442) (lf 1695823) (lf 8389566517) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 16107462768) (lf 756683911430455428) (lf 756683911430455428)) (lf 12148170901) (lf 17114554583) (lf 17114816751)) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (lf 35738356211743) (lf 132506789404841) (lf 3162411)) (node (lf 303139) (lf 56630687883271) (lf 62129856913457) (lf 3490145)) (node (lf 7315234853) (lf 62128917192783) (lf 8121147447) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 6107619411) (lf 16712130793)) (node (node (lf 82209907429036952849072136) (lf 16912810108) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711590057) (lf 106993846205060452603936802) (lf 141303956119745)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 1925347) (lf 3277117)) (node (lf 8412526040113556504708) (lf 127557309087880) (lf 1007733) (lf 3342703))) (node (node (node (lf 11074183301) (lf 15771877406) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 991329) (lf 16846119099)) (node (node (lf 3556941829) (lf 105565330604086) (lf 3556941829) (lf 3556941829)) (lf 68723570860085) (lf 1892455) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 131956697071716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12953575585) (lf 139104127590605) (lf 3342663)) (node (lf 11342766245) (lf 1679437) (lf 2007219) (lf 3473785))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 12839492374438441861148) (lf 2089087)) (node (node (lf 5838659591) (lf 123158187999296) (lf 5838659591) (lf 5838659591)) (lf 139101174472885) (lf 1908841) (lf 3244315)) (node (node (lf 4362346513) (lf 17047576702) (lf 4362346513) (lf 4362346513)) (lf 1679557) (lf 132507192058031) (lf 3293529)) (node (lf 1925293) (lf 5302181903) (lf 2040053) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (lf 1499191) (lf 14430101663) (lf 141304359002337)) (node (node (lf 963870386419851398) (lf 15436636262) (lf 963870386419851398) (lf 963870386419851398)) (lf 69823350956063) (lf 136905372803301) (lf 3309867)) (node (lf 1351843) (lf 15503843527) (lf 13577312605488510992432) (lf 3342691)) (node (lf 15906250925) (lf 62128917192721) (lf 7986798679) (lf 139647641436176)))) (node (node (node (node (lf 873787397950718084) (lf 10940039198) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622097) (lf 16443285653) (lf 1153058410315284712)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358203) (lf 59930430972003) (lf 9482770506746634698944)) (node (node (lf 51131384602653) (lf 139652339056726) (lf 51131384602653) (lf 51131384602653)) (lf 9371810785588751483038) (lf 62129722662989) (lf 3408193)) (node (lf 10846928735012479320070) (lf 745551) (lf 974947) (lf 3457393))) (node (node (node (lf 1006706695) (lf 139648580960286) (lf 1006706695) (lf 1006706695)) (lf 132503030800529) (lf 6241869851) (lf 14020088513050675347516)) (node (node (lf 10537312389) (lf 123157516910646) (lf 10537312389) (lf 10537312389)) (lf 68723839311925) (lf 108203214755541699262988326) (lf 3227913)) (node (node (lf 35736342749213) (lf 15772467302) (lf 35736342749213) (lf 35736342749213)) (lf 17248559281) (lf 9298226494919463764140) (lf 3260747)) (node (lf 15637749927) (lf 7315497029) (lf 2056371) (lf 3375485))) (node (node (node (lf 1140924423) (lf 15301640227) (lf 1140924423) (lf 1140924423)) (lf 1482805) (lf 17114603739) (lf 1720444884832075838)) (node (node (lf 47832447049751) (lf 15772155968) (lf 47832447049751) (lf 47832447049751)) (lf 139100905971869) (lf 66528037642341) (lf 3490077)) (node (node (lf 123705863954577) (lf 138555109113976) (lf 123705863954577) (lf 123705863954577)) (lf 1613957) (lf 140203773452463) (lf 3244381)) (node (lf 1532067) (lf 16040730831) (lf 16980549813) (lf 10939924496))) (node (node (node (lf 17043571204103) (lf 12215189558) (lf 17043571204103) (lf 17043571204103)) (lf 11437512780695877238806) (lf 1144037465285836958) (lf 141304358969537)) (node (node (lf 270357) (lf 16107044931) (lf 270357) (lf 270357)) (lf 69823216672815) (lf 136904835899561) (lf 3375413)) (node (lf 1351717) (lf 15503777927) (lf 141303419363565) (lf 3457381)) (node (lf 15906218125) (lf 14027448465) (lf 16712130791) (lf 11275567132))))) (node (node (node (node (node (lf 286739) (lf 117658213859356) (lf 286739) (lf 286739)) (lf 7449485359) (lf 14027432081) (lf 17114783927)) (node (node (lf 113810124955783) (lf 15033761888) (lf 113810124955783) (lf 113810124955783)) (lf 12282405033) (lf 1585320401323032608) (lf 141304224751841)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 140200686117051) (lf 16712016041) (lf 3522869)) (node (lf 99517413531813) (lf 13356277897) (lf 9445818464107210014928) (lf 3457383))) (node (node (node (lf 2483200005) (lf 10603749406) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333678124) (lf 16376168596) (lf 8523833435)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 12550824091) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 846764701413228692) (lf 131956428636256) (lf 846764701413228692) (lf 846764701413228692)) (lf 1441187619047702576) (lf 68726792429613) (lf 3178821)) (node (lf 127005875314855) (lf 1925325) (lf 1007667) (lf 3506547))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 68725987057755) (lf 141304224768237)) (node (node (lf 2080563219) (lf 131953610063926) (lf 2080563219) (lf 2080563219)) (lf 68723570810909) (lf 131407143297191) (lf 3490067)) (node (node (lf 53330676293663) (lf 16107044971) (lf 53330676293663) (lf 53330676293663)) (lf 680003) (lf 69826572574799) (lf 3227987)) (node (lf 15637815465) (lf 15906480325) (lf 8121131109) (lf 3506557))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 11363716796102272647188) (lf 17114603727) (lf 141304358953199)) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (lf 35738356244511) (lf 128108608659625) (lf 3162407)) (node (lf 864779649745649808) (lf 1630279) (lf 1974385) (lf 3375457)) (node (lf 4094042157) (lf 1695887) (lf 8523817079) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 10469859356) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 15101206673) (lf 2039929)) (node (node (lf 44533509398543) (lf 1925288) (lf 44533509398543) (lf 44533509398543)) (lf 16711606441) (lf 140752589553824) (lf 141304224555201)) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309471) (lf 1007723) (lf 3473719)) (node (lf 125906229502117) (lf 127557309087940) (lf 9445818464106941382832) (lf 3211625))) (node (node (node (lf 11074084997) (lf 125354929586206) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 135254360244374) (lf 16980598971)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 35738222026805) (lf 8707908163813707907236) (lf 3350935)) (node (node (lf 10551816850933027127318) (lf 126459138850916) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1441187618913386528) (lf 139104396091597) (lf 3211591)) (node (lf 6715398561535624495238) (lf 1794243) (lf 2023669) (lf 3408249))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 68725718491165) (lf 1153060609606910140)) (node (node (lf 3691241495) (lf 12885450816) (lf 3691241495) (lf 3691241495)) (lf 139101174472891) (lf 9076843046387410583718) (lf 3424537)) (node (node (lf 35736342732817) (lf 16912449643) (lf 35736342732817) (lf 35736342732817)) (lf 1859779) (lf 110620845065368920025317422) (lf 3424599)) (node (lf 1433773) (lf 5436465223) (lf 7852564533) (lf 3408255))) (node (node (node (lf 15944059559941) (lf 16643981347) (lf 15944059559941) (lf 15944059559941)) (lf 12685058197) (lf 14698602655) (lf 9445881521099734106302)) (node (node (lf 819742003734659206) (lf 15301640259) (lf 819742003734659206) (lf 819742003734659206)) (lf 69823350956087) (lf 16712016103) (lf 3195179)) (node (lf 319523) (lf 12027664488512300269574) (lf 62129722695729) (lf 3514795)) (node (lf 7315365933) (lf 62127843434513) (lf 8523800679) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 5839151123) (lf 17249018101)) (node (node (lf 7674566190327676371080) (lf 17047027838) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711688361) (lf 15504023779) (lf 141303419248833)) (node (node (lf 120407194820755) (lf 131955757547606) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 2056427) (lf 3277119)) (node (lf 1368103) (lf 127557309071496) (lf 958547) (lf 3375473))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 189124053827670) (lf 9372081034554964132026)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860061) (lf 57731273252903) (lf 3547567)) (node (node (lf 1318945) (lf 136354743648356) (lf 1318945) (lf 1318945)) (lf 17248559295) (lf 139104127590573) (lf 3162443)) (node (lf 92919941079177) (lf 5436448837) (lf 2056439) (lf 3539321))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 12282388627) (lf 12839492372788972978204) (lf 1720444884832141422)) (node (node (lf 5838921751) (lf 125357211287616) (lf 5838921751) (lf 5838921751)) (lf 139101174472877) (lf 62129454243941) (lf 3277083)) (node (node (lf 6510092321) (lf 136355548954736) (lf 6510092321) (lf 6510092321)) (lf 15369609413) (lf 140203907735759) (lf 3359067)) (node (lf 1433763) (lf 7449731087) (lf 16712114357) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 11437260579116744491030) (lf 17114521759) (lf 141304359002305)) (node (node (lf 2214780949) (lf 1925187) (lf 2214780949) (lf 2214780949)) (lf 34638576148511) (lf 16175145189) (lf 3326251)) (node (lf 1368227) (lf 13893165191) (lf 13577312605488510795824) (lf 3375461)) (node (lf 11611185293) (lf 12396644407632502292496) (lf 7986798647) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 11275583518) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 1999044) (lf 2056315)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 4094124083) (lf 107598678076773038304280644) (lf 9482770504547611443392)) (node (node (lf 85835946946058649289785356) (lf 125359358771296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9371810785588483047582) (lf 62129722662957) (lf 3440961)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 974931) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1376291) (lf 2617319431) (lf 2617319431)) (lf 7084346957107568115856) (lf 12765696388745191374874) (lf 14020088513050675216444)) (node (node (lf 12147990677) (lf 125356540198966) (lf 12147990677) (lf 12147990677)) (lf 68723839311917) (lf 108203214782563847118569510) (lf 3293449)) (node (node (lf 2214846481) (lf 131956831289446) (lf 2214846481) (lf 2214846481)) (lf 17248559265) (lf 1957999) (lf 3293515)) (node (lf 11879653541) (lf 5167947789) (lf 1859763) (lf 3391869))) (node (node (node (lf 1140924421) (lf 15302156388) (lf 1140924421) (lf 1140924421)) (lf 33538661834789) (lf 15101288607) (lf 1720444884563640382)) (node (node (lf 84023517546408279781031942) (lf 131954281152576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100905906333) (lf 1621357445551800420) (lf 3522845)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 15369543813) (lf 9372026984762366017742) (lf 3277149)) (node (lf 1925307) (lf 14027448463) (lf 2007269) (lf 11275468816))) (node (node (node (lf 25840603766799) (lf 12886278208) (lf 25840603766799) (lf 25840603766799)) (lf 11437512784544503480342) (lf 1144037465017401502) (lf 141304358904033)) (node (node (lf 1261025489326342152) (lf 16107724912) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 69823216672799) (lf 15638241449) (lf 3391797)) (node (lf 55528894341157) (lf 127008023109831) (lf 141303419363537) (lf 3539301)) (node (lf 1433647) (lf 132506252353743) (lf 16712130775) (lf 98966515908636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 132506252353741) (lf 16577781975)) (node (node (lf 927837190414786694) (lf 15302197348) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711606453) (lf 17248821457) (lf 141304224751809)) (node (node (lf 10404224882845128286226) (lf 17046683715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691372703) (lf 893035) (lf 3359031)) (node (lf 125905692598437) (lf 14027382921) (lf 9445818464107210014896) (lf 3506535))) (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (lf 11216124826914795126800) (lf 1761367) (lf 8523833403)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 16845856923) (lf 130307497435301) (lf 3293443)) (node (node (lf 846764701413228684) (lf 136354475212896) (lf 846764701413228684) (lf 846764701413228684)) (lf 1441187619047702560) (lf 139104396091621) (lf 3293509)) (node (lf 127004935774343) (lf 1695939) (lf 811059) (lf 3539315))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 68725718605853) (lf 1153060609606975724)) (node (node (lf 3691175955) (lf 136351656640566) (lf 3691175955) (lf 3691175955)) (lf 68723570745373) (lf 9076870068535266394310) (lf 3293463)) (node (node (lf 2214830097) (lf 16108052592) (lf 2214830097) (lf 2214830097)) (lf 811075) (lf 69826572574767) (lf 3277139)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 8121131061) (lf 3539325))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 93091568025196665124454420) (lf 15101190303) (lf 17249067247)) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (lf 69823350956091) (lf 136905372803303) (lf 3211559)) (node (lf 1008911880453062800) (lf 56630687948871) (lf 62129856946281) (lf 3408225)) (node (lf 3288702989) (lf 16040714383) (lf 8121147495) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 15771861020) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 16174948497) (lf 1693419988264583272)) (node (node (lf 26939175837705) (lf 16107503728) (lf 26939175837705) (lf 26939175837705)) (lf 12953493673) (lf 1859683) (lf 141303956250849)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866551) (lf 1941739) (lf 3506487)) (node (lf 125906229436549) (lf 114362498449544) (lf 9445818463007429755056) (lf 3260777))) (node (node (node (lf 13221568645) (lf 126454441230366) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 794711) (lf 17114816731)) (node (node (lf 3556941843) (lf 138550545711156) (lf 3556941843) (lf 3556941843)) (lf 68723839311931) (lf 9003056068993060733092) (lf 3416479)) (node (node (lf 10551816850933027094542) (lf 15301697636) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 106115691421857) (lf 139104396091565) (lf 3227975)) (node (lf 8486285992611741450374) (lf 1925339) (lf 2056437) (lf 3424633))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 12282405043) (lf 12839492374438441861196) (lf 1139548161054703804)) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (lf 139100906021045) (lf 9076870068535266164902) (lf 3490073)) (node (node (lf 53328528777233) (lf 16913358972) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 140203907735783) (lf 3490135)) (node (lf 1417379) (lf 7449747535) (lf 16980582645) (lf 3441023))) (node (node (node (lf 24740957921293) (lf 16644333688) (lf 24740957921293) (lf 24740957921293)) (lf 12148056213) (lf 17114554527) (lf 141304359002361)) (node (node (lf 963857191810515078) (lf 15302418532) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738356146207) (lf 136904835915945) (lf 3244331)) (node (lf 417827) (lf 12027736546106338197510) (lf 62129722499121) (lf 3539297)) (node (lf 11879686309) (lf 62128917192781) (lf 8523800663) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 6107586579) (lf 16712114409)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105565331554472) (lf 8634112179769926238370) (lf 9482770506747171700928)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 7084410014100092207262) (lf 1941613) (lf 3309887)) (node (lf 56628540203047) (lf 647245) (lf 958515) (lf 3408241))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 1794139) (lf 2072701)) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (lf 35738221977645) (lf 108203214782563847118798918) (lf 3383707)) (node (node (lf 2214846493) (lf 138553766936676) (lf 2214846493) (lf 2214846493)) (lf 12953559201) (lf 8855504637150434525356) (lf 3195211)) (node (lf 11879653543) (lf 6241787981) (lf 2023651) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550824083) (lf 12839492374438441746460) (lf 14093884496544902529086)) (node (node (lf 47830836371475) (lf 126456722931776) (lf 47830836371475) (lf 47830836371475)) (lf 139101174472861) (lf 66527500755045) (lf 3293467)) (node (node (lf 88521357631633) (lf 138554572243056) (lf 88521357631633) (lf 88521357631633)) (lf 13758931077) (lf 132507191861423) (lf 3178845)) (node (lf 1532079) (lf 14027448519) (lf 16980549861) (lf 85771570872336))) (node (node (node (lf 918828892453707908) (lf 17046986878) (lf 918828892453707908) (lf 918828892453707908)) (lf 11437512784544503578662) (lf 17114456223) (lf 141304358969585)) (node (node (lf 188437) (lf 1597547) (lf 188437) (lf 188437)) (lf 69823216705591) (lf 132506789388457) (lf 3178801)) (node (lf 1466531) (lf 15503909063) (lf 13577312605488242360368) (lf 3391845)) (node (lf 15906218149) (lf 15101206735) (lf 7986667575) (lf 10469269532)))) (node (node (node (node (lf 872488965) (lf 98966650126366) (lf 872488965) (lf 872488965)) (lf 62125695688721) (lf 1605780) (lf 8523849851)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 4228341787) (lf 107598678076773038304280612) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581121) (lf 68727060930637) (lf 3506497)) (node (lf 100617059377319) (lf 1695949) (lf 974899) (lf 3539313))) (node (node (node (lf 4764803079) (lf 1376419) (lf 4764803079) (lf 4764803079)) (lf 8855301943827497320616) (lf 2056411) (lf 14020088513050138345532)) (node (node (lf 12147925125) (lf 126456051843126) (lf 12147925125) (lf 12147925125)) (lf 68723839311901) (lf 131407277777095) (lf 3244301)) (node (node (lf 4362346527) (lf 136354877866086) (lf 4362346527) (lf 4362346527)) (lf 1597507) (lf 69826572574823) (lf 3342667)) (node (lf 11342749833) (lf 7315628109) (lf 1126035163149254834) (lf 3416479))) (node (node (node (lf 1188959098322862084) (lf 15435874339) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11363464594523139899412) (lf 15101255887) (lf 14093884496544902529086)) (node (node (lf 100615985488019) (lf 136352327729216) (lf 100615985488019) (lf 100615985488019)) (lf 7084401006900703232156) (lf 132506789404901) (lf 3490079)) (node (node (lf 123705863938193) (lf 139654889193596) (lf 123705863938193) (lf 123705863938193)) (lf 15369609413) (lf 8855513644349823500462) (lf 3293533)) (node (lf 1053944579064430754) (lf 1695943) (lf 16443547829) (lf 98965710602256))) (node (node (node (lf 9961593105863934074886) (lf 1376323) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282290327) (lf 1144034166482518174) (lf 141304358904001)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 69823216607263) (lf 16712081641) (lf 3424565)) (node (lf 55528894275589) (lf 127008023044231) (lf 141303419363505) (lf 3359079)) (node (lf 3288719399) (lf 123709085573265) (lf 16712130743) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4ec4b0c2eb064d 0x2596155864e92c7 0xbf44b3c61f0cb1 0xc2c0ef49698be2) (w 0x168c32c4305860a 0x1a04246430b8b3a 0x1dde3df877692d7 0x16bc326496d8f2e)) (q (w 0x1f2c3a5464d8ca2 0x25be3e587068ca3 0x12c24b8c7bf0f79 0x60a256c4ad0b62) (w 0x1c34f86a10dc6 0x21e10a80868307 0x9e2258c53f0cad 0x25d632c89738b4a))) (q (q (w 0x1ac435987cf0e1e 0xec23a6c74d0e9e 0x6a4bbc46708ba 0x10742108035016e) (w 0x25ee2ec842092f3 0x36c4bec24504f1 0x1764314864692ff 0x260e3e587c89303)) (q (w 0x18f432c89858f76 0x108a4c3c61f0bde 0x262e05f898986b6 0x25c43cb498d8b5e) (w 0x26462b88639131f 0xae44c9c0b104c5 0x234a2cac5a90b2a 0x23824cac6870d0a)))) (q (q (q (w 0x26564ca89290d26 0x12da4cbc5b50c8d 0x1f2c3d549998922 0x19d4325499b8f92) (w 0x57446f499d8c52 0x1b624cfc927106e 0x1c6a36cc6ff0f62 0x18a432549a18f7e)) (q (w 0xb4c2ed899c9347 0x1f243e58764934b 0x1adc3d085aa934f 0x1e862e7861a8d6f) (w 0x186a4d4c5d30c35 0x1ec437f49ab8cde 0x26be26c8576935b 0x1bea4d8c37900ad))) (q (q (w 0x13ec46a49b392de 0x12a24dac87d11be 0x1b6413349b789fa 0x69426646d98242) (w 0x13324dcc3770c0e 0x1db43b549bb86ee 0x26f64d086fc8ed7 0x19524dfc3770859)) (q (w 0xd4c20e49c18c3e 0x271631486489387 0x6140c4893103bd 0xbb432c418582e6) (w 0x27263e58718938f 0x24724e5c6731345 0x1f2c3dd49cd89ae 0x27464b78718939f))))) (q (q (q (q (w 0x107a118c23103bd 0x102c24649d386a6 0x275e122826493ab 0x97a4ecc5170c9d) (w 0x246a12fc2690b2e 0x1e52134c5f90bfa 0x173c45749db8f96 0x1aa436349dd8baa)) (q (w 0x1b1e4e8832a8d53 0x1e5a359c6b30db5 0x1d8c39e46db8f7e 0x277e0e5839d0de6) (w 0x6a4f0c0b90035 0xb4c32549e386f2 0x72c35686f493cb 0x1bf43df87ac8deb))) (q (q (w 0xb6c2ed864a93cf 0x27a62f7895c85b7 0x269e24289a712d1 0x27ae1c883c10725) (w 0x6a4f6c7bf0df9 0x10b2480c86f1202 0x2dc20f49ef86f2 0xc3c0ef49f186a6)) (q (w 0x27ce4e487c8861f 0x192a4f1c34b13c5 0x1ec43d7448b8916 0x183c4fbc71d13eb) (w 0x1dfa4fdc32b13f3 0x1bcc0e549fd8f96 0x27fe2ec89ca8de7 0x195c3e4c9db0f91)))) (q (q (q (w 0x28061f0856293b7 0x1c22501c3c50b09 0x91437e82790d5e 0x28162f585c713ae) (w 0x209e40d88270035 0xc9a503c44b0241 0x174c2104a0993a2 0x26b64d687c09417)) (q (w 0x112c162863d04c6 0x1f02506c5cb0162 0x26b431e4a0f8f62 0x2782509c25f1423) (w 0x146432149e1817e 0x19dc48c89150896 0xc9c176891b0cde 0x1abc358871b0f82))) (q (q (w 0x91413186fd0dfe 0x69414a88b911a2 0x112c31e46b18b9a 0x1ac635888828dff) (w 0xae448c868711a1 0xcc20f4a15858a 0x6cc0fb8191142f 0x24341ac84a9095e)) (q (w 0x227c0588a150d62 0x17ec2e9861b02ea 0x278421046b18296 0x1ac62e981750d62) (w 0x174c35889791009 0x1540ba834b06ee 0x98a261c4c30982 0x53c24246b1937a)))))) (q (q (q (q (q (w 0x10fc3318634829f 0x1eea331c1d903ae 0xbb413b49e192de 0xbb45048276942b) (w 0x26843de4a198be2 0x1d4250dc3271343 0x2876388842b0d6a 0x16fa50fc359095d)) (q (w 0x10bc2614a218c66 0x5d41a589788987 0x1ec43854a2380aa 0x196413b870b8f9e) (w 0x1bbc3d486a2944b 0x7dc29c4a27800e 0x77a514c4a9095e 0x982515c2cf05b2))) (q (q (w 0x1ef431d4a2d848a 0x28c62d0849e945f 0x17c4519c24504ed 0xb4416e81de946b) (w 0x1aae35686aa85bb 0x1d3a128c2510155 0x187c31c46ad8eda 0x28d61768a348e9f)) (q (w 0x16fa51bc2ed1449 0x187c31e4a398c56 0x28f60bd82649477 0x18f251fc2951105) (w 0x26f41934a419436 0x1612522c2631487 0x25fa523c58d03e6 0x291c29d497f8bee)))) (q (q (q (w 0x18c40ef4a478b0a 0x26864d0863a8c63 0x292615d85cb065a 0x28ba525c5210c75) (w 0x15a431d4a2f8d5e 0x1b4635a86d0949b 0x1a527c0890131 0x12a2351c6a50d46)) (q (w 0xeec31c46a58ba2 0x294e10c832a94a3 0x77a388c6b50e21 0x1ad43824a558346) (w 0x289e51381ca8e0b 0x72a52bc29510f1 0x169c13b46ef8dde 0x296e2d0849c94b3))) (q (q (w 0x1e6a39cc7390739 0x19dc4ab479b8f3a 0x1a0c4ac4a5d8cde 0x1e7a52eca5d12be) (w 0x1ad639085790d6a 0x285252fc5f11429 0x1b1e2f882ed0d8e 0x9f2530c5350955)) (q (w 0x2002531c5f1019a 0x1962532c1550296 0x285650a8a678b4a 0x1a7e350869f000d) (w 0x19b2350c2fd14c5 0x14543184a638612 0x1b363d886cc8c63 0x9d2534c6290cd9))))) (q (q (q (q (w 0x208213ac27d0b3e 0x7e416f427d819e 0x1d2e4e4874a94d7 0x12ba4e4c0ad0841) (w 0x43c0924a6d86c6 0x29c62e98a2294df 0x29ce13185a50c79 0x1abe35786fd0f7a)) (q (w 0x107a53aca0d0ff5 0x9542df4a7786c6 0x2dc08780aa94f3 0x29ca53dc255021f) (w 0x29ce2e587c50e06 0x98251bc5f1146d 0x146431c4a7d9486 0xa9c15285be94ff))) (q (q (w 0x1484161863a854b 0x19543e48572854f 0x26ce4d982629503 0x13062fd84c11351) (w 0x25da541c5fb1351 0x174c4bc4a858696 0x1bec13180b1102e 0x35413d87070f96)) (q (w 0x6541bb891b0bee 0x172c02a834b02ea 0x257c34988e30576 0x1304261892b0d0a) (w 0x22540d288cb048a 0x25e61e284aa8e0f 0xd3c20f4a87895e 0x22c414988949513)))) (q (q (q (w 0xb41ca47078e0e 0x2c453888069517 0x5241964a718986 0x26cc13d4a8d857e) (w 0x172c15d824514e2 0x234c3378929032a 0x22140d288bb0cf6 0x130438386790986)) (q (w 0x2a3c14988a0951f 0x69445d85f701aa 0x1c1c33c84c3110a 0x1c1c33c890b0982) (w 0x2212547c4c30982 0x1c1c33c8a918526 0x20aa549c4c30982 0x288c403896308ea))) (q (q (w 0x98c37e87bf0e36 0x172c15d824514e2 0x19bc4948a931142 0x69445d867b11a6) (w 0x1c1c33c8a8f110a 0x127237ec4c30982 0x185437e459b8b36 0xbcc32c44c18982)) (q (w 0x1c1e2d3849e8dfb 0x288e2c683c30b0d 0x19524edc9db0ae5 0x4144ef4a718a7e) (w 0x1f242bb4a8f8206 0x2a563d887ce9527 0xc6e0e681d10635 0x17ec27084950999))))))) (q (q (q (q (q (q (w 0x18ec5078778952f 0x182c071842c9533 0x2a7607189009537 0x12e431d89cf0efd) (w 0x1dfe2e484910a32 0x277a4e7c3e10ac1 0x1e6254fc5490a96 0x12e43c185730f62)) (q (w 0x187c29f877e8f33 0x2a862d4842a8eff 0x12da551c96d0ae5 0x10042464aa58b42) (w 0x1de63d88778954f 0x207a54aca950f05 0x25de44e88a912ee 0x289a3c2c79d0f09))) (q (q (w 0x40c080807b00fa 0x1ee09c812d025e 0x1dea03ec5190c75 0x283c3d741398f3a) (w 0xaa23cec63d0ef7 0xd3c25147af8222 0x2aa602584cc941f 0x1232555c60709a1)) (q (w 0xf1c03b4aad8786 0x1aae355800680ef 0x298a557c6010991 0x1bf2531c5af0b5a) (w 0xbcc4c34ab18bde 0xc3e189830e930f 0x14fc19489f30cb9 0x2ace24884b88653)))) (q (q (q (w 0x15ca55ac37b0725 0x1b6c2b94ab78a7e 0x1c8c39046db8f7a 0x1ef624884ba8e43) (w 0xe4a55cc6310cd9 0x3c255dc40b09d2 0x1e0a078c0f30022 0xd5425440f38f62)) (q (w 0xb340ef47838a52 0x1c8c37042cd85aa 0x1ec62f489e88dc3 0x1bf24f4c37b1575) (w 0xf9c04346fd8c3e 0x9660bb8258810f 0x158a31ac5150c69 0x14442ae45638a22))) (q (q (w 0xe061a583808abb 0x125a2afc5110abd 0x5d40d64497869a 0x6c60ba81b0835b) (w 0x15820d7c175035d 0x143c29b45618a22 0x14e628785388a6f 0x64229dc50f0a75)) (q (w 0x5cc0c9419182e6 0x28062888a008327 0x273a55ec5fd1351 0x5b40cd49cf8a22) (w 0x6760b6819c8337 0xdb220cc3450831 0xd0c1b7436d8686 0x6060b5818086df))))) (q (q (q (q (w 0x15321a8c34106a1 0x142c249454d8a12 0x142e2e389d68927 0x29824ebc5dd143d) (w 0x17745364a1f8bae 0x29b62f684b094c3 0x271a55fc5e50cb1 0x17bc37e49c78be2)) (q (w 0x1d362f8874c8dfb 0x25923bfc4d50efd 0x17c451249658bb2 0xca62f68328944b) (w 0x60a54fc509153d 0x1a9c003418382d6 0x28e36280a2800f 0x72a353c6eb0395))) (q (q (w 0x1bc40e546c58dda 0x1bae39a839c8397 0xe72376c7370739 0x1cf41ce46f18e76) (w 0xe7639f839c8e6b 0x106239bc7450831 0x1d2420c473b8e8e 0x10f63aa843c8833)) (q (w 0x124a39ec7730925 0x1e8c2d544938ee2 0x1d163d385aa8e7f 0x10f22d5c7a50b55) (w 0x1efc39f443d8f96 0x1b3e3b686ce8e7f 0x28a36fc76d0dbd 0x1c8c36e40a38eda)))) (q (q (q (w 0x1b0e39186c28dbb 0x1caa372c7b70dc9 0x1edc35347238f6e 0x1bae3db86ea8d4f) (w 0x1b12395c7b90eb1 0x1ee437646c58f72 0x124e3dc84928ddb 0x1ba235dc7a90d75)) (q (w 0x1ea439746e98f52 0x1cde3d487368e5f 0x72a3a3c7910f1d 0x1e4437841cb8f22) (w 0x1af63b186bc8de3 0x1b5a360c7630d81 0x1d8c39346d78ec6 0x1cc63b187308e4f))) (q (q (w 0x1d7a3a4c7630ea5 0x1d8c00347538ec6 0x1cd63b18734800f 0x6a3aac8f90035) (w 0xd2400d43a7874e 0x1d66426801a8693 0x6a3afc8f70035 0xd2c00d433f867e)) (q (w 0xd361a6801a8697 0x6a1d0c3a10035 0x220400d43ad875a 0x1db6477801a8ec7) (w 0x6a3b8c8cf0035 0x242400d4773920a 0x1e4647e801a8f1f 0x6a3d1c8e70035)))))) (q (q (q (q (q (w 0x23cc00d47a5916e 0x1ea6475801a8f4f 0x6a3dbc89d0035 0x200c00d47b98fca) (w 0x6600c83b08037 0xec23dfc8510761 0x541d8400f801e 0xec643387be802b)) (q (w 0x125a3aac8670ea9 0x5a43ac449782f2 0x1d66432875e82d3 0xd3219fc84f067d) (w 0x5c439e434d82f2 0x124e0b884928e7b 0x1db23afc83f0ec5 0x212c3b8476390ba))) (q (q (w 0x1dc643987728edb 0x1e423b9c8770f1d 0x21543d1478f90d6 0x1e8e42387a48f23) (w 0x1ea23d2c8610f4d 0x210c3db47a790b2 0x1ede3ed87b88f53 0x1dfa00dc7f90035)) (q (w 0x27e4196477f8bda 0x25fc4e883228f73 0xbcc4fd432385d6 0xae415d88148f7f) (w 0x9241238a268f97 0x13d41ac83948fb7 0x6448047e58816 0x200e4a5800f002a)))) (q (q (q (w 0x133203ec5c900f9 0x21460d2884d8c12 0x1f54433c71104f1 0x36c12282fd12d2) (w 0x119400a48818bd2 0x7e4325489d88b6 0x25fa467c537116f 0x279c13148e785fa)) (q (w 0xc9a475c2450c1e 0xae43dc48ef93ee 0x23be477860e91e7 0x140c1c948f785e6) (w 0x153c2c348f98816 0xbac46548fd89d6 0x88c4fd490585e6 0x279e4fc89629213))) (q (q (w 0x27de45584db1145 0x27e626b84db1279 0x27ee15d82bf0ff9 0x24da467c8cf0c8d) (w 0x228a513c5c30b8a 0x233a560c5c50b8e 0x2604314841d078a 0xd3c24e4ac38bb2)) (q (w 0xc8e15c8322958b 0x2b1e12289b312fd 0x1a8a564c1a50991 0x146c2b84acb818e) (w 0x31c12682788a37 0x2b3e2358802959b 0x1c4a568c62d0c95 0x1962165c2cb0396))))) (q (q (q (q (w 0xbf432e4ad38c3a 0x2e405f833e95ab 0x2b6605e842095af 0x270c5674adb8bb6) (w 0x200a56ec5db08e2 0x270c56fc47308da 0x5400c876c95c3 0x543b94ae3801e)) (q (w 0x26a572c953001e 0x12da573c07300ca 0x1962574c4910a7e 0x127c42d4aeb85f2) (w 0x2b2a576c16b02e2 0xddc40540d181a2 0x2bbe06682789597 0x1d94388898312e9))) (q (q (w 0x146424e47658ede 0x2bce30f807c95e3 0x262a4f7c0e713dd 0x39c480498b8bc2) (w 0x3ac54e4af581c2 0x8041028656953b 0x804102865c95ef 0x2bee074842c95f3)) (q (w 0x9c1a886ab0e51 0x7fc13a40278682 0x10c25d4afd8402 0x8140ff8ab28087) (w 0x2c0609c87b295ff 0xd42021c0410085 0x153c2c643b5876a 0x2c16248849c9607)))) (q (q (q (w 0x2c1e28685090ca9 0x2c261738627157d 0x80e1008203025d 0x1ef2585c377098d) (w 0x79431d47bd8bce 0xb9c1934b0d8a4a 0x2b662f08ad8961f 0xd2252dca5b0c75)) (q (w 0xb941934b11806e 0x28c45864b13855e 0x543b14b0d8a4a 0x2aca58ac00f0032) (w 0x2b643ff4b178bce 0x2c460b98b109633 0x2b8a58dc0e90501 0x189c32b4ae391b6))) (q (q (w 0x2c7e066827a963b 0xd2a590c7850f65 0xabc5874b238032 0x3c00a8790961f) (w 0xc0a592c9130032 0x3ac21643038e2a 0x2c9e30583790e2b 0x100c594c353071d)) (q (w 0x11ac02388031657 0xde43018471085a 0x19742cc865a965b 0x197619589f30cb7) (w 0x196a597c62d0c9d 0x16944e34b31952a 0x2cce4b7898304f2 0x8dc11783051571)))))))) (q (q (q (q (q (q (q (w 0x260c32c4ab98cfe 0x13a42a78a22966b 0x2cde33f854f1572 0xe4a59cc53d0ca9) (w 0x197a59dc4e906ee 0x100c401465f8a7a 0x1c2c4b44b3d87f2 0x2d0605c8420967f)) (q (w 0xbb450dca1b1475 0x2d1600a8b109687 0x9dc5a3c7110f11 0x112c15f8a409693) (w 0x26864d083269483 0x2d2e2a88373099d 0x2b964a9801915c9 0x28525a6c5f10cad))) (q (q (w 0x28562f8896f1306 0x196a5a7c6771579 0x260c4b34b518a7a 0x11b42398ae296a7) (w 0x2d5e36780fc96ab 0x2d6605e80bf0035 0x2c8e1b883791645 0x251c00c80150f1d)) (q (w 0x2d764b7827896b7 0x17c45994b5f8e32 0xddc33384ce9667 0x2d8e05c834a96c3) (w 0x14da3b2c5f10ec9 0xd5c1ca4b65839a 0x188431c4b67880a 0x2da603083928c73)))) (q (q (q (w 0xec25acc0b916b1 0xd341a581771472 0x2cce1768b3296d7 0x133426382110359) (w 0x2d9e0328b6696db 0x2dbe030840f0725 0xe3224bc513092d 0x108a5b8c393005e)) (q (w 0x11c1c74b738172 0xd5c202838e96eb 0x15545234b7780ca 0x2de629689808aab) (w 0x186a5bdc2f30cb9 0xe4a5bec5f90cee 0x3344144b7f86ca 0x2e0e1ed85609703))) (q (q (w 0x9e257fcaff0655 0xdb25c2c0cd05d6 0x16945ae4b87808a 0xbac4b18a410e32) (w 0x10cc46f4b5d819a 0x334175812e9713 0xba40cb82769717 0x66413d42778bea)) (q (w 0x1bbc00380d1171b 0xf3425b4b8f8de6 0x7ac0c043cf879e 0x33417582749723) (w 0x2e3e2fa8b8e9727 0x194c26384c10991 0xaec31d44c18bf2 0x2e5e39f87cc972b))))) (q (q (q (q (w 0x17b429f861f1501 0xc640eb831c9503 0xc761ef83808633 0x276a5ccc5d30845) (w 0x29a24edc5190c3e 0x149c3234b9b8c0a 0x18042a78ab8973b 0x190629186409573)) (q (w 0x163a554c0491551 0x136c4474b9f8a52 0x13140d74ba1910e 0x29a2262c0550422) (w 0x14fc32d4ba38cea 0x223a5d3c2f3174b 0x19625d4c88909b2 0x130c2644bab8b26))) (q (q (w 0x12543524bad898e 0x17bc4b34baf89c2 0x2ece21788829763 0x2ed605f80b90ebd) (w 0x2eb25dbc2d71339 0x2ee62fd84e1092a 0x2bc2538c5ed14e1 0xe32578c4910b92)) (q (w 0x1f242b84bbb86ee 0x2ef629f8a710f93 0x163a5dfc3590839 0x10c44414bc18816) (w 0x2f1608c812c9787 0x127a5e3ca950cad 0x16fa5e4c49109aa 0xd42104bcb892a)))) (q (q (q (w 0x2f3e2e98bcd883a 0x23345e8c29510fd 0x2f56149887e97a7 0xbf40964bd79136) (w 0x2f664b487d50dc2 0x23a25edc2eb0655 0x293432b4bdd885e 0x1c6c3e687bb064a)) (q (w 0x91415d873f0d6e 0xbb430f8347068a 0x2ec1ad841e949b 0x2f8621988e897bf) (w 0x2f8e3078b010939 0x15645f2c373098d 0x181c5854be78c02 0x64007833e97d3))) (q (q (w 0x2fae303842c867f 0x26fa5f6c7ad0c1d 0xb5c32549bf8c0e 0x2fc61ac842297df) (w 0x193a5f9c3770721 0xb543244bf58bb2 0x192629a85d70c52 0x275a3a8c8670ea1)) (q (w 0x1c141314867892a 0x2fe6382877c97ef 0x2df25fdc3df0859 0x1bec1314bfd89fe) (w 0x173c2104bff8d6e 0x300e1228aee9803 0x13b4602c5fb0c35 0x302610c81c6980f)))))) (q (q (q (q (q (w 0xc9a605c50510fd 0x13b44f54c0d96be 0x187c4e34c0f86ee 0x25fc2fb8a1c9823) (w 0x209447282eb01b6 0xd141a1846908c2 0x17ec273861a92ff 0x30562708c049827)) (q (w 0xd141a180d50855 0x306617e8c02982f 0x305c4728463104a 0x16ac3a286ad0e22) (w 0xd1c1a282450b96 0x23922d5c61f0be2 0x26a260dc61b0bfa 0x282a60ec6790bf2))) (q (q (w 0xf1429b4c1f815a 0x308e2fe861a9843 0x226a612c6df0e1d 0x2cc425b4c278526) (w 0x2334483853f05da 0x1a0c343866f11f6 0x10b2614c3470686 0x186a615c0510bfa)) (q (w 0x10b2616c5fd0d1e 0x149c2554c2f80a2 0x12744b685709863 0x29362e58a4c92db) (w 0x30ce2fd84ed1351 0x98a61acbbf11d9 0x98a61bc2450b96 0xae41314c39815a)))) (q (q (q (w 0x2fc62ee8bf09877 0x2e7261ec5d91385 0x309413c4b9d8bae 0x2b45f84c25825a) (w 0x31060a48326987f 0xc9a621c24504c5 0x311e1758c45827e 0xd4c22f84590029)) (q (w 0x1784210841d15ae 0x2b5e47a843111ca 0xcfe47a8015067d 0x12ba624cb210c1d) (w 0x17645db4c4b892a 0x31364f68262976f 0x239406d8a1d11cd 0x119422f8825120e))) (q (q (w 0x17ac1a2834308ce 0x2e5c4b448e79136 0x17ac1a383450c3e 0x287461e8902943b) (w 0x11644128907067e 0x10c4472846308c2 0x239c44d85c7048a 0x1072473c8b515ae)) (q (w 0x2efa50ec5d90782 0xd7c20e4ad78bba 0x181c1bb84ce989f 0x17c45264c5189e2) (w 0x240c47d88cd149b 0x1a143478693120e 0x1e145744c538cf2 0x23c447688fb0e1a))))) (q (q (q (q (w 0x13bc27d85011806 0x118c30d882509a6 0x17c462983430bfa 0xd0e4bf890705da) (w 0x91460b80d50ea1 0x23941a182968ea3 0x241c2f882ed0ea2 0x23fc12d831f12fe)) (q (w 0x173c5e988b511ce 0x26a21a1c8e711fe 0x16ac48385f91816 0x22d447388ff18a6) (w 0x49a1a1c3431206 0xaf4525412780ea 0x23fc1a18bd68b57 0xbb413c434391ce))) (q (q (w 0xd0c5ee4751848a 0x174c6058c1b104b 0x25fe15d826091cf 0x1332525c9ed04c1) (w 0xddc2fe8b6d1856 0x17346134bdd89da 0xd042b4887f093a 0x554363856b068e)) (q (w 0x2ee426788ed032a 0x1dd43ea865b0a7a 0x30c13c8b330e22 0x23a44df837709da) (w 0x239412285fd0686 0x241c17685f1104a 0x239c34388cd0cde 0x13546144bb9916a)))) (q (q (q (w 0x30d433789070be2 0x22d44738bb911e2 0x174c5df4bb98ba6 0x2fde4e48bf69817) (w 0x146426a849d0efa 0xd0415d8c0b11da 0x174c45a8245068e 0x2f4c5dc89030b96)) (q (w 0x6e4607833e8683 0x21fc2388b6108d6 0x2f4434d85fd0c32 0xd0c5dc834111e2) (w 0x209447288e70aca 0xd0624a8bdc867f 0x1d1219fc33f17ad 0x187c15d85cb17ee))) (q (q (w 0x241c46689030be2 0x2af45be86910d06 0x2f5444d82450ba6 0x13fc45a8347068a) (w 0x239219fc33f11f6 0x26a19fc33f104a 0xd0c5f0434580ea 0xe3219fc33f11fe)) (q (w 0x155c2c3434386b2 0x22d61b98392904b 0xe52473c151064d 0x182c14048ed8816) (w 0x240e0ca84ba91f7 0x2602483c5d90839 0x44c0554bb98ce6 0x181418a82808227))))))) (q (q (q (q (q (q (w 0x2f4615d8326862b 0x22ca032c065071d 0xff42aa4bd381aa 0x15821fec67d073e) (w 0x8a41184555841e 0xf8402583808453 0x277a118c38d072a 0x6425eac2f705f6)) (q (w 0x8240cd4bd7806e 0x21425f0c4b70976 0x164413c4bf7892a 0xb745974c178b2e) (w 0x2e41284b2f83be 0xfdc20080149837 0x2e6e1878b9a984f 0x191c0fc82a303bd))) (q (q (w 0x3c5ad4c298c96 0x9ac12c4b5b928e 0x1f6c131426b8152 0x187c16286fe8fb7) (w 0x2fde2728bf68dff 0x20f2615c5b11385 0x5bc4bf4c358526 0xaec521897f82d6)) (q (w 0x25fa521c8410b96 0x15bc242497f8b96 0x1c644c18ab08adf 0x2940b44c538b26) (w 0x315e217885698ab 0x23ba62cc0e91031 0x21b262dc2bf0276 0x4ec1934c5d8862)))) (q (q (q (w 0x3186142883c98bf 0x297c631c46110e9 0x5a2632c16f02da 0x319e00780150032) (w 0x183c634c593138d 0x1f544b787ab0bd6 0x5b40b78a5f0e22 0x12540c489d698d7)) (q (w 0x136426d885f10b6 0x21d441e8c6b09a6 0x19cc43688691092 0x211434286890d1a) (w 0x3544294c6b98c2 0x5bc0b68c6504f6 0x18c4f44c658bd6 0x20f442f886902d2))) (q (q (w 0x108426b84db0172 0x176c56b898b10b6 0x241c2e28a0e98db 0x1ddc6368ad710b6) (w 0x5c40b58c650e12 0x2062507cc61108a 0x1df42338711163e 0x216c0b484a1002a)) (q (w 0x2efc4e180b9069e 0x18ac4c68421120e 0x5b432689e50a2e 0x5c40b5886302de) (w 0x21142f58c6b0bb6 0x283c42482d318c2 0x30d443642d398da 0x35413d42d385a6))))) (q (q (q (q (w 0x2c7c23a88188943 0x215a4c6c16f02da 0x30d443682d30866 0x153c3008a6885a7) (w 0x5bc0b68a5e93cb 0x3544c68852941f 0x5b452f827b10ea 0x1254585498d82de)) (q (w 0x2cc659884b89617 0x319a632c70b0cad 0x31ae431846d08e6 0x28da636cc3518b9) (w 0x5b423088750c3e 0x2114169887102de 0x215c636885318c2 0xb4e61a886d0866))) (q (q (w 0xb4e169828f1091 0x28de3078b0115d9 0x2bb2169c2d31079 0x21a261ac85b0a32) (w 0x140442d8aed0a32 0x21042e584d309f6 0x25fc4204aed85a6 0x172c61a4c6185a6)) (q (w 0x136c61ac2d31082 0xa5462e4c6d90b6 0x27b46308849107a 0x136c5f8885a98df) (w 0x19ec30d4c7190d2 0x20f2639c5d30bf2 0x10c463ac86d051a 0x31dc250884498ef)))) (q (q (q (w 0x31bc384816f02da 0x31de1e1839498df 0x128263cc3c30951 0x1302250c16f02da) (w 0x7ec29b4c7b8a9e 0x25bc2504c7d878e 0xaac056825f0df6 0x17fc3258421108a)) (q (w 0x5ac34289a90b6a 0x21c42ec82d31082 0xaac32544a198de 0x31fe0568a8898df) (w 0x992250c4a118ad 0x1c2451289ed0b26 0x5bc0b68a5f05da 0x315e169884102d6))) (q (q (w 0x128641e85050941 0x1232637c5d918dd 0xbcc1934c8187b2 0x32161db84549907) (w 0x31723d7c2530f5d 0x31d442244a18942 0x128625085f70bd2 0x290a62ec4e718f5)) (q (w 0x21c40aa8a4385a6 0x1a0c42b887505da 0x2af46168b7d108a 0x174c41e8501051a) (w 0x212263ac4a110a6 0x31d641e8c75052a 0x10b4015804718a9 0x2e6425088530722)))))) (q (q (q (q (q (w 0x315625088530bfa 0x1c64252856d0655 0x4fc384896f0eee 0x31ac40c82eb1726) (w 0xddc62a834f06a6 0x216c2e684d510be 0x5c40b5816d15ae 0x31d443482d31082)) (q (w 0xa54424828d108a 0x20f4250885309a6 0x10840568c56894b 0x21242e9828d108a) (w 0x30d22b6c83d052a 0x25fc380813915ae 0x15b443a866f10e2 0x210455e82951092))) (q (q (w 0x214c63a886905a6 0x15b6252883d0942 0x25fe6308bf915d9 0x19bc33d88711092) (w 0x1c246378a4a9727 0x25fc438898d0c52 0xa3442488450bea 0x5ac0b78b93052a)) (q (w 0x216c2e684ef10be 0x210441e856d09f6 0xd3c483497f85a6 0x2bb42518871131b) (w 0x17b425c87810eee 0x17344bf88750a7e 0x13ec277885b10be 0x5b441e84a50ada)))) (q (q (q (w 0xb4c420817102d6 0x319a252cc7510d2 0x12544dc456d90c6 0x163c1ed856290c7) (w 0x118c40c497f8b0e 0xae4193813b1373 0x128442982d31082 0x21b42e38a369497)) (q (w 0x28de1698841094a 0x2bb629684070b1d 0x3045c9c0a50859 0x1294219886c986b) (w 0x315e056897a98ab 0x171c0b5816f04ca 0xb4c42084a510da 0x116461e856c98cf))) (q (q (w 0x31ae250885308be 0x31ac637cc5510ad 0x11844294c6b90e2 0x31d662a88570942) (w 0x31ee26b8ad710b5 0x21042e385e70c1e 0x31844f687ad05a6 0x321e63584a510da)) (q (w 0x292c1798c59137d 0x10e439b875b08a2 0x18ec35b8845077e 0x179430f8a0f1476) (w 0x214c0b8800502de 0x210415d85c70942 0x1c6c37d896f05a6 0x318438287c713da))))) (q (q (q (q (w 0x215c63584a510da 0x16643885f18aa 0x140b8cc7510e9 0x1164203856c800b) (w 0x1284429845f091a 0x16122b6cc5510ae 0x18ec269853d0a2e 0x179430f860f0caa)) (q (w 0x1284429846110ea 0x1eb437d89830816 0x98438287c713da 0x15b40b087f7058a) (w 0x144248c5510ae 0x21b42e3816b18d6 0x5bc1698841094a 0x99461f8c6c800b))) (q (q (w 0x1ed43d687050eee 0x21b42e3816b02de 0x31ac1698841094a 0x318a2b6c00510d2) (w 0x216c26d860f0bca 0x21042e384a110a6 0x21b4002886905a6 0x2b5c62a8857094a)) (q (w 0x2a5453840058ada 0x216c28c8a368adb 0x2fc4638887110d2 0x10cc42b868d0d2a) (w 0x2b4252886d000a 0x5bc38489ed04ca 0x129443685c702d6 0x26e23adc2d31082)))) (q (q (q (w 0x5bc0b6875b163e 0x179463784a110a6 0xa2442284a510da 0x118c17988188eb7) (w 0x1764438869912ce 0x194c00289830842 0x129443685e51092 0x21c2002c4a110a6)) (q (w 0x1437d8c6118ce 0x163ad8849015a 0xd6c521890710e1 0x20640b482f3027e) (w 0x214c59380e901c6 0x31ec42f41698942 0x1eb43078169137e 0x297c42285e513da))) (q (q (w 0x171c13286fb12de 0x21040b6816f02d6 0x214c252886d05a6 0x1d6c42480050942) (w 0x1cf2002c83d02e2 0xd1c2494169868e 0x5b633a864882d7 0x1ef20b7c67113c9)) (q (w 0x135c58b417189ae 0xd1e2fd8bac85a7 0x218a249c60b0e29 0x17c456a44a189ca) (w 0x192626a8ae8894b 0x2d02191c13b0645 0x4fc5c547158bc2 0xff61d583fc8e7b))))))))) (q (q (q (q (q (q (q (q (w 0x2b8237fc5cb0dfd 0x17ac475475b8bb2 0x1fde3398ac28f7b 0x290240cc2ed1429) (w 0x180459b483d82a2 0x21160a28b7a9083 0x23ca424c60716c1 0x179447b48538b8e)) (q (w 0x216e2f589e690af 0x296a3dfc5e50f7d 0x78c586485f8b92 0x11e41d4847c90c7) (w 0x132c2db84ce88f3 0x132e2f6864888fb 0x2702267c66f1345 0x171c3de46498bde))) (q (q (w 0x21061d288408f7b 0x1fc2431c5c910c5 0x2402434c89100d2 0x2cc2436c89100c6) (w 0x645a248718bda 0x23ae63e812890eb 0x21f2479c17f04c9 0xf1432648f78526)) (q (w 0x26e6206848c9347 0x17341328bf90945 0x279e52c84b893cb 0x283e2f485f3127d) (w 0x2c5250ac20f1705 0xb643264a379262 0xf40cd42d98a5e 0x290e0b0848c9483)))) (q (q (q (w 0x2d8a525c6950816 0x296e2108a59817e 0x198633286610b7d 0x19962f485eb1171) (w 0x199446385f7122d 0x28c6518807c95ab 0x15de0ff82090aed 0x914570cb5f0649)) (q (w 0x1212574c2ed0be2 0x266c3074b0d811a 0x2c562f289691337 0x192549ca930cb5) (w 0x189432a406586b6 0x10241ff800e962f 0x2cde2d884249663 0x1e862fe86830f41))) (q (q (w 0x2a3a03dc00500f5 0x1454f4a8f800a 0x1a7e002869e953f 0x1a8a355c0050d55) (w 0x1400346a3800a 0x1bce00286f2800f 0x1bba37ac0050de9 0x1435346ef800a)) (q (w 0x1b1600286c48d4f 0x277a0e5c0050395 0x1416549df800a 0x9e00280268597) (w 0x2e3a068c00501a1 0x145ea4b41800a 0x1600287da968b 0x1d7a3edc2f31889))))) (q (q (q (q (w 0x2d7e5e78b27014a 0x21ec5b0ca0b137e 0x17c444188891122 0x2d8e2f785ed0bca) (w 0x1a14569cad30c95 0x2d845d94b8b8b9e 0x22125b0cba71112 0x2d8c1798b611716)) (q (w 0x2e2e1ac890696c3 0x183c26d8b8f910e 0x1eb45b088910b8e 0x224c5b18c0310f6) (w 0x1c6c3ed82ab0576 0x2d8617987090f9a 0x2c9c5e680b70ebd 0x10c444185d912f6))) (q (q (w 0x1fec5b18c0310f6 0x1f6c15d88930572 0x2eb617987090e36 0x22442e7868315a5) (w 0x2d8c5b0888f175a 0x1f6c15582bb1126 0x2d86179871b0f9a 0x2d8e2198c1f1121)) (q (w 0x2dc3af8b27052d 0x224c3fd897b179a 0x96c18f82bb0572 0x220c21988910ba6) (w 0x167c5334bad885e 0x98c2c88baa8b3f 0x1f6c38c89830b3e 0x27b41798b63175a)))) (q (q (q (w 0xd6c1c84a6796c2 0x167c0a28a4496c3 0x2d8e17986590b26 0x3214378c6f10eb9) (w 0x10cc4bd895a8ebb 0x2d8c05682f312ce 0x2434433890e9757 0x2c2e2718b0a90cf)) (q (w 0x220c5d6c28d1171 0x2eac60f8b6297ab 0x69427284c896c7 0x6946284bab892a) (w 0x245c49f88c71122 0x16c44e48a4497f3 0x22fa622c4ef068e 0x2fe46228c51851a))) (q (q (w 0x17bc2f685e50be2 0x196c29e8b630b22 0x2d8e17981450b3e 0x26fc1bb827f08f9) (w 0x2d8c5334bf989da 0x2d8e2b1858894cf 0x31163ea8721064d 0x299e0a282f314ce)) (q (w 0x31560fb81ef0b11 0x124429f84d510e1 0x17c34f86b890e3 0x1bbc374819a8d73) (w 0x17e42fd894298b3 0x3c00a87a698c3 0x28ca631c9230032 0x65c2a582fb18ca)))))) (q (q (q (q (q (w 0x17942f3894298cf 0x29560ba8a5498d7 0x1d5e375875708a1 0x98413180250305) (w 0x260c2a286548307 0x75c16f4c6d8f56 0xdfc2664c6f839a 0x258a638c607034e)) (q (w 0x31d6175827913a2 0x31ee20f802b071d 0x16f41544c8586b6 0x35413c42a98b72) (w 0x2232643c2450bee 0x2b22644c9470472 0x10c44894ac98c12 0x322626c8c889917))) (q (q (w 0x12a2258c61f0961 0x144c28783590bba 0x276e29f89da991b 0x1e7630f879d0c1d) (w 0x19b2647c52113bd 0x132a648c9530bf2 0x275c4984b7f96fe 0x1e6c4d783e916fe)) (q (w 0x183c3d587b313fa 0x171c2fa85130a7e 0x19b43018c8a935f 0x252c64489af12a6) (w 0x70c14a88c31152 0xcec0e281bd051e 0x144428a82190512 0x223411c89470662)))) (q (q (q (w 0xcee2198c628663 0x1a4c63184ed068d 0xebc1d583a50a22 0x38c3aa49af8a26) (w 0x13c40288c85035a 0x181c5f484d1090e 0x2c9449189bf06ee 0x26bc4a584310866)) (q (w 0xeac1d281d90a22 0x1d524d7c513075e 0x6b420680e300ca 0x13c427480510482) (w 0xddc3038be909a2 0x10cc5928923137e 0x76428881d30862 0x144c1d783ab074a))) (q (q (w 0xcc4619893a80cb 0x24ec4d780651296 0x2fd44a742418662 0x12ac5eb84a88663) (w 0xeae20a873e874b 0x13221d7c6011745 0x1944a54755836e 0x1444277875480cb)) (q (w 0x1d5603285fb0a26 0x248c34784110b09 0x8f411f84e7068e 0x14440e980650eaa) (w 0x904289850f03b2 0x74e09f87be80cb 0x118423189531066 0x8f612088db0432))))) (q (q (q (q (w 0x191a11fc2bb129d 0x104628785150bb2 0x76449881850955 0x616289850f03ba) (w 0x1d5628985111591 0xcc24d7c5d91799 0x143c28a82ab0576 0x2b2623a89528663)) (q (w 0x61649885df0309 0xbac1768ac91065 0x7a40f6849e9593 0xa1456488c283db) (w 0x90446d82190656 0x179c30787b50e42 0x203a5bfc0651276 0x244c5bf814915b2))) (q (q (w 0x135c12088db0862 0x6142e280651276 0x135c6468930830b 0x10cc11e8922901f) (w 0x171c032893b101e 0x61664581851152 0x17e411ec5cf1355 0x11a41468316901f)) (q (w 0x144428a86790cda 0x26ae2fc81dd03b2 0x29144b780f704f1 0x244c1968ac90e32) (w 0x55412285cb0576 0xa4c46188a9085e 0x90446d8219051a 0x253c12089ab1246)))) (q (q (q (w 0x26ae0c2894b101e 0x17d4564c28d1185 0x252c032893b1356 0x26f419249ab830a) (w 0x276e26a89da96ff 0x2e8e0c282931295 0x86406a833115d1 0x1972198c24111b6)) (q (w 0x186c342892302aa 0x86419889130bfa 0x173c032893b0a7e 0xa34461824111b6) (w 0x17b410c89db129e 0x26ac4a980651276 0x2e8c45481851296 0x1e8411f826295d3))) (q (q (w 0xcc413c891301ee 0x19449d85ed048a 0x27b4564824111b6 0xcac38c871b12de) (w 0x251c11d87ed02a6 0x254c46d821915d2 0x9040c2894b1356 0x1965d188a90b9a)) (q (w 0x12aa11fc2ed1591 0x19449885d1037a 0x252c4d58953047e 0x236c289850f030a) (w 0xcaa032c88d0482 0x714446418582aa 0x1714307406580ca 0x8fe02a8c2e838b))))))) (q (q (q (q (q (q (w 0x2232120c54313bd 0xa544464331851a 0x26ae61189128fdb 0x14544a785cf0c8d) (w 0x28246434ac98a1e 0xb841768c909413 0x98a574c5110a2a 0x172c46182451392)) (q (w 0x236c14988a90576 0x2b261988ac90fda 0x1bec4b78c871355 0x2ba414988a91592) (w 0xcc446187ed11b6 0x187c31d49ab911a 0x26ae2e989aa9593 0x98c13c809f0305))) (q (q (w 0x16ac03e8199048a 0x187c2e582bb146a 0x25c43ea87050e22 0x27e17684b10f9a) (w 0xcc40ee826b0841 0x185430885150b7e 0x22320c1c9ab0a26 0x16ae0c189470a02)) (q (w 0x1f42b9832114d9 0x1e144b887950fa2 0x14fc28c878113fa 0x11d448946118c3e) (w 0x7641468317085e 0x184c4a9866d03ba 0x144428a81830c32 0xc5a4d5c88d0fda)))) (q (q (q (w 0x26ac49184690662 0x254c33681dd03b2 0x14540c186190c26 0x191a0ecc7ed0a22) (w 0x186430b85150a1e 0x17b404f41dd8306 0x24ec46188a9013f 0x23d4277828d0526)) (q (w 0x236c2d581d90306 0x22340ee894f0fda 0x7660578b408307 0x7762518b910939) (w 0x162420584331245 0x19428785110a06 0x43a032c1831296 0x2232087c25501be))) (q (q (w 0x2c72032c94700ca 0xacc31d431785ce 0x13c43aa43318c46 0x1d5449d45ab9276) (w 0x252a309c4d309b2 0x252a30bc1830862 0x223403281830c26 0x186623188328c27)) (q (w 0x104646d868d0821 0x1ed439087db0c31 0xaac2e284db0c1e 0x176456b864f1262) (w 0x1794032850f0a2a 0x60c4a5846112a6 0x248c30b89130822 0x187c5384411929e))))) (q (q (q (q (w 0x260c53885aa8a1f 0x179430f860f0f56 0x248c446846112a6 0x252c03284110b86) (w 0x184c30b89130306 0x17944cd89668a2b 0x11844a945ab8b86 0x266c28746138b56)) (q (w 0x254c17e86188eab 0x185c489892308c2 0x24ea28ac5151186 0x144426984d917d2) (w 0x184c0c1894b0a26 0x104430b89130a2a 0x1940c1894b1246 0x17c35d86ee80cb))) (q (q (w 0x14460aa8bd08823 0x60c4a5843300c9 0x60e36286e680cb 0xb9c3794513833a) (w 0x168425c451585e2 0x184e29f8a710b43 0x185e103820b0971 0x242230cc193038d)) (q (w 0x56c24647ed82a6 0x2236292863a9067 0x1c4a311c6230c75 0x97a164c2c90396) (w 0x2232389c2b702fa 0x102c1c6488d857a 0x10045ad48a989d2 0x236e5a8847c9187)))) (q (q (q (w 0x1332311c2af0c45 0xf442b848f58356 0x189c57543d1879a 0x248e2a3865a9227) (w 0x24c6313829b0cb1 0x2b9249dc6050501 0x1a2c46949478c56 0x364051494b8d12)) (q (w 0x12f654f84bc81b3 0x28e08080d70145 0x12a206bc5b90951 0xc124a7c49509be) (w 0x1940ef430580ca 0xb7603282dc83bf 0x2a124a9c0651451 0x19452349ab80ca))) (q (q (w 0xc3e032830e9453 0x28aa166c0650599 0x1940074a2b80ca 0x560328014801f) (w 0x227200cc0650031 0x19455c489d80ca 0x2a160328b22948f 0x2e6a55cc0651851)) (q (w 0x1941144ae980ca 0x2bae0328c268453 0x2cc2591c065165d 0x19443a4b2f80ca) (w 0x1960328a5490eb 0x1bca52ac00f0f51 0x643d14b3185d2 0x643b84b51801e)))))) (q (q (q (q (q (w 0x10041fb8ae49723 0x6400a87a49737 0x13c41c64ba3801e 0x1a0433f892497a3) (w 0x6400a8a5497af 0x61c29584aa94ab 0x643af452b89ee 0x10c5f04bf5801e)) (q (w 0x309e15d86429847 0x312a614c5a504c1 0x545c84c2f89ca 0xadc3794b91801e) (w 0xafc3fd4c4b855a 0x1f5e0a987d69913 0x2f02251c4910945 0x8d40ef4c8b8a06))) (q (q (w 0x140c0e38c8d845a 0x5640b088229923 0xc4418681de9927 0x6840418056861b) (w 0x102c281858c8107 0xadc0be8260992b 0x326610e8324992f 0x2d425fac01517e9)) (q (w 0x81c0ce4b51802a 0x1e942788850833b 0x140c1188c94840f 0xd341034c9b8472) (w 0x32762a38656840f 0x2b9c04d81f50325 0x273c5d54c9f838e 0x71a5d5c60917ee)))) (q (q (q (w 0x103464f457f8afe 0x151c2b94c9f80d2 0x149c2eb80d69943 0x240206bcb9d09ee) (w 0x1322651c0e501be 0xc4c55c4ca5939e 0x2ae6342864a8627 0x1f250fc187143d)) (q (w 0x154c264498f931e 0x329e23388028aa7 0x2a92654c6891739 0x13dc2554aa58a7e) (w 0x1540d84cab8a4e 0x32b6390879e8363 0x69c32b853d0991 0x24ac46987a705da))) (q (q (w 0x328657b8ca0995f 0x2c72658c70904f1 0x2e5e313824b172e 0x2aca659c5a50cad) (w 0x65c25c4cb5968e 0x147c64745438a86 0x323e10486568a3f 0x186a65bc401119d)) (q (w 0x12b265cc5f90cf2 0x200a65dc52906aa 0x154a65ec45b08ca 0xe02032c1df00ca) (w 0xf5e1c8839507ae 0x30222a9c2f118b1 0x2f1c5594c09832a 0x32fe1888280978f))))) (q (q (q (q (w 0x12325d5c1a51756 0x100c2c74cc1880e 0x17cc2fb88be9987 0x331e54a8ba4998b) (w 0x19725d5c6091755 0xb8c598421b8436 0x272e16e89ca9663 0x2f12194c2230651)) (q (w 0x7a41644bc58236 0xb2616e864a83d3 0x32ae0b98cab10d5 0x99259ccb39068d) (w 0x186a0f4c26303d2 0x5b41824cc989da 0x18a41f1866c82db 0x333622e8b509997))) (q (q (w 0x11f2667c4f90c35 0x18ac3254cd18aa2 0x5bc297830e99a7 0x335e0ae881c99ab) (w 0x63e1ae818f095d 0xeba618c5d71861 0x136c48e43af8ab6 0x62c6174cd9924a)) (q (w 0xc141d7435d86ba 0x222216ac2cd05aa 0x1364496430589ae 0xdcc66843af9266) (w 0x14be29781de985f 0x77a5f2c55117c9 0x27cc2cf47af8f5e 0xbb450c832719a3)))) (q (q (q (w 0x33760a4880699b7 0x271a66fc62b0c9d 0x187459c4ce19306 0x156c5744b398b72) (w 0x157e2af8a6899c7 0x2ab63238aad119d 0x1eba551caa31791 0x14d63278535061a)) (q (w 0x2e923d7c5330c8d 0x57c04c4ce58e16 0x157e665855e99cf 0x32fa674c2a305bd) (w 0x8746254cbf8352 0x9062a0824099d7 0x10041ca84bf071d 0x332c534845b1006))) (q (q (w 0x291225fc6010ce6 0x182465f4cd199a2 0xbb45bf8262997f 0x173c2674b7f848a) (w 0x2c2e3038b0a899f 0x30ba65dc4f51975 0x174460a4c2f89d2 0x2c5e2f78b16982b)) (q (w 0x2702576c68915d9 0x170c3a74ced8bca 0x2ae62e78ab88e9f 0x1d42667c5d1199d) (w 0x5e465547518be2 0x63e2ef818e9957 0x2f92621c5c71885 0x175c3d74be589d2)))))))) (q (q (q (q (q (q (q (w 0x23ce2e688f28f5f 0x276a55bc4d9156d 0x135430849db8bda 0x12c62f684b08c23) (w 0x362153c5cb054d 0x105405140d9849a 0x9362e68c968147 0x309a5cac5cb1729)) (q (w 0x172453f4c278b96 0x150e2fa854294ff 0x319a52dc5e114b5 0x141c28f4c678be2) (w 0x90628482408a3f 0x184a58ac5c71629 0xbdc5cb46138bda 0x2a8e26a8aa2972f))) (q (q (w 0x14d264bc15f193d 0x175c65545358bae 0x36620a80d8993f 0x14d25cbc5f1172d) (w 0x1a14603453585ba 0x119c6664cab8b9e 0x1934316852e99df 0x1632297c2dd0c96)) (q (w 0x77a2abc3f90aae 0x14d42dc862d143e 0x16d42dd82808a6b 0x329e22e8ca68b77) (w 0xc442dd864f0a66 0xae44098535033e 0x1582188c86f0556 0x20c1c9847d07ba)))) (q (q (q (w 0x20e1bd81a700ae 0x132a1eeccd1064d 0x1c4407987510852 0xbb45d287d50f9e) (w 0x14d62a3865c8853 0x2c8a668c6831825 0xc144434cf18a6e 0x33ce176887a860b)) (q (w 0x250a67ac37b0695 0x229267bc93909ae 0x247a67cc8a309ae 0x2b440ef49cd939a) (w 0x209a515c5db1456 0x153c5574ad18032 0x2abe0ba817910ee 0x5400c800f0699))) (q (q (w 0xebe4fc83ae99f7 0x27e62dc85b10c95 0x33f640484db1021 0x217265bccb70729) (w 0x24d267fc86b09b6 0x14d43794d018b9a 0x14d615682b70a2a 0x1c4c12f817f0009)) (q (w 0x33ac29a4d038b9a 0x341628a83dc8a6b 0x341e49a8cab1239 0x2494684c6851351) (w 0x18ac4674d0b92aa 0x224465588849a1b 0x2dc4bd4d0f885e 0x17ec2ec8cc89a23))))) (q (q (q (q (w 0xb5616a899c9993 0x344e1b18a1714c1 0x267c41b8aa7194d 0x345646f89270d1a) (w 0x176431488b71301 0x20ce2068832916f 0x14541938ceb0655 0x343e2188d0e99d7)) (q (w 0x4a268bc0bb12f5 0x275a039c0730176 0x64a094c49509c6 0x72c1814d1983ee) (w 0xb841ee895c8607 0x77a18ac281062a 0xa34493420d841a 0x22ea68dcd0f085e))) (q (q (w 0x200a68dcd1b085e 0x26aa68ec62b187a 0xa042de8851187a 0x192c32381f9061a) (w 0x69430484671a3a 0x27524d5c28d10de 0x19c65b41318262 0x328c68e835b06ba)) (q (w 0x4c414689ab08ce 0x2142098c4f11356 0x192c4fc8d1d06e6 0x314c1ee49ab89e2) (w 0x4fc629c2f30fb6 0x12fc01580c0996f 0x30ac1a9897b14f2 0x156c22d89cb1006)))) (q (q (q (w 0x22dc1878ae91996 0xaac65b895d0c52 0x182409888371356 0xa3446f88ad10de) (w 0x21b404141318bb2 0x20e47580bb1202 0x29ec2338d1d12ca 0xae4188881302b2)) (q (w 0x20c3274311851a 0x56453d84671a3a 0x2f3467a4083851a 0x12fe2de825510a2) (w 0x260c4f68c9d1a05 0x291438c871b0b4a 0x17344098149064e 0xa0449a808305c2))) (q (q (w 0x30c06983111756 0x23fc4a481a50c12 0x12fc4aa87b112ba 0x156e2ec828d10de) (w 0xc444098d171945 0x1862188c28d0572 0x23ae2aa8619839a 0x16c0e382330fe1)) (q (w 0x3f4681817b00b2 0x27b43668c9d04be 0x1c6c38e85a51306 0x5241938a450e32) (w 0xb8418688130b9a 0x2eac1408083126a 0x23fc4a481a50c12 0xa344aa895d10de)))))) (q (q (q (q (q (w 0x1ec42ad84f10622 0x20e27885d9051a 0xb7440981490629 0x24d42e680830556) (w 0x2f346518bab197e 0x69430484f1097e 0xa3445688df10de 0x20e34486730bb2)) (q (w 0x16e45c18b6512c9 0x214423e89eb0726 0x2404436837b17ee 0x204c68881a5179a) (w 0x32dc278828d0572 0x1a244ae8083106e 0x22b446f81310ce6 0x3422041c5d9051a))) (q (q (w 0x20c46385fb09de 0x249a041cd0f1a36 0xa544634131885e 0x20e68780830512) (w 0x298216ec2210a29 0x21420c5c4950316 0x338a186c34d0696 0xc4633989cb116e)) (q (w 0xb7619382dd0659 0x33ac16e81c91895 0x20e21880828393 0x98a16ec2f307b9) (w 0x10341ca4315848e 0x1ea22adc359097f 0x49c29b46cd816e 0x8ac0ef8b230222)))) (q (q (q (w 0x2dc53741118466 0x8ce05b8900824f 0x44424a8ca5152d 0x13bc2fd81c70456) (w 0x1e9c0d381c70476 0xaac0bd8073024e 0x13bc42c826304ca 0x97c0f1832c8223)) (q (w 0x1f5432c422b856e 0x9cc14c471d8e22 0x4fc50442998106 0xd74657485185d6) (w 0x164c2e68d07092a 0x201c03481111a22 0x4d40a981490fd2 0x2654342880f048a))) (q (q (w 0x18dc2fd84ef0c36 0x32bc24a8d069357 0x44403985930b9a 0x201c3f48d1102ae) (w 0xaac15c80590446 0x26ac50480fd0656 0x334468582450bee 0x1b3c38489ed05da)) (q (w 0x1f544b787190e1e 0x1a1449587510e22 0x13bc30d8995101e 0x35431b85fb0bb2) (w 0x22c360807e80e7 0x196c57c803b07aa 0x4bc07e832b0392 0x1f54039882b027e))))) (q (q (q (q (w 0x1c4436786df0e32 0x1d44176870f12de 0x1a144ca892b1242 0x3344407861b1a16) (w 0x18dc14c85fb09de 0x10c42ec80d50bee 0x2b4a039c42f0106 0x1c4456387d50556)) (q (w 0xbf449a8c870b9a 0xb5468a895d15ae 0xa5443789270d1a 0x17dc2178073063e) (w 0x1ce21885d90106 0x3424045c42f1141 0x1cc45685fb09de 0x9cc14b40738862))) (q (q (w 0x2242041c0730106 0x1ce03981118862 0x1cc0e4c6871991 0x176416440738106) (w 0xa666468aec8107 0x249a164cc931001 0x641a443d58862 0xd8c1af83b1002a)) (q (w 0x1ce62b807286c7 0x9f24d5c2451709 0x6ec263427d81aa 0x272e2da85b909a2) (w 0x29aa530c2230fb9 0xa04325864704a6 0x20404a42538b76 0xf041ed8014812b)))) (q (q (q (w 0x29ae1a489068b77 0x23ca537c2550501 0x5e42df40b5816a 0x3042124a7b82ee) (w 0x14cc1b18019001e 0x13fc30d4ac78bb2 0x2ba62ec8bee95a7 0x2e7406b862b06c5)) (q (w 0x2bb6024839281af 0x77a57cc3f90725 0x18b450f8c8d104a 0x13de27b85270b72) (w 0x35a293c0b11885 0x251c467482589ee 0x25ae19b896a928f 0x30250fc15d08fd))) (q (q (w 0x26cc6434b23814a 0x2d961b1841c9367 0x23b216cc2d91455 0x16140e18517158a) (w 0x12444cc853d192a 0xd4c6314a2b8816 0xc9c1108b309757 0x1bc422a4bf7865a)) (q (w 0x15041b3899888ab 0x1954105854c990f 0x2c5a2a6c5a30616 0xfec45a4b178a7e) (w 0x324e12e8bc8916b 0x275a651c21d18b1 0x136c46a4ca589fa 0x335c43e4caf91ba))))))) (q (q (q (q (q (q (w 0x332606a8750996f 0x335e1ca804b0719 0x2e9262fc2b918bd 0x100c0074ce39306) (w 0x20946544ceb87f2 0x20963448565193e 0x32044678629128d 0x1a2c46f4947954e)) (q (w 0x1a9c37b468b8d06 0x33cc44a4ca9844e 0x33d64d1853699e7 0x222c26d84a1125d) (w 0x13c426644a1928a 0xaec4d0492f86ee 0x341e146888a928b 0x342e21984611241))) (q (q (w 0x174c5fc8667180d 0x343e683894897f3 0x254448888c11a16 0x1dee3bd860e9a17) (w 0x5400780190eb1 0x251268bcc3d0eb3 0x270a4a2c13f05e6 0x12841d74d1b8bc2)) (q (w 0x23644068ad71496 0x229c4a282c50c1e 0x25c44fa863b1a36 0x170c67687cd0f9e) (w 0x253468389490bca 0x142428685071a2e 0x117c22c88310eb2 0x23044888d0b08c6)))) (q (q (q (w 0x128421989208943 0x131a250c8c11a1e 0x158c62a450789da 0x1d660e6839f0806) (w 0x2036494868f12ad 0x1f1c32b85691729 0x2dfc37d87051306 0x187c2e5824504c6)) (q (w 0xd645d748318be2 0xbec0cb8bc6929b 0x1540d64bc78be2 0x30620d6c4c9098e) (w 0x32b42ba4c198be2 0x32b619b864a8aeb 0x2342683c2b910ad 0x25844654d0b8862))) (q (q (w 0x1f624b0c8e31076 0x1f8a3ecc153027e 0x343e3ec8823027a 0x116468bc2891105) (w 0x347e14488909a37 0x346c690c4310516 0x26bc060897a9a37 0x268c64083b09a47)) (q (w 0x241c69182d702c2 0xd22692c68d002e 0x30f45938a851536 0x220c68d8907135e) (w 0x346c69082831a4a 0x2a1445449af8512 0x3c5ad8ba30692 0x29aa68dc0150032))))) (q (q (q (q (w 0x2cbc00a80190762 0x16b44cb4b2f8812 0x348623180ec932f 0x117c00a4d25937e) (w 0x29ae22c8a6b1a4f 0x1164535845f0761 0x34a62da842c94d7 0x640078c3d14d5)) (q (w 0x240764a6b88b2 0x29ae22f8a6a9a57 0x18fe31f85930c85 0x12b2321c5450cb5) (w 0xd2227ec35909fa 0x149a696c0eb01c6 0x274460b4527858a 0x34be1768a1b064e))) (q (q (w 0x131a570cb3115c1 0x34c62fd849509c2 0x1082699c5dd16c9 0x38c0554d358b66) (w 0xa543af40ab84aa 0x1de42cd860e9a6f 0x2fb22cdc5c513ea 0x217c31d87770b32)) (q (w 0x166e2cd87c10b8a 0x1c621f7c3ef0a35 0xc9c2c9851b966a 0x34e615c8a6697db) (w 0x299a257c4e1095d 0x9042b84d3b8576 0x3be05280ee9a7b 0xf061cf83c116c5)))) (q (q (q (w 0x13324d9c2451365 0xddc5b1c17502f2 0x295269fc8550c0e 0x227a6a0c47108d6) (w 0x1a3c6094d438862 0xdb439786ee9a8b 0x2f2455b83d103c6 0x5e40ba8aaa87a3)) (q (w 0x2ade277875e9557 0x1d7a6a3c4fb0ebd 0x3526009800d002e 0x187c2f2899b0cad) (w 0x18bc53d4d4b8b86 0x2aae1bb8aaa8c5f 0x2daa6a6c5030ebd 0x4c006801706e2))) (q (q (w 0x11b423983b096d7 0x5cc27a89d69a9f 0xbf42584d5182f2 0x5e40b98a869aa7) (w 0x1d7a543c4ab0a72 0x4c00680170526 0x1e8c58d881a9aab 0x5dc00b82ed05e6)) (q (w 0xb840ba8013001a 0x5cc0e78a869637 0x351e6a38a8782f2 0x355e4218b5904e1) (w 0x351a58ec2f71639 0x174c20e4d478ba2 0x356e21989009ab3 0x3400b8d5d9ab2)))))) (q (q (q (q (q (w 0x10fc31a4d5f8026 0x18bc1d8463583b6 0x17f453d863508e2 0x10bc3c883530ba6) (w 0x5c6af843310de 0x2112317c013001a 0xa343af46358a7e 0x10b46a780ed1abf)) (q (w 0x1e4461e85fd16d6 0x3400b85cf085e 0x5c6ad862f0026 0x12da317c013001a) (w 0xd425b5c4b9170e 0x1124394c6f50e52 0x18e62228638970f 0x27b43bb870711e5))) (q (q (w 0x275a383c17f0b9a 0x353e27c817902e6 0x88c0e380690f6d 0x4c00680170432) (w 0x34da6adc17502e6 0x34de009800d002e 0x13344e786791351 0x5e40ba85650992)) (q (w 0x18bc42c85fb03aa 0x268c091848c9ac3 0x5c55b8d609ac7 0x15ca55bc013001a) (w 0x135429f861f131e 0xa343d1498f8a32 0x2adc3d2884f013e 0x5c69b876d107e)))) (q (q (q (w 0x29ea427c013001a 0x213e42788770bf2 0x1de41318c7f1609 0x1f43e387c10e0a) (w 0x1e8c122884f0c3a 0x2adc3d284d5051a 0x20fc15d85c90a32 0x3400b8d370eda)) (q (w 0x35543d485d30026 0x4c006801710e6 0xaec15f8d56909f 0x5cc00981770556) (w 0x213c6a3885c94f7 0x4c00680170aca 0x193467a8906909f 0x1e8c6ad8b7e90bb))) (q (q (w 0x17341468505128e 0xb7c3d48d490246 0x2b442e82ab04da 0x15946a7876312f6) (w 0x34dc3b681db039e 0x173c009800d002e 0x18bc42c884f0d0a 0x241c1ac885c83b7)) (q (w 0x9b421042df839e 0x159416f884f8bb6 0x187458d8abe85bf 0x260c610864f0b6a) (w 0x33fc2e2860f0f56 0x15944838ad70ec6 0x10c43c885db039e 0x240433988770bca))))) (q (q (q (q (w 0xb7c346876d03b6 0x5c009862f10b2 0x1d7a0e7c84f001a 0x2a1c67f42df851e) (w 0x213e67f85df09a6 0x76c42ec4311201 0x251e0098017001a 0x5c009800d05bd)) (q (w 0xd3c28c859a85bf 0x240456b841d0ec6 0x4c00b800d03b6 0xafc2b2884f0bc2) (w 0x76c48081cf10e6 0x4c00d82df0eda 0xcb200dc00d002e 0x24ba0e7c22302a6))) (q (q (w 0x1364430883f0c0e 0x76c480817902ea 0xb7e0098017001a 0x216200dcad90035) (w 0x251c3c8862f08c2 0x213e0098017001a 0x2a1e2318b15104d 0x1c4460c84631035)) (q (w 0x21dc2f2860f0f6a 0x6c3d485c7109e 0x21640ed890105be 0x344a387910c5e) (w 0xa0255bc013002e 0xc1e30580e9060e 0x2acc17f804507a1 0x1e9429f84b10996)))) (q (q (q (w 0x75422f85611556 0x260c4fe877710ca 0x209c3d9879b0f56 0xcc40bb8175060e) (w 0x25c456b87630a32 0x171c2f2860f0f5a 0x21dc4a3879105be 0x15940ed8901109e)) (q (w 0x26bc439801b0f52 0x4c0068ab70f46 0x5d63178859002e 0x1a40af845f149d) (w 0x1fe43db883f081a 0xbcc62f89090432 0x754095813f03a6 0x1ed4390862f10b2))) (q (q (w 0x1e4416f876d0c1e 0x213c43b85e5128e 0x5d400d87a90b8e 0x5c00681db1202) (w 0x118c42c401b8026 0x344a387910c5e 0x6c40d8013002e 0x65426887a48037)) (q (w 0x118c09f882682eb 0x5dc0aa8c6282ef 0x6c1d083a7075a 0x756282880e82ef) (w 0xe420edc66f1579 0x118419d42df80d2 0x6c1d683a1074e 0x91415d8c0c860f)))))))))) (q (q (q (q (q (w 0x200c1a48d588677 0xe841d683a7060e 0x81c3af43078036 0x2e9429e8174840f) (w 0xd2c1a6865d1032 0xcac38c89830036 0x141416f417585da 0x1d7c0ba82230f6e)) (q (w 0xd242fe8d5f0f46 0x1dcc0bb801b0696 0x34846314175860e 0xd2c1d68433085a) (w 0x240400d83a1074e 0x241c3b8417782ea 0x136429f8d4b05bf 0xd240bb86070f4a))) (q (q (w 0x9cc0ba89010036 0x5de183877305da 0xbcc2d584d9040d 0x3a448388270ee2) (w 0x5dc3d1860b085a 0xd2c1a481751202 0x5d618387730036 0x16b400d83490839)) (q (w 0x183c2e182de82ef 0x131c1088560840f 0x5dc27882df899a 0x6c1a583a70ca6) (w 0x5de3af8565069a 0x1eac3b8898319d9 0x2daa103c207120e 0xd2410343d18e5e)))) (q (q (q (w 0x17b426c853f0036 0x2b8a0bbc1770f4a 0x5dc4018175052a 0x6c1d083ad074e) (w 0x178420e41778ebe 0x5dc1838772840f 0xc1e2768b6c82ef 0xa9c161817d1851)) (q (w 0x10c4592462f8b9a 0xeb41d083a702ee 0x10742e989010036 0xc1a1d3c01b0692) (w 0x13ec4a943078bf6 0xb1c65089de8f6f 0x1fe62268447056a 0xdf42df84430031))) (q (q (w 0x31e44a94443892a 0x248c3794819871a 0x1fe403e484f8a2a 0x146430f874f18da) (w 0x1eac4c187ad12e2 0x2bfa3fcc7b30f36 0xe9a30bc4910c2e 0x64432cb5b001e)) (q (w 0x116c484c40115d6 0x251e33c8c81091a 0xc72030c0610129 0x2565bb8b6709da) (w 0x22c2527c42f1255 0x25fa555c95d0526 0x7be0e681ef03ee 0x285a4bfcaab1129))))) (q (q (q (q (w 0xaec53e4a17806e 0x13544ac4a7d8b96 0x64c24889e503de 0x5ec1a783591272) (w 0x2b4019841d04b6 0x232c12281c10842 0x174c2fd85ff18c2 0x7bc0e089a883df)) (q (w 0x2aae14a88e283df 0x64a55bc95d112a 0x26a57fc92b0ab6 0x56c57f81f5090e) (w 0x27b438d81cf0fe6 0x6fc0de88cb145a 0x96c0bd81c1051a 0xaec2e5868f12b2))) (q (q (w 0x7bc495868512be 0x6f62d2807c8137 0x4e438287c304c2 0x172c28c8bc90efa) (w 0x26e50b809a95ff 0xde01b80331731 0x11cc5b3c46d15c9 0x1a6c217891b187a)) (q (w 0x26c240831f0aca 0x25fc44a81ef156e 0x39c3b941ef92ba 0x30a64df8b7781c2) (w 0x64c614875916cd 0x10bc48d803708e6 0x96c0f789590a02 0x25fc44a8ab70136)))) (q (w 0x11b45b241ef92ba 0x174c217891b08e6 0x22540f78ab70136 0x293a04dc95d12fe) (w 0x1ef8d0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335409),(19,342311506240749574),(27,16711458949),(33,108203214755541699262603271),(48,7674566198024459092103),(50,4990069519723467428909853051265186),(57,139103724535895),(59,1067447680156934276),(61,47522050948155554692703369871835144196),(62,14020088513050473963580),(65,9445872513895646904477),(67,131401304367238),(69,123157382619188),(74,9187442431737287721093),(77,1144005025732739192),(79,314474553079777614694311190581),(81,129660504112334830194294803),(85,968374535534575763),(90,11363649242107862032389),(104,1787965339640979460),(107,9445872508951535927465),(108,15827698258648691277843),(119,963857191810539654),(120,117659959279767),(121,3449191),(135,100615985537171),(136,16644374615),(137,8080475631340185878675),(147,846764701547470995),(148,15504023716),(152,136354475212887),(156,3481957),(167,12986944727638283100177),(180,224307217989731),(181,216060880781411),(182,9408979014204631015586),(183,1148557009375518910),(184,13208413748962578186278),(186,7932757550916841644097),(187,968354193227153521),(192,1315079681447600132),(193,1328620168083259436),(194,1441205211435089968),(197,1044962122512277637),(199,1044961022799421573),(200,810742502202318980),(201,1026919682631049348),(205,1324087980348203014),(206,1324114369768120326),(214,609138438975003871658447847592),(215,1035923583082487942),(216,1035937327917416615),(222,14020088508101865996339),(226,1693419988264484965),(228,139104932913345),(229,1806001728584532012),(231,1441214007528095761),(233,38387859407305049750503455),(234,140204713124009),(236,3456759802610970293228846919682433648594952196),(237,1148557009912398039),(238,7221260810945623479514783197593604),(239,102266259734690),(244,419248481433552829839782970026420777222164),(246,107598678058756990325727277),(247,9482770507296993689687),(257,10551758312384275669014),(259,1605813),(262,860289795288826018),(269,38387453349228756192198673),(276,869296994543542434),(277,96725429056282854917668884),(280,8818588628804915822788),(281,9150292207624044707960),(286,1148557009912512744),(287,135254359990407),(288,279808000370424893023302664236),(294,11363649248705133297709),(296,815236205016940691),(297,348491185552484619823908299281495615570070),(300,837769598330101906),(303,1387141674136010772),(308,136905774579798),(309,102266796662933),(314,1396149973036613654),(315,11437445232199360462895),(318,100066162040855),(332,626470506219336873336548696226),(338,1108019663919866011),(339,14020088513050473570349),(340,1022421581635739802),(356,8301899612812734611484),(357,307041168527758110209454997532),(358,1139516821281816738),(361,13208413752811003355174),(362,9408979022453518377122),(364,9445872508948314439842),(365,1153060609606459549),(366,314471831225602388769533845524),(367,628947897750361596845895565510),(385,311992928758686608703401328670),(386,1035953269896061033),(387,75264155684695099590377606),(389,210015244410942),(390,574474000446768720772995268740),(391,1148522920622260386),(392,631425893596686128685377667229),(393,633902378470293668715352744098),(394,11363716799951167463444),(395,14093884494345342033979),(396,1144019871287656606),(397,1144019871287582878),(398,126458200121478),(401,26296534901074886576562205),(404,314470925933212750347396972561),(408,14020088509751603191861),(413,309520675531379683284700364822),(415,1491011),(416,9187519006129790566568),(417,127558718456006),(418,62871706577752443885592712),(419,9187550532977523703905),(420,887298196832829572),(421,896305396087570564),(422,124804368744580),(424,178125984538628),(430,1099005318040723589),(433,125908712800453),(438,1468220762757849094),(439,1468229558850871302),(448,1035945575865442438),(462,15053020595190753755202),(464,923326993851793540),(466,604186074354943536044875022504),(467,80273342496881),(469,1032478869355459468289835941907),(470,986377388634980484),(471,1080990369707925609),(472,119860593524899),(474,178126320082948),(480,5152328797761643523429053203087534),(487,108203214755541699263078479),(488,8053003013385211921342655961415758),(490,136354475016279),(491,8560325195776425787526),(494,314471831225611399818488578068),(503,111225344864159682825822285),(510,77078319244940828349309135),(520,262460819450183652363227676676),(524,1837518131762454546),(532,314470925933374893678213390389),(542,15237560094622271291418),(545,40878710350326971185412930189026091155),(554,307041169708493860410606764060),(572,139653010866334),(574,1071984270166769830),(581,9335178535359395365025),(585,118210789040263),(587,15436906723),(592,7181353014),(593,107598678058758090038738980),(594,1720444884026318879),(598,1062977070777794724),(599,75264635322576059558822052),(600,14093884498193834369086),(606,3992006273587599942543473592109929952285392934),(607,1044958821762605192),(608,9408961004756541432034),(609,1121523314164293729),(610,131404995559591),(613,13208440776058035019846),(615,140204713124028),(635,633901773933556344464017268898),(638,129757741392036),(643,9187586565073077551302),(645,11363739315200122454036),(647,1720444885033427047),(648,11806479210458210877493),(649,32040297616812779986280454),(650,14905541226988472623148),(653,1445725307562541118),(655,309519165997544756919495245870),(659,11363757365882650009629),(661,9003096601389706879145),(663,77380587606848376122130589),(666,1000293939306801604551871209504),(667,1080994217999302828),(668,1135039063399170220),(669,1135037413527748780),(673,108203030288100962167349295),(678,945896811412529749650169290830),(681,2576128482599459764189059174686726),(682,1144046262788145329),(683,9445818460806728515759),(685,1044961022732017800),(686,1144046262788341966),(687,633902378470275652120437309614),(688,1144046262788145326),(689,1144045712428351662),(694,1616862093402579047),(695,106389641581193717604556832),(698,11843318662559812943920),(699,13577312602188096593959),(703,636374026791905837972515487880),(714,1387154319325175837),(717,37783396461468940560269372),(719,210015244238899),(720,108203399286036679835312166),(725,572025880273813566),(733,1076480171736342663),(776,108505778346419773397311553),(777,115465624213973144286584870),(779,7261894955399589720474234959290400),(780,4706083583113257596556229586518148),(785,14020088509751603241019),(791,114859316620751259287593005),(792,1148555905367113890),(794,38387564200849226951163935),(796,14020088509751603503195),(799,1711436585126035516),(800,940872213290279993158461399100),(801,1720444884227842110),(804,1720444885033402455),(806,140754468831420),(808,3383639),(813,210015244632126),(814,4685968426419525910560),(815,14094388902452215595070),(816,9482775005948148465842),(817,141304157659311),(818,117659958976631),(837,1157564208629350464),(847,1751936540138848260),(848,1396185707164516383),(849,1787965337157812228),(850,9187541525778134745284),(851,1751958533056086060),(852,3318039),(853,1842008532686258180),(854,3514711),(855,126035128903311657187844116),(856,11843332145867213127700),(857,3514653),(858,11843318661460032880688),(859,124826092412252981700476978),(860,2435051291319650533380),(861,3252489),(862,3318025),(864,3318031),(865,3547409),(866,1769972931565568044),(867,38385793097219529056239648),(870,6641535013599545688116),(871,3514649),(872,3547417),(875,3318043),(876,19275672069133640936976286897315938316),(877,14056927951404959334448),(878,3547421),(879,3514655),(880,3547423),(882,3186983),(884,3252519),(885,14352044320389790793794),(886,14499618272979467206722),(887,1783483730447679532),(888,12876304794493026664514),(889,1819512527466643500),(890,1842030525603495980),(894,14093884498192089227295),(895,14020097521897922011165),(898,3547445),(899,126034501659974902866935813),(901,3137847),(904,3547447),(905,11363649248705133256724),(906,1482899),(910,1400689311288836158),(912,3547457),(913,3187015),(915,3318085),(916,32039338435667140194697220),(917,3219805),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,1787978535861379090),(924,14610298737421724516418),(925,1801489334743490578),(926,1288065231247106062),(927,126035018231867610875183154),(930,130568490055422470280331314),(931,3285353),(932,3318105),(933,2810177),(934,1544804495337644054),(935,14020097521899533074524),(936,11437553318590417379350),(937,3318109),(938,314474553374993101359086895207),(939,262472305979671133941301526556),(941,1139547059596288120),(942,2515281262251981717995589676318748),(943,92368775725188),(945,1026900988382969956),(946,1589840491611349014),(949,3514721),(950,864771401797632064),(952,1134987379439861884),(953,1143994578694602878),(955,3416421),(956,3449189),(957,1715937986401435752),(959,38388006967746293205008422),(961,9003096603039176081613),(962,3481959),(967,1080944183911415920),(968,963850593599782998),(972,2393604140929220610521119093817382),(973,3481969),(974,314474553374993101358482817084),(976,1139547611097530583),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(983,1153060609606852813),(984,139654620700759),(987,5111783788013115531307940503388329),(988,299617157098853693286259228704),(990,4464580473187998277652),(991,314473344264642967556124311583),(996,14130714927699797540944),(997,1134992872366907445),(1003,702640711069343772),(1004,86871082803233),(1005,1441221704109490207),(1010,132506520920200),(1014,299617157098894247123717963793),(1019,1148557009308385505),(1020,513166913346809106055698241195081309110301),(1025,1117012568181407864),(1030,9482761497890326970464),(1031,140204713124072),(1036,623995533130310267332200022212),(1042,1139543212245655721),(1043,711649014467035166),(1048,2576175538828136249009048058765332),(1049,140752589152401),(1054,37783433390982034291671069),(1056,9408924972109419520162),(1058,4685968444011913281567),(1060,9482774999350541738150),(1062,8560329705973257527462),(1063,1000371008844342418963274612780),(1064,3210026235790281318431),(1065,299617156655956188533887336477),(1067,314473344264642967556929617951),(1069,299616552193046385068060434461),(1070,1116972980930379863),(1071,940942028867007175288410374204),(1073,114861087508177387602190381),(1074,8855419053362740609158),(1075,8560253110688288637014),(1076,136348636741648),(1078,1116972981131706488),(1080,4685981958111746310182),(1082,981897982156251301),(1088,38388007003766291043885087),(1094,114852565098911131977130029),(1102,140202833707143),(1108,1085494518890414276),(1114,1044962121035686024),(1115,140754603188397),(1121,8855450585157538005104),(1127,77380587633871627583520972),(1133,115460976102887664131235902),(1139,11806353092076257116189),(1141,2832521351001025697565294186248716243516326020),(1142,1085495068646211720),(1143,299617157098853693286393544736),(1145,11363649242107861958661),(1146,74357498236005667501957255),(1147,136902084042816),(1148,1085491218543353992),(1149,7932955736241568268438),(1150,77380661380311127124476073),(1152,1116972980930379896),(1153,108205022599511867673821254),(1154,1144014365272825887),(1155,2072772),(1156,1080987620258488526),(1161,1720444884563222559),(1169,1720444884227702831),(1175,9076838540038265708710),(1176,1720444884563238971),(1181,9408695262138332397718),(1186,314474553411877577905983103007),(1187,1148554810285105312),(1189,1157564208629153856),(1190,136905037242597),(1191,9003096605238333579460),(1193,623995533130310267332200071364),(1200,792358399016558371194557399072),(1201,11806208974138932191261),(1202,139105000063037),(1203,1720444885033467966),(1204,1720444885032951839),(1205,1148541613997826237),(1206,2353039321721917269672125079879748),(1207,3383607),(1208,3416445),(1209,11437535333329435811862),(1210,115463853326544814129733654),(1211,1013422078424416286),(1212,73753035317191154129739940),(1213,2072724),(1214,11437512784544503603222),(1215,139646433427508),(1216,140754603188460),(1217,3383679),(1218,3137917),(1219,314474553190408551085539557407),(1220,16375775365),(1221,1482885),(1222,2072645),(1223,38388006967746293205008432),(1224,2535603292889062664220725840937040),(1225,11363716799950764785693),(1226,1157562001754161216),(1227,140754468921580),(1228,108203214782563847118823494),(1229,1724945185656176744),(1230,1148557009576534204),(1231,9150310206077084893214),(1232,309521886338974364513270726688),(1233,1153060606586691772),(1234,140204712665269),(1235,314474552489432272435614580767),(1236,140754200477928),(1237,11437512786193771044895),(1238,3121461),(1239,139103321989303),(1240,7932847631706153353351),(1241,35062058781549237465686036),(1242,1049444274347475008),(1243,9003074083391570215081),(1244,140752589160593),(1245,9076843046387410722982),(1246,2629941),(1247,15503909014),(1248,1720444885033468014),(1249,1999053),(1250,9445881522748867313852),(1251,1720444884831707191),(1252,1998869),(1253,1130534363857469609),(1254,8486529217774857560160),(1255,1144046262788087982),(1256,2629943),(1257,1679508),(1258,140753663434912),(1259,127558718603428),(1260,1139548161054310509),(1261,38388006967746293205024816),(1262,136905640345652),(1263,262470492037476332793191841836),(1264,3121463),(1265,968383332164452484),(1266,257522057164172478927826354196),(1267,7261870196599025378302320429162534),(1268,1085494518889906311),(1269,127557107761288),(1270,3416373),(1271,135254359924871),(1272,13758603411),(1273,3137857),(1274,3449209),(1275,8855464075059792781364),(1276,140754468757692),(1277,810733703222796349),(1278,3383655),(1279,140204712927420),(1280,1144045712428294318),(1281,77380144857964063808397509),(1282,36572293687334791498874900),(1283,703187724824897537175839735820),(1284,26296534932603932728795168),(1285,2039956),(1286,4612235510911798231069),(1287,136354877857879),(1288,11400650854583918886972),(1289,309521886338902304169849552916),(1290,1144046262788169905),(1291,1351813),(1292,38385793119740276106379296),(1293,314474553190408538990710325280),(1294,16980254925),(1295,76775091562264502229016737),(1296,9076897086833690108082),(1297,9445818464106941358256),(1298,4686022467965317169190),(1299,138553766912117),(1300,633901471333153050184327495884),(1301,32705069016413482672216800813381981444654431510598),(1302,11363716799950899028004),(1303,15385147574505182167100),(1304,63145550647122476797166260155119534116),(1305,11437512784544503603238),(1306,11437553318590417379366),(1307,1026940575633997924),(1308,9335160520960953245874),(1309,14020097521899197399100),(1310,11363937507118831517716),(1311,136903560536150),(1312,1324087980348203017),(1313,1153045213625196701),(1314,287221736446443471758726266900),(1315,9408924972108614082722),(1316,37783433354935644281241632),(1317,132506252222621),(1318,38388006967726499579748405),(1320,114852565098911131373248581),(1321,1441249191900200992),(1322,981897982156111924),(1323,136902151143476),(1324,896315842521899142),(1325,109413554995334),(1326,1157562001888608368),(1327,11437553318590417354790),(1328,756683909819277361),(1329,9445881518350417797303),(1330,105563586043937),(1331,4685909879624235917343),(1332,9445881522749001547966),(1333,139103322169548),(1334,14093884496544566927422),(1335,9076653868810755031187),(1336,1720444884832100455),(1337,15790975927630359339028),(1338,50780640370982452858363954),(1339,15369142405),(1340,9224480056518695641235),(1341,1098967927665205309),(1342,37781330218939061262123040),(1343,14020088513050473963612),(1344,38388006967749042185756720),(1345,140754200363239),(1346,8043748802220791185540),(1347,306289856192794946694031883607273923600437),(1348,1212485),(1349,1044949475913932933),(1350,1441220604597764125),(1351,2150128559605231334346751075393563),(1352,136904231526496),(1353,38387564232378273640202288),(1354,3137895),(1355,1121523316177813670),(1356,13171538285660035973180),(1357,118210789040275),(1358,9150553435095270719608),(1359,314470321470415540720478142508),(1360,12618104419006816870422),(1361,287236245327382478658266857508),(1362,886403456061535570322036416582),(1363,140752589529248),(1364,9076843046387410083975),(1365,1144051205892194368),(1366,633901773896676373164203974816),(1367,1085495069048594558),(1368,14093884496542821785631),(1369,108203214782563847118823462),(1370,1044962121102721159),(1372,1139548161390158012),(1373,1085494518890414216),(1374,140754200363223),(1375,1720444884832165950),(1376,125356406153333),(1377,1153061709319897316),(1378,107601666485343975495213154),(1379,76473302878760408888803484),(1380,14020097521899197530172),(1381,968383331761438748),(1382,1396180759832092691),(1383,9408956488510785290360),(1384,65894058146376852752597022),(1385,1153058410315284721),(1386,136353804632183),(1387,229),(1388,1482909),(1389,16980025501),(1390,9408979024651467792504),(1391,1117010918779379832),(1392,67128407373934418065678652638176313366),(1393,981897982156210240),(1394,1144034165945630846),(1395,7674638256169058181253),(1396,1153060609606557853),(1397,123709689569415),(1398,1044949476048167047),(1399,11437512784544503578655),(1400,107599010140684363347304516),(1401,14020097521898996146236),(1402,9150553421901131186296),(1403,14093884496544902029359),(1404,1085495067438268552),(1405,1108003719122182303),(1406,1396146124343336982),(1407,37783101291044111051563044),(1408,3088741),(1409,77380661380308928101482672),(1410,107598678076773038438522948),(1411,210015244697707),(1412,1720444884764598331),(1413,130857387729111),(1414,106389051208795772927746063),(1415,11806488233050628382752),(1416,108312969494662),(1417,11806479192865621934111),(1418,38388007003775636892721183),(1419,14093884491596093415511),(1420,100067705274396),(1421,9076766447803705073727),(1422,14093884494345341984823),(1423,11437512780695877238815),(1424,3088743),(1425,810733704968315012),(1426,981902380337037398),(1427,14429905031),(1428,114362968227976),(1429,132504910086280),(1430,9408956502805039865976),(1431,9335065931073986347153),(1432,14905446628856175190060),(1433,1860056469454905366),(1434,1860056473280626750),(1435,15235317908),(1436,945862059296734858826667180129),(1437,1085494518219407496),(1438,1117025213370474616),(1439,1400689311489646623),(1440,421967749342159459622661963987299036446724),(1441,314474553190408538990576066592),(1442,2576128490155799620174094440783916),(1443,2941239),(1444,13245293703768039637030),(1445,9076883579334148350118),(1446,14093884496544365264951),(1447,1148554810352271575),(1448,981897982156128310),(1449,1860056473481953342),(1450,968386082956894272),(1451,1932061833804546056),(1452,99515802632220),(1453,1080983771162443888),(1454,20771581045703949374912865425217019933),(1455,9187446923243830829205),(1456,127556637491333),(1457,1108013067185733795),(1460,1044949476047986823),(1461,7261909810680282510471119617310798),(1462,609136625549358428175966994566),(1463,1085495066833854599),(1464,127557309087877),(1465,134153573408915),(1466,936857587298787463),(1467,9371914350785645805694),(1468,1153061709319905485),(1469,4685968426418586255391),(1470,1148554810553671912),(1471,314471831225602389870454898708),(1472,963857187447693335),(1473,1144046262788169902),(1474,11437512786193771020319),(1475,2535563673064669834444415701450756),(1476,136352327540800),(1477,2072805),(1478,93696104915636158038458375),(1479,16979918948),(1480,1135026966690889852),(1481,1108003719121903763),(1482,14020088513050138124341),(1483,38387674912839417496821815),(1484,16711712916),(1485,1144038015041675390),(1486,1153060609606951141),(1487,77380144830940816776732848),(1488,1080989266169765993),(1489,1035947774888738918),(1490,1720444884228038718),(1491,14093884491596093202463),(1492,1080990365681393769),(1493,1008926177124458592),(1494,1121513966301528118),(1495,1121526065091354820),(1496,1720444885033214014),(1497,14362673249),(1498,99517077823622),(1499,140204712665245),(1500,140204713017569),(1501,1044962121573073092),(1502,38387896287284599928447056),(1503,1999077),(1504,9445818463007429894320),(1505,14362673273),(1506,86441627476100410050322454),(1507,314473646274736963223181254703),(1508,107598678099293235598630948),(1509,9224480056519031562418),(1510,1998981),(1511,2039941),(1512,1040445876421034153),(1513,864791189852258327),(1514,136903559659574),(1515,1157565304919687264),(1516,38388006706498477456834582),(1517,11806208971389683367967),(1518,9187519004480523124904),(1519,1286277),(1520,7261830582517546880698291272990726),(1521,299617157098871729127997325380),(1522,1108018014988288207),(1523,1148545463832297679),(1524,1071984270166999255),(1525,127008023036054),(1526,38387748731322766442594336),(1527,9445872513900344778909),(1528,1876116),(1529,1044962121572974728),(1530,119860593524904),(1531,1000352269977598010409483690016),(1532,1148554809681043639),(1533,135254360318102),(1534,140204444647665),(1535,2474746160557239841457292339200020),(1536,16980582548),(1537,11437512784544503603231),(1538,1153058410180968679),(1539,140754200461543),(1540,8560050448707338248231),(1541,2040037),(1542,292173496603584993957834391574),(1543,1121523315238346888),(1544,1720444885033033783),(1545,1153058410181042407),(1546,140754200355045),(1547,1396180210076278806),(1548,1396185707164639263),(1549,99516138307731),(1550,140204444549345),(1551,2039829),(1552,1080994217999245484),(1553,7261830582517546880698291272990743),(1554,292172589650920817312087097366),(1555,14020088505352482988085),(1557,1859789),(1558,9187577559523157352663),(1559,132506654990502),(1560,9335137996365948010660),(1561,17181909223),(1562,74356870898063082087686276),(1563,11363757332347545362452),(1564,11363865449525263376434),(1565,93091568047714663261249556),(1566,2072781),(1567,1875989),(1568,1441187619047702557),(1569,11363739317949035880468),(1570,1724914395572043808),(1571,1441187618913443871),(1572,1616858794599284840),(1573,14905446628856040955950),(1574,15385107008019447037972),(1575,16376438989),(1576,1121522762394681398),(1577,314463066513410182708017225748),(1578,8892402627796626940069),(1579,2072597),(1580,32038674285319895036256262),(1581,2535600817613557656686692804059165),(1582,1148554810352263394),(1585,1008926177124515936),(1586,11474446838078146199614),(1587,4686022490505305563183),(1588,1720444884496162871),(1589,139653412757623),(1591,864795044384989340),(1592,8560329705974398263431),(1593,140204444549313),(1594,292173496529775496914805170198),(1595,1067480668794552456),(1597,114362498449541),(1598,131957302001805),(1599,565269),(1600,140752589545632),(1601,11806488200064943783967),(1602,13960265861),(1603,886400735609443500039659511887),(1604,756690507694350397),(1605,9445818463006959730857),(1606,1085469776657326242),(1607,115457101795695838296924199),(1608,72844643581776435227148424),(1609,7220825055145248243908484553678899),(1610,9445818464106471358633),(1611,4706083596713820645676997105918097),(1612,11806425149670295044143),(1613,5192893615155299808382027172421801),(1614,115457101795695841719599151),(1615,1139536611148849264),(1617,2292174748148151892795913272614918),(1618,125909249368228),(1619,1117016416337518712),(1620,33853833920188962826453008),(1621,139104932913377),(1622,9445872513900344778913),(1623,8855464081656862548032),(1624,15348222528170928521238),(1625,14093884494345342009395),(1626,93998336402091954316025894),(1627,1013402285940146206),(1628,1148554810553598177),(1629,132506520756388),(1630,1148554259522486392),(1631,8523220018653901873302),(1632,1153054010859167904),(1633,9445818463007429730480),(1634,126456051982423),(1635,1616862092798517310),(1636,11437553330685716389941),(1637,9445881522749001294014),(1638,8301962686854937698358),(1639,140754200477925),(1640,1139547611298930919),(1641,1153060609204117692),(1642,77078356138431724748464290),(1643,127557309071495),(1644,8855464099249048592480),(1645,4685765761687045324832),(1646,1008892084880941089),(1647,1139544861982810300),(1648,1860056473280192567),(1649,1860056472676524094),(1650,1400689310684733502),(1651,68009751991577410062631048),(1652,7084410015749225414812),(1653,132505782591621),(1655,1013422078559510582),(1656,5132053817007005693838160425140381),(1657,1144014372185055295),(1659,9371981942711529709673),(1660,8486529193585601749044),(1661,124809201172684),(1662,8855464061865653248028),(1664,1117018059967471669),(1665,51177428023221085793878941840464576518),(1666,67128589940392043390561083994692386836),(1667,2576165636215955190222519139557405),(1668,1139547611433074913),(1669,117660630065216),(1670,77380587606847829990662348),(1671,105563720646689),(1672,16979828883),(1673,127558718603397),(1674,9335169459981761642526),(1675,117660697682006),(1676,1067478468093321348),(1677,557138912068617926374031491174),(1678,1139548711078707320),(1679,136352395354232),(1680,8302003207154875646086),(1681,139100301787282),(1682,8523409190179686203526),(1683,1013429777355866247),(1684,138003139313814),(1685,819742003734659205),(1686,7932987261437885997188),(1687,314474552304843223513463783446),(1688,1121527164602982598),(1689,15369715918),(1690,1466516),(1692,4685909879623765975069),(1693,4686035998006323879967),(1694,500914421643819640010504582637496452988972),(1695,127558852304982),(1696,1148536116171145268),(1697,117659824758836),(1698,1121530463808970977),(1701,4686036011203483729982),(1702,1085495613099917444),(1704,16175112355),(1705,115457101809203891151495199),(1708,2040004),(1710,882785800307114081),(1713,633901772974177020648606638229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91424884d513c9 0xa3456b88cb1272 0x10741a78a0b015a 0x7342b047598ba6) (w 0x11f40c983e3149f 0x250c277837f152e 0x34443b9823f0eb2 0x7bc48d8269006e)) (q (w 0x96c0bd868314ba 0x70455e41ef8c6e 0x192c2da861a8eb3 0x241450482ab156f) (w 0x246c0e0828d1196 0x174c09f81ef0eb2 0x20ec44a895d1556 0x24141228a7c8383))) (q (q (w 0x238c09f828d1196 0x5ec0e0895f052a 0x70641d889512ba 0x27b438d828d12c1) (w 0xa5447182b904be 0x20ec09b80b102f6 0x225404d81c1102e 0x24aa04dc95d12fe)) (q (w 0xf8c26341c18866 0x117c0e041ef8c0e 0x11640e0475990ea 0x1d6604d83530eb2) (w 0x1dcc49780a5166d 0xe440168047036a 0x33dc30389bf06ee 0x102c0e041b589a6)))) (q (q (q (w 0x280462a4875871a 0x17845b9492f839a 0xe1c497819312c3 0x18c3b9887506ee) (w 0x702016c503005a 0x1d64281802d11da 0xb604d8ad7112a 0x1dcc2d88b930845)) (q (w 0xe441ec806305be 0x181c1bb84f117a2 0x183c5808bc88383 0x25642e2895f0a32) (w 0x7044a18c6b120e 0x24e40bd802d142e 0x2b5c44a8759036a 0xb1412f402d8136))) (q (q (w 0x10c448d41b58162 0xcb2016c09b005a 0x12ba04dc2bf029a 0xd8a0a6c5d1092a) (w 0x6f413341c188da 0x1df409c87050f86 0x6f628c85cb1792 0xe52133c3771151)) (q (w 0x33ac5b844af8b02 0x1d662168b7708da 0x205c2df861d1419 0x1dcc50580b70152) (w 0x1d641bb8497179e 0x2914175883b13de 0xaec1228155183e 0xa544af88cb11c6))))) (q (q (q (q (w 0x174c3d08269051a 0x2254281843312ba 0x246c56b89390b9a 0x10cc4ae4759885e) (w 0x1d6445888950526 0x21d627f87a08eb3 0x7960f281e304bd 0xce01980a90695)) (q (w 0x9140a480b11489 0xafc2e582ed125f 0x285e33e8b0292ff 0x330a53ec28d10f1) (w 0x16b461a4aab8a62 0xd4c4e18c85083e 0x2cde21988ac9603 0x227a1a1c4f90685))) (q (q (w 0x1cc44f4b65885e 0xdc40074b6786ee 0xbb432e4371950a 0x88c0a988b10a7a) (w 0x6e43ef884908fa 0xa5444c8abd00d2 0x2a161bb828d112e 0x2dce63a85a51341)) (q (w 0x286a044c2150111 0x141443c4bd185e6 0x30d630884ca9853 0x186a62ac7650909) (w 0x75414b4c5f8a0a 0x21e41468295115e 0x2ccc13f889698c3 0xcac29e871908fa)))) (q (q (q (w 0x31b606182f3108a 0x1cb4376862514e1 0xf461e886ee8e5b 0x10b2614cc290c35) (w 0x31e661e846d06e2 0x31e2650c68315a5 0x31b44df4cc381d2 0x13b45b3889f1142)) (q (w 0x22c445780731956 0xb2a636c13f18c2 0x132c12583d3151e 0xfbc577873d025a) (w 0x1c4437080f3064e 0x88410e87190f2a 0x211459987d50f9e 0x229c44d80cd094a))) (q (q (w 0x14fc0aa82ed0be2 0x2f3c3d4479589aa 0x210c63c89ef01c2 0x7dc0e348458bfa) (w 0xeb466f81a70a6e 0xd6c505847b014a 0xe4c10c839107b2 0x2d9c4df8c6d150a)) (q (w 0x210c24c8795114a 0xaac43a88ab187a 0x3345998719064e 0x225c1768845103e) (w 0x55463088b1051a 0x17f468488a113ba 0x226443c8505115e 0x2e2c45143ad94ae)))))) (q (q (q (q (q (w 0x2ada1d6c8af075a 0x1f6c45082ab0d0a 0x277414a8899085e 0x227c45788790a0a) (w 0x1e5663088b1075a 0x2264422cb330e31 0x207c06d82950f2a 0xa3444b8c611162)) (q (w 0x1e561d6889f10f2 0x4ac4578c3d12ed 0xeb45b247958f2a 0x3021d6c7951142) (w 0xbb444b47958012 0x1c4407989e693bb 0x2a16074829693cf 0x2ade60985b118b9))) (q (q (w 0x270c5b2c45f14a9 0x158a5b3c4590ba6 0x124a117c585045e 0x1354582449386fe) (w 0x295e52b88ac8b0b 0x163a569c5d315a5 0x279c3e7422f845e 0x279e2f886570faa)) (q (w 0x2e7a396c72d16d5 0xd4c52a4b9f8806 0x117c133845918bb 0x318456b8cf898c3) (w 0x2a421f85be98c3 0x181c2ee842118db 0x14a44a74c79892a 0x117c22c8d328a53)))) (q (q (q (w 0x10cc4508c6113ee 0x2261f38088929f 0x22821c4c389083d 0x12544a943e78866) (w 0x216a4a9c3590bba 0x2d3242dc5c313f6 0x17943ce49f785da 0xfcc0a7479d8b86)) (q (w 0xfce2c0864e829f 0x2e32327c99b1749 0xbcc32d499b8086 0x11b42398a54969b) (w 0x2e3624a88a494ab 0x19d4301816d1995 0x138c10884cc82db 0x15843038377092a))) (q (q (w 0x25cc4fb455d8aba 0x31860228c5892e7 0x22b46a18c3d14d5 0x22b41f38637075a) (w 0x2a7a535c637075a 0x139463849139226 0xdfc5f54ccb892a 0xd6405b842497d7)) (q (w 0x270c52a4ced8bba 0x253c2d582fd103e 0x180c2fe88b1115a 0x29ac457842d0b5a) (w 0x33d6593889706f2 0x1fa67cc94f0b55 0xe6c21d8435161a 0x1b0436b87490216))))) (q (q (q (q (w 0xafc15e82030de6 0x2c3c566812f025a 0x1c4437083270656 0x2ccc3b287d50e32) (w 0x295c44c813f1822 0x229c2f882fd19f2 0xe453588af084e 0x207c0618b27112e)) (q (w 0x2cda03fccf501ce 0xd4c450841d0ba6 0x1fc4588d4108c2 0x4b617e85aa80ff) (w 0x80e2fe85d31851 0x17b430884d51331 0x194c5b3869a8877 0xeb431b860d14ae))) (q (q (w 0x174c4e146c18406 0x1b3605d86cc961b 0xbcc41e87fd0842 0x1fc5868a55103e) (w 0x295c44c861f0ba6 0x1b0434788a10c1a 0xeb445185c90406 0x1b0659b820395ae)) (q (w 0x107c22c845f18b9 0x295610188ad07ce 0x80c59bc3e71159 0x277c15e83009853) (w 0x19644e0820b1262 0xc0639a87170c3e 0x5c238bc19502e1 0x225c47d81951892)))) (q (q (q (w 0x207c67c82e105fa 0x16cc452836508c6 0x26fc2008b01115e 0x17944a78a6b1386) (w 0x30a46998ac11146 0x80c45683a3073e 0x1fc3664171822e 0x29540b887fd00ff)) (q (w 0x1b3654f899882e3 0xad41638365114a 0x18ec5808b3b088e 0x25c44fe88ab0e9e) (w 0x183c3d687ab0ff2 0x187c20083c90a2e 0xd4018802b115e 0x1fc3fe8b231a46))) (q (q (w 0x226c69988a31582 0x22b42f2894f114e 0xe8c1d9839f0406 0xf9c52a8171014a) (w 0x1e5201ac203115a 0x11645b2407f8022 0xd636088a1006a 0x2de20b8c5c31591)) (q (w 0x25c442f42038ce2 0x84c2b042b58eee 0xb1e176832a8427 0xf9e1ad8d2d137d) (w 0x1b065d38a950995 0xfd41b687230e81 0x2a0402283cd0446 0x184425c843b177a))))))) (q (q (q (q (q (q (w 0x12442f6853f09aa 0x532022c5190c3e 0x6e40df84cd070a 0x10ee2fd849509f2) (w 0x1bec391c9831381 0x7c410647418bde 0x101403041f18546 0x836058880480c3)) (q (w 0xd42151c5c90c71 0x32c35140238046 0x57c4dc40c5818a 0x238414a88928197) (w 0x115c1cc84528c73 0x18241bd88f48733 0x94613f825088a7 0xf844e787830031))) (q (q (w 0x18c4319884d0992 0x182424a824f0b7e 0x7440eb80170bbe 0x9fc05c825084ff) (w 0x177c24a8609054a 0x7e405c827084a3 0x6a40ef818d0956 0x5c2ef824f092a)) (q (w 0x296c426418d84a2 0x12540088017031a 0x636186875e8023 0x6a600d8d5110d5) (w 0x6320efc3a70f1d 0x12540d48453031e 0x6c43540118022 0x13942708110831b)))) (q (q (q (w 0x4427288830022 0x110c1af8424831f 0x29dc1a580e31836 0x18240c7837f14b2) (w 0x137c0c685df049e 0x7e654d81a98022 0x84a0bbc1770f1d 0x134447d83e30cd6)) (q (w 0x6ae30480eb0356 0x5da109c0bf14ed 0x16fc0d5821303f2 0x177c12784950c12) (w 0x63c0d4801109be 0x17741b184a88023 0x1ac0158b9882ef 0x13a41c68391081e))) (q (q (w 0x77c274839080d7 0xe520c7c34b0692 0x2e320d4c3530806 0xd6427e89b70312) (w 0x178442141898bba 0x2f2a0d5ca7b0576 0x67413d41f98bba 0x82c4e0419d84f2)) (q (w 0x6c64f420b9762 0x84e557818c8037 0x62a127c5cf19a1 0x19dc55b418b89ca) (w 0xce0b9803284a3 0x141a0b9c5cb0661 0x13d45cf42718bf6 0xa962e98c5e84ff))))) (q (q (q (q (w 0x2c72186c5cf1941 0x293404f43318be2 0x6e00d84f6813f 0x2cba212c5f3190d) (w 0xdf40f743ff87fe 0xc462ec831083df 0xf021bec3b11a35 0xedc3ae43c1878a)) (q (w 0x110e2ce854c878b 0x251222bc5f51335 0x136c3fc44a98b96 0xc06583830089a3) (w 0xe5226fc5031455 0x135c41644f586aa 0x135c49b44f7905e 0x102c50b44fd9282))) (q (q (w 0x15362a289c08a0f 0x44a294c3550a51 0x280c514411384aa 0x177e5238a168b3b) (w 0xb0c0b881eb1459 0x25c43da87050b86 0x211464146318f5a 0x1d3e4f987da8cd7)) (q (w 0x187c53f46fd8dfa 0x172c16289928ebb 0xa7414d82788f07 0x125427189ba8537) (w 0x1d4030429d8c0e 0x1d6344864c80c3 0x5241768c4513ed 0x1e5605b84208f1f)))) (q (q (q (w 0x232c4598c351179 0x11641ff47f99192 0x2e8a1ffc15f091a 0x243c22c890706a6) (w 0x1a1449f845f0862 0x1a1406543ff87fe 0xffc4878431127e 0x50c0568c5287ff)) (q (w 0x20bc60088d70556 0x1174574864b1286 0x32045d1862b08b6 0x22942ec83ff0fd6) (w 0x10c449f868515b6 0x122650e8489121e 0x2ae42da82a51111 0x1a14244848d0246))) (q (q (w 0x10844878431127e 0x28746b144898bb2 0x241c505845f1746 0x210e244868508b2) (w 0x2afa426c9a3120d 0x50c1798c8313e6 0x213415582d711ae 0x18a44a18463105e)) (q (w 0x12241ff87eb0c3a 0xc1242fc843127e 0x23bc26983af0532 0xb4446b814305e6) (w 0x31ac42682ab05ae 0x118c230882f1286 0x12241ff87eb10c2 0x210c49f87af1582)))))) (q (q (q (q (q (w 0x2e8a0a1c85f05b6 0x122422c814308be 0x171c56c88a48287 0xeba14cc843127e) (w 0x20bc0e982d195ae 0x210c49f848908c6 0x88c33989430532 0x1a3446b8689127a)) (q (w 0x50e1ff87eb0286 0xa6648c84631071 0xe4a16dccc91832 0x11f424383ff8372) (w 0x17ec2778365054a 0xc2c4a0853d0856 0x1c443ea8ba50cb6 0x158a185c70f0d5a))) (q (q (w 0x322c1f1853b039a 0x23e41a181c31452 0x174c4e1840b1826 0x197c2ce43438a02) (w 0x10ac47687e50b46 0xd0c1b2831d0096 0x1c3c35686530816 0x304c21387110faa)) (q (w 0x2034244c5010ba6 0x1204176830b12ae 0x256c44985f101aa 0xb6e45782db0862) (w 0x116422f8b0d1721 0x197e27f8c2c8617 0x25ca3f5cb570e05 0x1e243c287110fa2)))) (q (q (q (w 0x914522480d85da 0x54c11182c69087 0x246414982da909b 0x238414688c90616) (w 0xa9216dc893052a 0x257c152c5f90cf2 0x1cfa16dc89305b6 0x92c0508acd0542)) (q (w 0x77437186a70d3e 0x128c582802503d6 0x25a050c7770922 0x19fc58141dd842a) (w 0x1a7e17e89748617 0x2f8a42fc3750725 0x21862e284d70922 0x21ae45685d317f9))) (q (q (w 0xf1e0fd83c70a75 0x1ddc29281ed02e1 0x88c04d41ed92e2 0x92c28f89a08137) (w 0x151c2a284470b2e 0x3543c78d2f181a 0xafc2f7861f05da 0xdec5b4451f8292)) (q (w 0x22be2768bba914b 0xed637987270769 0x92e157824b1819 0x146425881891145) (w 0x1c644d089830a2e 0x226460683270b2e 0xeb430f860d14ae 0x327425885128313))))) (q (q (q (q (w 0x187c4b7898304ea 0xe4c02a8c968e4f 0x8643ef840d0ab6 0x1c9c38c832b109a) (w 0xe40318189057a 0x1ff43ca8bdf03be 0x141465c88b10a3e 0x226c453824b0ba6)) (q (w 0x183452b88990aca 0x21e444b85f701aa 0x62621788a1075a 0xcae40f806112ed) (w 0x25dc19580950f51 0x1f7c3fe85d30f2a 0x4d40a9813f0292 0x226421788a10312))) (q (q (w 0x256213860d14ae 0x2520c4c361083d 0x2774458409594fa 0x174c2828cb9051a) (w 0x2543068a571132 0x2a8413c409590f2 0xd0c244874d06ca 0xa5c06a82ed0d1e)) (q (w 0x178c2ff88b1112e 0xeb431b8ad310d6 0x1a3c3068a571132 0x227a04ac0951156) (w 0x22c204ac09516ce 0xf0c256432b806a 0xd544f5838d037e 0x2c346a0832a86c3)))) (q (q (q (w 0x227c04a808a8657 0x5744ea408b8656 0x56c04c40958d2a 0xeb60458b368657) (w 0x22c45680351a85 0x10c4230889e806b 0xd4458808b115a 0x7ec03b4035875a)) (q (w 0x8e4275830a80ef 0x18cc29580648117 0xdc20fdc4950b5e 0xb14621430b8762) (w 0x1c144e48c42875b 0x136c48644898efa 0x102c27485de8a3f 0x16be2058c9a8ab7))) (q (q (w 0x2c922efc3b914a1 0x349a2f1c45b08ca 0x3ec61b463388b2 0x1d44606870913da) (w 0xaec12285eb05da 0x11742338a368e4f 0x11cc2368a368f53 0x1ea4217891c8fbf)) (q (w 0x2b3a3d4c7df121a 0xf9c1c847fd88e2 0x21ae5f581de903f 0x223a43ccaa514e1) (w 0x10bc48a4897852a 0x226e14880349133 0x230a44fc6931865 0x228622f848d08b2)))))))) (q (q (q (q (q (q (q (w 0x228e05d80b703bd 0x220a453c0bb1311 0x1a4421784ff157a 0x2752455c897052a) (w 0x22ac14a88850d22 0x2cfc60c48ab912e 0x22c62da864a915b 0x173c3488ad3066e)) (q (w 0x230e17e89b2866f 0x1fec0b08bb31109 0x1a4455e82c511eb 0x2af447a493189fe) (w 0x221247ac69109fe 0xbf465b8945885e 0x220c47a80b11366 0x224c2e5893110f6))) (q (q (w 0x31cc55e828b112a 0x1a44455831f066e 0xcde44d829509fe 0xb143de4897912e) (w 0x306423188349137 0x17ac30787b50e22 0x249421889150b8e 0x117c5ad48ab8866)) (q (w 0x22aa47ac459187a 0x225c4aa895905a2 0x2454230892485a3 0x255416884310866) (w 0x10cc4aa42d1912e 0x10c448a48ab912e 0x22ac49284611263 0x2452455c89712aa)))) (q (q (q (w 0x23d612d807311ea 0x24c641a84631261 0x253e37d896f1832 0x245422e88811069) (w 0x3204450840116b6 0x1e0c4088161091a 0x91447a8957129e 0x22b4498488192b2)) (q (w 0x2564440868d12ae 0x220421989249103 0x225c4aa82d11156 0xd4147888e85a3) (w 0xdd41c642d185a2 0x206624a88189103 0xb444628289111d 0x22861f2813285a3))) (q (q (w 0x77a1d5c2490755 0x5c2455c0eb01c6 0xddc5b841718ef6 0xb140b8477b89d2) (w 0x1a5452148f58b8e 0x253e47a87fa9263 0xc146358973912a 0xf24018818892eb)) (q (w 0xd5c44989750a2e 0x626205877b04fe 0x3a13fc51712e5 0xd414484590312) (w 0xa0c4d7840b1262 0xce424641898d2a 0x1a54205845f0312 0x179c487418988c2))))) (q (q (q (q (w 0x8dc55543578bd2 0xac27488ec846f 0x102c642841f0702 0x22a22f4c35b0012) (w 0x2418e477b86e6 0x32141ad85e90ef6 0x17a616881890816 0xe323bdc4311a2d)) (q (w 0xdc400a80190692 0x20fc498c45f08b2 0xdc24b9c40b0512 0x35344baca9b08b2) (w 0x24c6319840b1262 0xec622f84590761 0x24c44b98503107d 0x1dee2f482d10ef6))) (q (q (w 0x20fa498c4e91a7d 0x9fc2c549738512 0xce419988fb098a 0x29401a83051536) (w 0x81c56b83a10b66 0x2c9c4e18461083e 0x1a545258aa706a6 0x179c25989730816)) (q (w 0x9fe14489af1126 0xcce14484e91111 0x23d424681611595 0xc141d085171536) (w 0x25046358943045e 0xe7c20589af164e 0x64465d8461006a 0xa0c34a8333046e)))) (q (q (q (w 0x8de4df89730512 0x8dc07580e30741 0x2c8a11bc97304fe 0x9fe52589d30506) (w 0x270c0d7821114c5 0x95414488411276 0xa0c060807f002e 0x274c04a847f0612)) (q (w 0xe8c11b827f1496 0x1a542f4877b073e 0x5cc4ef41af85a2 0x7ae0f5825e84ff) (w 0x17845938b590841 0xc26218890a8507 0xa24199c4331109 0x10c44874339835e))) (q (q (w 0x17a63058cc2898b 0x9a3bdc4311219 0x19ec2b040278776 0x61c65243bb8d22) (w 0xd7c29c4187892a 0x12542e8814d0956 0x31dc29c435f89c2 0xd6435244a7894e)) (q (w 0x203c1af81bf094e 0x129e0c384e1092a 0x1084135866303f1 0x13244e781d70ba2) (w 0x2a5c24a85fb09c2 0x7e62538c150366 0x31e46888ac702ed 0x1cc45c8c71074e)))))) (q (q (q (q (q (w 0x2a5c26483e103f2 0x138424a85fb0366 0x7e60c588c50526 0x282c1d380a90b7d) (w 0x191403988b918e2 0x62c0fc84ab06be 0x138424a85d10bf6 0x23140c38293182a)) (q (w 0x260c32488b883f3 0x9843d186fb06fe 0x2a5c2df824304ae 0x62c0bd81b303f6) (w 0x15ec2a884ab02ee 0x172c15d83470a7a 0x19446588c91176 0x7e433b86830d1e))) (q (q (w 0xa5401a88b3030e 0x12542e885fb0526 0x21ec60a884709c2 0x61e2ba832c82ef) (w 0x344a0d9ca210031 0x14e41d241f9892a 0x7dc01b819083f7 0x460a68011175e)) (q (w 0x292438d85a51899 0x9862d28b94806f 0xd7e03986851215 0x24a2008c3590021) (w 0x440bb43e185b6 0x2d32008c177051a 0x27bc23e88210a7a 0x2f345c98175034e)))) (q (q (q (w 0xddc364898312f6 0x11f45278c2082ef 0x5d415581a719be 0x25ec4108b9314ce) (w 0xd6c1ec8b5108da 0x3f402c8bf30726 0x30f40618c5702ee 0x232c45c89bf06ee)) (q (w 0x2314008880f00e6 0x22ec2fd84ef02aa 0xa4c01a82951166 0x2d420bac28d0ba6) (w 0x11c40dc846b181e 0x13bc2e98c051092 0x5dc21788b882ef 0x174c60281750d36))) (q (q (w 0xa3414a84ef1176 0x18544e18ccc82eb 0x10341c98373091a 0x73c3f0815b00d2) (w 0x12a43e388210e42 0x1464277861f15e6 0xaec4628011117a 0xa544598293006a)) (q (w 0xa340ba8cab1192 0x5dc60e88ca82ef 0x5d6146817509de 0x5de5ef8795074d) (w 0x2faa204c4090919 0x5d443d44a781ce 0x98a2a8c2870a73 0xe40bb426184c2))))) (q (q (q (q (w 0x21fc445884f000e 0x92412f817f0e26 0x172c15d8263048e 0x15d44a388948aeb) (w 0x260c0e787dd02be 0x1f1c3dd87210e0a 0x301a2bac5d30576 0x15d457988950cf2)) (q (w 0x22922bac5d30576 0x15d22bdc177081a 0x21f22bac887183e 0x5d429c85750516) (w 0xa1c01a45758022 0x15d629c85750c2b 0xdcc322c35317e9 0x3f402c8393072a))) (q (q (w 0x340c441845d01a6 0x118c3688705081a 0x20743e38a61043a 0x187c2548af31492) (w 0x5242768cb9112a 0x2c4162828b10fa 0x21fc44387fb0a32 0x14e400885d31116)) (q (w 0x154401a857502ea 0x154465582da8aa3 0x21aa2a8c175111e 0x34445e785759156) (w 0x19de0ba8bb28c93 0x2f3c1708a6f0ebd 0x10b45f584c307ba 0x2c469c881d150a)))) (q (q (q (w 0x1fec44a85cd0572 0x5d400885fb110e 0x19245328287006a 0x21f429c828b0cee) (w 0x130e29c828b02ea 0x130e261866f1865 0x192629c8bf90ced 0x130c324869b1865)) (q (w 0x130e2a885390516 0x17243bb89711461 0x130c44245398a32 0x22ea0bac1750aa2) (w 0x1bf2261c885051a 0x4fc16e45518576 0x130c3478a8285bb 0x2d42273c17509ce))) (q (q (w 0x21ea324c3f90806 0xd4c5a88c2f0372 0x5d432488af1676 0x2c6401a46499172) (w 0x20844828d3b107a 0x1724273864908da 0x225c4598011117a 0x944465861f0aca)) (q (w 0x139a008c1751172 0x4600884e7885e 0x5d4008824f1191 0x1926441828d0023) (w 0x124c49883e700d5 0x5d4146842706ee 0x4627386490022 0x1241c9857d1705))))))) (q (q (q (q (q (q (w 0x9cc54b83070422 0x1552035c4950022 0xaa40e3847d1922 0x63c15581a718e2) (w 0x282c0568b93148a 0x20ec0aa844105d6 0x2ddc572892b0632 0xe4c1ad83d9090e)) (q (w 0x21dc1398bf3181e 0x13b414a88e31866 0x173400882450bf6 0x4a449c8293006a) (w 0x4a61bb89bf005a 0x1dcc0bacb930841 0xddc094806300ce 0x4ca094c5fb0ba6))) (q (q (w 0x1e54591845d02ce 0x4562e981151416 0x10741a983e315c9 0x174c23e8087022a) (w 0x19c03187730372 0x2824175883b05c2 0xaec03487f302a6 0x4a448d807312be)) (q (w 0xa544718293006a 0x3562043c01109da 0x63a043c087070a 0x21c43b837b179e) (w 0x11f42c18a14822b 0xd6c0c781a7038e 0x21dc08a83930722 0x21c61984ed005a)))) (q (q (q (w 0x9ec604832c822b 0x1bec4f6896f0e36 0x1e5440b81490f06 0x257c15d8087022a) (w 0x246c2fb807301aa 0xd447182450252 0xb40088293052a 0xa5a043c4ed0ba6)) (q (w 0x225208ac41f017e 0x1a446094087810e 0x59e171824a8253 0xe4423e85bb0725) (w 0xdec03181a70423 0xa5434d424b82ee 0x2ec1d342a99866 0xd218ccc011a22))) (q (q (w 0xa9c13f44938526 0x139e4d68c2684ff 0x20c22ddc2eb1819 0x1c2c3a8464985da) (w 0xbb421680c30cb6 0xddc23e853d0cef 0x221a352c0110bf6 0x273c035470b982a)) (q (w 0x4413985fb035a 0x1ae60a84e1092a 0x6b628c8a890569 0x2ad20a6c9790299) (w 0x129c18c47dd9552 0x21ae14888f69083 0x2b8a457c2931765 0x3b247bc40107ee))))) (q (q (q (q (w 0x30ac23186330032 0x2f744df845908be 0x2e02482c01104e6 0x1b4407e893181aa) (w 0x11f429e89c10faa 0x117402c80491a1e 0xdec45280150726 0x1c5421081df015a)) (q (w 0x262c4e185f1090e 0x32e40438293120a 0xa446a28cab05b6 0xd42ea84ed180e) (w 0x1c540ef49058022 0x11f24a3c5d51a8a 0xe4c4a3804907c6 0x262c48283f706e6))) (q (q (w 0x2462024c03509da 0x2492482c3e1085e 0x10bc3c848999132 0x322444949478f4e) (w 0x220c11f884892e7 0x301c149825103be 0x262c2fd85d509da 0x11c02882109093)) (q (w 0x4561ad81148423 0x25de1488ad914c9 0x258c3ea86e11789 0x1d9438c865b090a) (w 0x21c6798b330a7a 0x2124061881d08fa 0x220c4df89ef047e 0x108405e87fb085e)))) (q (q (q (w 0x4413983e910d6 0x25dc38a85d50526 0x22ba2eac4ed0bf6 0x17541c98047137e) (w 0xc1a2eaca9109da 0x45438a85d5069a 0x4413982930522 0xddc1bd8946860f)) (q (w 0x12438a8115060e 0xa4c00882730522 0x5244d04049806a 0x223c3fd85c90a32) (w 0x45643e888719e6 0x2012183c97310f9 0x4522eac8d1057e 0x544324115860e))) (q (q (w 0x57c20448498032 0x138424a814c8813 0x1724176883c829b 0x246440288d10c3e) (w 0xae44974865921a 0x14f4276847c90d7 0xd2432d823f06fe 0x173c2fd8d59179a)) (q (w 0xdfe043824f031a 0x69c0e38d1919bd 0x2f7c0bb80690496 0x88c44187e709de) (w 0x8643ea837f122a 0x297c36382ab0e22 0x19bc0438a1905da 0x1cc2e78011048a)))))) (q (q (q (q (q (w 0x1264127804904b6 0x13bc14b48af9a22 0x96c0088273180a 0xdfa277c5cf0092) (w 0x306417e87110faa 0x237418c84a71046 0x19bc457808711a2 0x96c039801109de)) (q (w 0x22be688824f0092 0x18624b9c687180d 0xe4c23e8b83041e 0xa5c0ef806306f6) (w 0x22bc0ca84ed17be 0x12412d801104e6 0x13bc3378d11049e 0x208a24cc4990392))) (q (q (w 0x50446888dd1082 0x1cc0e4849902aa 0x1266127804904b6 0x52c53282950ff5) (w 0x2014176886a8c33 0x15ac562484191a2 0x1b1c1c8848f0ad2 0x6540dc8be90eea)) (q (w 0x1a9414b853d1666 0x26fc27686770186 0xbb443588111596 0x91413985fb0966) (w 0x19bc04388410c32 0x173424c81c909de 0x12412d8073049e 0x53c35c448f8022)))) (q (q (q (w 0x3f40978bc50076 0x1b7c0808263016a 0x1c3c61289ed0d9e 0x25f43b288230e12) (w 0x30f44df80c316aa 0x17341228273067e 0x13bc33780870be2 0x2c412788dd0022)) (q (w 0x30f45aa414f8092 0x53c17e856b9046 0x21c420848f1002 0x18640e484ef0cde) (w 0x173412d80730022 0x30620a7c4990092 0x20ac247c7d50e22 0xc6468884a706fe))) (q (q (w 0x21c176886b100e 0x2654337835f124a 0x53c0e484ef0d0a 0x12412d80110b9a) (w 0xd8a0a7c24f0c6e 0x62c6ac87a718f2 0x13840f782971996 0x1a141af891d092a)) (q (w 0x96c008827309de 0x62e2e789730092 0x72614a86870e15 0x303418c82b91011) (w 0x1a9414b80c3034e 0x55417684ed137e 0x9cc486893311aa 0x12412d8073048a))))) (q (q (q (q (w 0x21c2f8818b049e 0x440e484ef0cde 0x21220a7c14f1716 0x15f41ed8b8308d6) (w 0xd8421d81a30726 0xddc1a08b0b053a 0x3054276801104e6 0x53c1ac87b68317)) (q (w 0x19ec14b85d1092a 0x96c0088273182a 0x31dc5d741a38092 0xa5c21d81a306aa) (w 0x96c00882730cf6 0x68e60a84ed0092 0x5341e18a8b0321 0x7340fd83a506aa))) (q (q (w 0x68c34d829500d6 0x13b40a7804904b6 0x1ae60a84950ba2 0x305427684af175d) (w 0x174409482970876 0x12412d801104e6 0xe0c2be8d30829b 0x68e12b81b28323)) (q (w 0x1f744a3801700ca 0xd74295814d0322 0x4a42948be5052e 0x125460a818b00d6) (w 0x96c13985fb0ba2 0x19627680110092 0x201a035c42f10c9 0xf840a6c8d312fe)))) (q (q (q (w 0xddc21080b700d6 0x1940a780110092 0x62e12880870252 0x13340dc857d0725) (w 0x4a414b818b04e2 0x12412d801104e6 0x62e27685fb180e 0x234c41589fb10a1)) (q (w 0x96c00883e11216 0x10820c8c14f0092 0x9c416f86610152 0x62c60384ed0bf6) (w 0x1e0c4d6863e8153 0x243440289fb0a32 0x96c48c891511a2 0x1a6c33384c08367))) (q (q (w 0x10bc41441c9829e 0x2ce43ea87111832 0x9ac05381330b7e 0x12413985fb014a) (w 0x108400880870be2 0x22141a389cf042a 0xa5433d8335067a 0x62c05483770392)) (q (w 0x17ec0d18c0709da 0x62e456881c8153 0xb7c1bd8bcf0695 0x17ec094867b031a) (w 0x4a60548c0709da 0xddc1bd8bcf128d 0x2d840c741a38152 0x2d8c26681a70372))))))))) (q (q (q (q (q (q (q (q (w 0x2a409482970346 0x12412d801104e6 0x2db2054c4ed0bf6 0x9c414a83db0fba) (w 0x2f945f383730d36 0x9cc2fd8c070152 0x174c276814f0022 0x4a6456882a8153)) (q (w 0x1c4411f87d511b5 0x306417e80a50692 0x20e45058d59179a 0x44235846d010e) (w 0x63e2fd814f0092 0x11f41c981b91125 0x63c5c883e307b2 0xddc4df84ed029e))) (q (q (w 0x8440ba80ec831f 0x4413983a908e6 0x17ec1bb89bf09da 0x208c14a881c82eb) (w 0x2941a4823f0d4a 0x282c6ac8bcd115a 0x33ec235846d010e 0x17ec4df818f02ea)) (q (w 0x5e427680110092 0x222c289418f8b62 0x146413d862f02e6 0x1ea4388870512e2) (w 0x7f444b87d50f9a 0x17c434d82a91382 0x21c2be853d1706 0x144237839308fa)))) (q (q (q (w 0x12cc06180f1008e 0x53c008824504e6 0x1940c78c0709da 0x16c467d837b0072) (w 0x4ca0d1c0490152 0xcd419e83bb042a 0x1a6c031857e8393 0x9940bd81c9052e)) (q (w 0x14f44e087d50e0a 0x91412d827308fa 0x1242e584ed029e 0x442f8865306f6) (w 0xb8419e81328393 0x69c0268a25052e 0x187c23c81c9032a 0x91412d82730ca6))) (q (q (w 0x11f2099c0110092 0x19ec3338297034e 0x2b40d18133010e 0x4413984410842) (w 0x16c4603804904b6 0x2a467d818f09da 0x139c3c1413386f6 0x249446988070a32)) (q (w 0x9140d9842f123a 0x68e0a780110092 0x20120d9c46f010d 0x6440d1842f0896) (w 0x10745e683490f2a 0x21c128867b0366 0x1e54035814c8323 0x12420e8bcd0692))))) (q (q (q (q (w 0x1ae0c8814f0022 0x44024824514e9 0xa540c888850c3e 0x63c67d813300d6) (w 0x2a42d88179180e 0x1ac44b817700ca 0x301c0bc8cfb0266 0x194054818f0b62)) (q (w 0x2a42d8817680cb 0x1240c5801080d7 0x2bb423e4133810e 0x13b403583e307b2) (w 0xffa035c06506e6 0x22641b98c2f07f2 0x441398897052e 0x63c276804904b6))) (q (q (w 0xe4a0a6c0650152 0x156423e81b907b2 0x4413982970d36 0x15941b98c0709da) (w 0x16c4032814f029a 0x5e6024825b0152 0xcd419e88a10265 0x29c0bc829518e6)) (q (w 0x10845e680c1014a 0x96c032814d00d6 0x2a42d88c070092 0x2a40c7890509da) (w 0x1582032cb0d029e 0xea456b847d11d6 0x92c1bd81a700c6 0x2532035cbdf02ee)))) (q (q (q (w 0x1f431d88d50a2e 0x1e0c16287050f8e 0x91446e806b1002 0x9cc14b8d450b96) (w 0x187c024825b0022 0x13b42e98cb9010e 0x1f60a7806505b6 0x1c24404897115e5)) (q (w 0x20140568cc917e2 0x351412d806b1062 0x21c176886b0576 0x172c27685d31972) (w 0x1240a7806505b6 0x27244d9406b8022 0xaec176806b122a 0x32e414b808700fa))) (q (q (w 0x4413985d31a8a 0xb6c2e584ed04b6 0x46024814f00ca 0x2c340ba8d451091) (w 0x4403284590ba6 0x1902008c065113e 0xaec32440498892 0x1ae175833a80cb)) (q (w 0x172c31d89ad186d 0x15e410286f280fb 0x1e6c31781730ae2 0x1c2438689ed12e2) (w 0xb1403e40878a32 0x320422d8848814f 0x2c405340a98812 0x22f415f8af2814f)))))) (q (q (q (q (q (w 0x232a099c28d1166 0x4ce099814d851a 0x260c0a6850f18a1 0x2b5c14a81330f76) (w 0x4ce00882a505b6 0x4cc0a6c28d1189 0x53e4c28af28267 0xa1c4fd81758a1e)) (q (w 0x20044058809102e 0x2b5c09987ff1022 0xb6c14a82a50022 0x27ec497880a8267) (w 0x172c008809f05da 0x2b5c46a4179806a 0xb143e6897115e6 0x5e446b88010a1e))) (q (q (w 0xb6c14a8011006a 0x73a0bcc1330526 0x1a43f98783137a 0x258c41d418b857e) (w 0xad4424871b08ba 0xe4c1a7835307be 0x20ea0c7c2bf072a 0x117411182690646)) (q (w 0x121c5cd87f31352 0x9140c5818f081a 0x135428c8293006a 0x238c00889430a0a) (w 0x2b5c49c418b852a 0x5e440b818b031f 0x5e609982db054a 0x2564408897f0925)))) (q (q (q (w 0xa54099817911ba 0xd12099c2db054a 0x1fbc5ad840d00d2 0x4d40a9846708ba) (w 0xc9419388350432 0xaec2494179988e 0x1f5439081790317 0x25640a682ed1822)) (q (w 0xb6c152889711ba 0x118c486414d8266 0x13d45a84179905a 0x119c22e840d00d2) (w 0x2bcc41087e1117a 0x1c844b887db039e 0x232c28787d50f9a 0x44282828d117e))) (q (q (w 0x62c16d82a5029a 0xa34459418b85b6 0xed20c5c18b052a 0x2ef42c2817302fe) (w 0x14fc28c8bc9178e 0x187c15385cb0eee 0x5ce28787cd12e2 0xe341ca80630701)) (q (w 0x117447b884906aa 0x3064411846308ce 0x1c44282818b11aa 0xa94471850f0faa) (w 0xb6c14a801111ae 0x13540b94191829a 0x53416d819102e7 0x236400888d70316))))) (q (q (q (q (w 0x124c152829511c6 0x68e0a78c108323 0x1de41318c7f0b09 0x6ce3e387c10e0a) (w 0x1fcc026840d19cd 0x18c10c8223038e 0x15e41db8240809b 0x30e40d641c98ae6)) (q (w 0x7243cf87970e0a 0x18fc3118621009a 0x174c0bb81b3172a 0x135457f817b02fa) (w 0x4428c81a31286 0x172c2828273067e 0x63c026c2bb048a 0x5340c581910926))) (q (q (w 0x63e09982a505b6 0xbb44188c3f1259 0xaec026818f013e 0xa9400881910926) (w 0x62c0a6813305b6 0x4ce61e88ce809b 0x3394664414d95ae 0x16d40a6418b85da)) (q (w 0x1a14282818f8c36 0x158a026c04d0b9e 0x70c0b28c9508ce 0x31bc18e88f900d2) (w 0x192c4ea812300fe 0x1e8430d85b50842 0xa4c28080110b9e 0x14ec5e041918d1e)))) (q (q (q (w 0x23b20d1c20f039a 0x102c2c6859d0386 0x6b40d18562835b 0xf7c4e180630fca) (w 0x174c55e8343063a 0x140415280110322 0x1342b288970d1e 0x1cc40f18514809b)) (q (w 0x2dac2588bc90ae6 0xf3c4c187790f36 0x26443dd87c10f86 0x184424885ed0eba) (w 0x187c26a85190a7e 0x68e176833a8323 0x29120d6c1490fad 0x26ca0d9c24505da))) (q (q (w 0x5f455141c981f6 0x1cb20f1c2210a3a 0x260c3cd864307de 0x17b437d870113fa) (w 0x7be26a84910a7e 0x7ee2f68cb51469 0x1e243ea864316d5 0x2fd20fec53f0bda)) (q (w 0x2ea46a5420588b2 0x8563488abc841f 0x852125c565066d 0x2a9c5fa421589fe) (w 0x1a4c0ae846708ba 0x93e4e18bf482bb 0x123c5d242518ba6 0x225417e8291006a))))))) (q (q (q (q (q (q (w 0x223c008888908ca 0x21ec0ae881d0496 0xe8c68642578516 0x116c6a9889484cb) (w 0x17242c287751306 0x221c13288930a32 0x9446ac8ad7069e 0x223c008888904ae)) (q (w 0x57440e86930496 0x576145887b0ba6 0x65c2a18b47163d 0x135457842578bea) (w 0x3564443834f04d3 0x9ae008888915ae 0x946238846b04a1 0x574442842f1106))) (q (q (w 0x143c4c2875c84e3 0x1f343bb826a850f 0x222413888950a1e 0x9ae125888f0022) (w 0x2072138c48f0949 0x225429f827108e6 0x30f41328bf508e2 0x92c44780111112)) (q (w 0xa4401a828b10f6 0x9ac44986870b9e 0x92c2fe8cce8497 0x92e13588930d0e) (w 0x92c441815d1289 0x574219889082bb 0x10c423088828497 0x22140ae826b9122)))) (q (q (q (w 0x2242148c8950496 0x99a149c15d1786 0x2b5c18284590c8a 0xa760ae88910526) (w 0xbf461e85ab1125 0x6bc43d829d0522 0x20740ae88910aca 0xa4c102829308c6)) (q (w 0x2244199829308be 0x2d14180429382ba 0x574088429d92ce 0x1d7c4f889748223) (w 0x71426887fb17be 0x2c9c56b88871742 0x222c43f81111106 0xa4c44785e5107e))) (q (q (w 0x22140ae88910522 0x306440e41118496 0x1c540b08035024e 0x134415587110ff6) (w 0x14640e281710f6a 0x222c43f88871742 0x170c148888f0bca 0x1d7c56b815d1122)) (q (w 0x21ec12588850526 0x2c444d42a58222 0xd43fd8ba90553 0x2c4c58bdf1a4a) (w 0x5744488293054a 0x44443d824b110a 0x222429f820e854b 0x223c148815d1122))))) (q (q (q (q (w 0x2fd40238b288603 0x116422f89bf15d6 0xde440e82fd0602 0x2214149829108c6) (w 0xa94088887b0496 0x4460ae88911786 0x220c61e845f0409 0x224c0ae88910862)) (q (w 0x57444883330222 0x81627485068223 0x92e44a84610665 0xd415d8a890b35) (w 0x1464088887d0bc2 0x2e8444385d91126 0x92a149c5650bba 0x21ec074881d05ba))) (q (q (w 0xaec14980ad0f7a 0x10b444980351742 0x17042ec85e10bba 0x44443e85650b5a) (w 0xa4e238824e8497 0x17143078b330f55 0x34b44438ba110f6 0x30c20e8bcd15ae)) (q (w 0x21f42b2883f085a 0x22542f2824b0222 0x27d40e28b8e854b 0x83c4498ba50f9e) (w 0x33cc4448ba90a7e 0x1794152860b0c0e 0x44443e8565112a 0xa4e2358292841f)))) (q (q (q (w 0x22aa107c24b041e 0x15942fe842d179e 0x15ba125c20f1122 0x221424e865d178a) (w 0x305c6208149103a 0x27bc319849109aa 0x221c38886e10ff6 0x2b645da834f06a6)) (q (w 0x282c20e8ad70faa 0x2e9438c8775006a 0x33cc3b28b330cee 0x225429f824b10f6) (w 0x222421680c30526 0x224400885d30bfa 0x44443e8365041e 0xc1c4228c40841f))) (q (q (w 0x68c01a80bd0ff6 0xbf42f88637019a 0xd2125c13f063e 0x44443e42a595b2) (w 0x14645b941118496 0x4fc06682eb111e 0x221c56985c910fa 0x22242fa86790bf2)) (q (w 0x2f418387fb0022 0x18dc1398895052e 0x32e427c81110522 0x9ac08888950ba6) (w 0x2242125c111112a 0x221444a843304a2 0xd2088c1110496 0xc1c15d80bd817a)))))) (q (q (q (q (q (w 0x2eca128c87d0c6e 0x44612588850222 0x92e2358bfb17e9 0x1a5c29f80111111) (w 0x2fd2135c895111e 0x172c35742919982 0xc165a987188603 0x2074183c7db05e6)) (q (w 0x21f45fd8bf508da 0x22242f685fd02ba 0x68c01a431d8022 0x39c0748bb510f6) (w 0xc740618307103a 0x55400888890bda 0xc1e0ae825110fa 0x20740888b5f10f5))) (q (q (w 0x2c34183889508ea 0xc1c44a824b1126 0x2ecc58688930bfa 0xc1e2398bf48497) (w 0x2912125c24b1415 0xae441e81510b4a 0x2b4c448431d8b96 0x1184191c8830862)) (q (w 0xc8a19ac67d0c0a 0x21f416e881d08c6 0x22540ae85ff0d1e 0x2c41154323866a) (w 0x96c12c422b8292 0x30612d80c084b3 0xd205cc0b90069 0x2fc01a426d84da)))) (q (q (q (w 0x9be1378034817f 0xd219ac5db0069 0xa3c01a43378bc2 0xa161428034851f) (w 0xa5a167c2cf0069 0x96c0c9429784b6 0xcf656e80348327 0xd21a0c7150069)) (q (w 0x269401a43439316 0xd1e56d8034868b 0x1ca1aac25b18dd 0x96c129407384b6) (w 0xd7612d8ce884a7 0x2c8a16cc2d90069 0x81c01a435f84b6 0xd864b08034840f))) (q (q (w 0x216a03fc25b00fd 0xa0c01a425b84b6 0x36e06d806a806b 0x37e07280df0f21) (w 0x1b1a141c61f1419 0x24321b9c197043a 0x136426d890f12a6 0x1eaa1bfc56509a6)) (q (w 0x170c2f2860f0e46 0xe962e38d068707 0xea600a800f15a1 0x21221dac9d31979) (w 0xeee4e9845b08ca 0x73a1f7c3f71211 0xaec0a98223006e 0xfde56b8934806f))))) (q (q (q (q (w 0x2bfa1ffc5990b41 0x245a204c2c302fa 0x15245cb443b885e 0x11141ce8b410832) (w 0x18ec31e80490a4a 0x1ae2024c4910c3e 0x4bc160803b00f6 0x1b7c05a826301fa)) (q (w 0x1c3c08089ed0d9e 0x8ca01dcc250e12 0x25c4130407b97be 0x20b205ac5cb13da) (w 0xb72119c463115a 0x22f40d788d50576 0x2b42e089350466 0x270c49b8d59040e))) (q (q (w 0x28dc61e835313a6 0x24e422f845902f2 0x118456b8565084e 0xe540e185888467) (w 0x19541a985030a7a 0x145c4c183a9103a 0x16ac0b887ab05e6 0x187c2e482bb038a)) (q (w 0x2dc1d041c38bca 0xf24400803104c3 0x5c41808517088e 0x5c6056884b0bca) (w 0x238a130cbdf04c1 0x145c2f388f508c2 0xe541e488d709a6 0x3214015803106ee)))) (q (q (q (w 0x356446f82070802 0x200461e88e106a6 0x2c9c4e9884b04c2 0x27f40ca84bc8583) (w 0x1eac292828102e2 0x23d417082f90f5a 0x235c26b85ab038a 0xd941bb88e318d6)) (q (w 0xe845c980a508c2 0x98440082c50582 0x237c425882311c2 0x118c56b88d5119a) (w 0x10041d98b270c16 0x81c6ac89d3187a 0x270c2e085b306a6 0x24b40ca861282e3))) (q (q (w 0x146414089fd1306 0x183c47a82e10f56 0x8dc63583af0b56 0x2b5c68f860b035e) (w 0x16cc1a982071ab2 0x2c4e184610b82 0x182c5c98377014a 0x2c840e2423793a6)) (q (w 0x25040d78c6b0996 0x8dc4ad893709fa 0xd4c6ac8c3d15ae 0x2e4c1bb836508c2) (w 0x225211bc9d30c16 0x118411b82c18512 0xbe629f8382846f 0x202c40b81af09ae)))))))) (q (q (q (q (q (q (w 0x8dc40988151012 0x2b5c4f88b9306ee 0x35644e98c3d0c16 0x253a11bc46106a6) (w 0x202467e85190512 0x17942b283a717be 0x2f7c409439d835e 0x118440b43a19202)) (q (w 0xe9c5ef8815073a 0x2b5c01a83a1035e 0xd64d7828b164e 0xfba160c4610581) (w 0x25021cecc8508b2 0xe741b283770996 0x136c30787ab13fa 0x289c0d785e50312))) (q (q (w 0x2b5c4ad8771126e 0xb044d7828b164e 0xe864c1850e8313 0x183c28c87ab125a) (w 0x15941d785e511ea 0xe9c1ce834306ee 0x2b5c51381af0aca 0xb0401a89af164e)) (q (w 0xd61458d1f0312 0xd400b823712e9 0x257416e8836806b 0x1140e188348313) (w 0x12040bc84f7105e 0x116422f8463084e 0x1c5c140404585ba 0x23bc3d582e113fa)))) (q (q (q (w 0x250c67b813b0c1e 0x31ac40b89391076 0x11416e883882f3 0x17043e5818902f2) (w 0x5c44f88d59015a 0x30f41a989d31386 0xd941bb83b30802 0x38c4ba825508c2)) (q (w 0x2b5c00b83411536 0x5e601a860b08c6 0x13f41d2846112bd 0x321440a83770276) (w 0x21cc3b8883904c2 0x5e4593846315ae 0x81c4e98c3d0802 0x70e01a817106a6))) (q (q (w 0x145c0e280b50f59 0xddc1e48cf718d6 0x24e43b98c850062 0x81c15d80ad15ae) (w 0x2b5c022423786a6 0x270c2e080ad0766 0x8dc1a982070576 0xd40b884610386)) (q (w 0x2c9c0bc840113a6 0x22a46428574808b 0xd4c200817906ee 0xf2428b84a88387) (w 0x20dc480861f0062 0x70c022895d12b6 0x5c46ac820708c2 0x100461e835313a6))))) (q (q (q (q (w 0x5e401a8b2708c6 0x117c22c800e8063 0x135c2d540458062 0x174c32f417185e6) (w 0x8de1d883488387 0x24040b88771120e 0x77c23087730386 0x1d8c41387a50eda)) (q (w 0x2c9c2318ad7008a 0xd60188179006a 0x11641be85651091 0xc401a84b3008b) (w 0x292c46b403188be 0x71440582bb075e 0x27b43d583ad1886 0x17ac496870912de))) (q (q (w 0x5c6231882e806b 0xd42318c19105d 0x250401888bf15ae 0x2b41a98207187a) (w 0x11844a1403593a6 0x117c0224035806a 0x356401a893e808b 0x77a01ac04506a6)) (q (w 0xe74052838f008e 0xd413389bf06ee 0x114200835313a6 0xde45ba842c806b) (w 0xc40528d20808b 0x270c2d6804513a6 0x205a0bcc40106a6 0x21e4465895f075a)))) (q (q (q (w 0x1eac38289fd1306 0x70e2f3860f0f6a 0x256c4ae8173118d 0x70a133c949126a) (w 0x70e2598267075e 0x255c41a84d71629 0x24cc4ac88c512aa 0x10b423183650386)) (q (w 0x634130817908c2 0x30f401a803115ae 0x274c05682071ab2 0x270c2d680450b82) (w 0x1fd20bcc40106a6 0x70e58a87bd058a 0x41408187850d99 0x2814612870d02fa))) (q (q (w 0xbf460c80cd026e 0x179c0e18839102a 0x137a081c24509ae 0x225434a89fd0272) (w 0x149c47186fb0e02 0x257c41d881704b6 0x40e26b85e70206 0x1a54117850310f5)) (q (w 0xe9447a88b30a2e 0x232c3ff8821026e 0x12cc19f81031192 0x1dc2081c4d70bce) (w 0x2dc3d18773150e 0x274c61e803117be 0x270c2d68045040e 0x135c230840106a6)))))) (q (q (w 0x70e01a81790466 0x8be2168c8506bd 0x8bc1b284630205 0x30f41d9839f0062) (w 0x11842e080ad040e 0x270c2d681790466 0xd44e9840106a6 0x25446f40358386)) (q (w 0x260c60c8c11106e 0x9143c186fb12de 0x2574463807b1026 0x30f4018803512b6) (w 0x5e423082071ab2 0xd4c4e185ad008a 0x1ac9d30802 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(3,1823994134176776196),(7,119860593524869),(8,2040039),(10,119860593524871),(12,119860593524883),(13,77380587638373577205080233),(17,178125984538633),(19,490930293943975942),(22,17047003262),(24,15101255863),(25,896314743211597958),(26,15101255885),(27,309520072839564478126647050257),(29,1906512761517155671258101800271004087629813615572371554324),(33,108203214755541699262603271),(36,1375113618525619049142452515491292374456585413428563714615412659470340),(38,16711950505),(48,7563885733583007129735),(50,38388006967725399397015572),(53,309520675531348156986387849238),(57,139103723774005),(58,1139543212715417788),(59,130302598029444),(61,1116979029250982008),(62,37783433354932895636430868),(63,85771907293237),(65,9445872513895646904477),(67,8194863516362811662362238727618613),(68,131402243891334),(69,9408924972109620846761),(74,132506252222623),(77,11806479219254303629329),(79,38388006967746290789048373),(80,2556434542484047939486829555799135192709772438290716336134),(81,129660504112334830194294803),(83,4612235516959246426141),(84,77380661375801475418267793),(85,968374535534575763),(90,126035128867268016761905172),(92,10000425012),(94,10537312308),(95,10000310324),(96,702643465285042229),(98,1787965338030366724),(101,140752589136017),(104,1787965339640979460),(107,9445872508951535927465),(108,15827698258648691277843),(109,309520676343049933326802747423),(111,7896030709700805820502),(119,963857191810539654),(120,117659959279767),(121,3449191),(135,100615985537171),(136,756686659403571231),(137,8080498149338322731155),(138,42208100627671333898712746491858886778),(147,846764701547470995),(148,67705675641572404597547061),(150,4686036011203080675359),(152,136354475212887),(153,9445872513900345164004),(156,3481957),(161,1139537164662710374),(166,1153060609606975728),(167,14130777986341253455932),(174,16711688360),(179,37783285587324972227100694),(180,224307217989731),(181,216060880781411),(182,77078356084376432981581986),(183,1148557009375518910),(184,1035951623782580254),(185,314474553079791145836574335029),(186,4686036006804967432252),(187,134150955778161),(192,1315079681447600132),(193,1328620168083259436),(194,1441205211435089968),(195,279807698323392388059114111008),(196,5152346105344007452107789415391252),(197,38387564200843729393082421),(198,1966243),(199,9445872513350589350120),(200,21104030021522241120936937458699518017),(201,1026915284114505781),(205,1324087980348203014),(206,767611684758568444479169282054),(209,314474553264073912597447180310),(212,132506722082952),(213,89618586804285),(214,85771571175457),(215,1013416031312355440),(216,1035937327917416615),(217,314471831225602389870454767636),(218,1387177408263913501),(222,309519165776233357734404456468),(224,1031442525993869471),(226,1693419988264484965),(228,35062058781549237465686049),(229,1806001728584532012),(231,1441214007528095761),(233,38387859407305049750503455),(234,140204713124009),(236,3456759802610970293228846919682433648594952196),(237,1148557009912398039),(238,72240992360238507778736264),(239,131951194325124),(241,287236245327359959558202499117),(242,1387137825576951828),(244,419248481433552829839782970026420777222164),(245,11363685274753373151252),(246,8458079279276121550873565743300653),(247,51344007483018528566253314883191324734),(248,105016045478050),(252,127558852845701),(253,2576138397908276721660621614391334),(254,8762808124070699896440574112874558),(257,140204713058509),(258,1148550411634614448),(259,1605684),(261,14093884498194169782319),(262,963856087936049173),(263,118208775200839),(264,8560329701575210754183),(265,127558852305022),(266,136905372655809),(269,38387453349228756192198673),(276,869296994543542434),(277,11807303351597028188189),(280,8818588628804915822788),(283,68010010372117221862326404),(286,1148557009912512744),(287,135254359990407),(288,279808000370424893023302664236),(293,138555176583265),(294,11363649248705133297709),(295,134155050008744),(296,864783497432113213),(297,348491185552484619823908299273798363037749),(299,279805884750276584673319968799),(300,837769598262722613),(303,1387141674136010772),(304,923326994590113926),(306,9445872510601541746907),(308,13134644792563942072388),(309,77682855991268429306069103),(310,12684795956),(311,11074183220),(312,572017629507002399),(314,1396149973036613654),(315,11437445232199360462895),(318,100066162040855),(319,4237311749177297981555786200275051154778791982),(321,4686035998005518549021),(322,12282306612),(323,4686036006804967432284),(327,12953395252),(328,77380144799409571936665760),(329,140204108865704),(331,105565331456053),(332,1135030809477693470),(333,11437512783995016241174),(334,4259615217133325877715795033084756271818965022),(337,14020088505353087230043),(338,1286196),(339,14020088513050473570349),(340,4612231011160595800093),(346,126035128867289459990233148),(355,11806488200064608370720),(356,8301899612812734611484),(357,307041168527758110209454997532),(358,1139516821281816738),(359,139100906020916),(360,16107708528),(361,13208413752811003355174),(362,9408979022453518377122),(364,9445872508947844579380),(365,138555177050236),(366,38387674710156541597835284),(367,628947897750361596845895565510),(380,4686036011203685056615),(384,15385147558008749203476),(385,311992928758686608703401328670),(386,1445725307763867710),(387,981902929958338719),(388,123159664599136),(389,981902930092851399),(390,139104933036273),(391,1148522920622260386),(392,77078356093389128183595165),(393,633902378470293668715352744098),(394,11363716799951167463444),(395,14093884494345342033979),(396,1139547605459583089),(397,1144019871287582878),(398,37782510824075525559132180),(401,5050916746417031107177748820828180),(404,314470925933212750347396972561),(405,68009751991578509574258824),(408,1720444884026351671),(409,15033761913),(410,16980549684),(411,2007092),(412,106115153993840),(413,309520675531379683284700364822),(414,9408979024651467292724),(415,1491011),(416,1204276),(417,1089588),(418,140204712665140),(419,16979828788),(420,887298196832829572),(421,896305396087570564),(422,124804368744580),(424,178125984538628),(426,864795044049289269),(427,126458199482487),(430,7084410015748688412725),(431,702644564997996597),(432,13154541620),(433,125908712800453),(438,1468220762757849094),(439,1468229558850871302),(440,981902929958592674),(441,314470925933212746498435309600),(447,76170222760986037715804246),(448,1035945575865442438),(449,572025880273862760),(452,14026965129),(460,1567320846489067548),(464,1860056473481912423),(466,314473343821745462803484106781),(469,1032478869355459468289835966483),(474,1148554259522027640),(477,140203840512148),(480,628946386297930151885222052014),(482,307041169708493862060008423452),(483,138554371768461),(487,108203214755541699263078479),(488,3991994022093203360272890240274414771796033580),(490,136354475016279),(491,8560325195776425787526),(494,314471831225611399818488578068),(496,138555176222816),(499,1040449724644516002),(503,131956496613585),(505,77682819088775284944150716),(507,16643981412),(510,77078319244940828349309135),(511,13208422760010325221414),(516,4612194981816908029997),(520,262460819450183652363227676676),(530,108203030288100962368938063),(532,314470925933374893678213390389),(541,136353804124257),(542,15237560094622271291418),(545,115465919361877773749215310),(553,1044962122311065735),(554,307041169708493860410606764060),(555,886458763716739102561779728391),(574,1071984270166769830),(580,13172074213462178717749),(581,9335178535359395365025),(585,16711491636),(587,15436906723),(592,7181353014),(593,107598678058758090038738980),(598,1062977070777794724),(600,14093884498193834369086),(607,1044958821762605192),(609,136904230830134),(610,126458199482470),(613,13208440776058035019846),(615,140204713124028),(616,62642445476905408454064726708182335517),(645,11363739315200122454036),(648,11806479210458210877493),(649,32040297616812779986280454),(650,14905541226988472623148),(653,1445725307562541118),(655,8412679134459850465366),(659,11363757365882650009629),(663,77380587606848376122130589),(666,1000293939306801604551871209504),(667,1080994217999302828),(668,126035128889807458127020068),(669,1135037413527748780),(673,108203030288100962167349295),(678,14093884498194169995343),(680,4686035992508765741087),(681,2576128482599459764189059174686726),(682,1144046262788145329),(683,9445818460806728515759),(685,9408924972110761697442),(686,9372026984762030350542),(687,633902378470275652120437309614),(688,1144046262788145326),(689,1144045712428351662),(693,1139528916110147614),(694,1616862093402579047),(699,13577312602188096593959),(701,73753035326197800407015537),(706,107598678099293235598630980),(714,1387154319325175837),(717,37783396461468940560269372),(718,633901471333153050184327495877),(719,210015244238899),(725,572025880273813566),(727,633898146381262183639578845353),(733,292173496529775496914872295446),(746,7896071240446439505981),(751,14020088513050675093573),(753,1148541614400569430),(756,1139528915506970783),(776,108505778346419773397311553),(778,16711606324),(779,7261894955399589720474234959290400),(785,14020088509751603241019),(791,114859316620751259287593005),(792,113945944534689999508381741),(793,123709488201863),(794,38387564200849226951163935),(796,138555176222784),(799,1711436585126035516),(806,140754468831420),(807,314473344338484013438528708670),(808,3383639),(813,210015244632126),(814,4685968426419525910560),(817,141304157659311),(818,117659958976631),(821,38385793119740274898362390),(827,609131486396694052387670122549),(837,1157564208629350464),(847,115463853326544813659774998),(848,1396185707164516383),(849,1787965337157812228),(851,1751958533056086060),(852,3318039),(853,1842008532686258180),(854,3514711),(856,11843332145867213127700),(857,3514653),(858,11843318661460032880688),(859,124826092412252981700476978),(860,2435051291319650533380),(861,3252489),(862,3318025),(864,38387564200851426310103071),(865,3547409),(866,1769972931565568044),(871,3514649),(872,3547417),(875,3318043),(876,19275672069133640936976286897315938316),(877,14056927951404959334448),(878,3547421),(880,3547423),(882,3186983),(884,3252519),(885,14352044320389790793794),(886,14499618272979467206722),(887,1783483730447679532),(888,12876304794493026664514),(889,1819512527466643500),(890,1842030525603495980),(894,4686035992508765798431),(895,14020097521897922011165),(898,3547445),(899,126034501659974902866935813),(904,3547447),(905,11363649248705133256724),(910,1400689311288836158),(912,3547457),(915,38388007003754196415979542),(916,32039338435667140194697220),(917,3219805),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,1787978535861379090),(924,14610298737421724516418),(925,1801489334743490578),(926,1288065231247106062),(927,126035018231867610875183154),(928,1391682112235356247),(930,130568490055422470280331314),(931,3285353),(932,3318105),(933,2810177),(934,1544804495337644054),(935,1724948480633831455),(936,11437553318590417379350),(937,3318109),(938,314474553374993101359086895207),(939,262472305979671133941301526556),(940,139654150996065),(941,1139547059596288120),(942,14020097521898996146268),(945,1026900988382969956),(949,3514721),(952,1134987379439861884),(953,1143994578694602878),(955,3416421),(956,3449189),(957,125358687854692),(959,38388006967746293205008422),(961,1387177408264028189),(962,3481959),(967,38387896273750158593155101),(968,963850593599782998),(970,16375849107),(972,2393604140929220610521119093817382),(973,3481969),(974,4686036011203080978492),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(983,1153060609606852813),(984,139654620700759),(988,299617157098853693286259228704),(990,4464580473187998277652),(991,314473344264642967556124311583),(996,14130714927699797540944),(1004,86871082803233),(1005,1441221704109490207),(1006,9076843046387410665607),(1007,1026938926231969892),(1013,1391629878520086536),(1014,299617157098894247123717963793),(1019,1148557009308385505),(1020,5152356030023180206816579912515638),(1022,1148554258851397752),(1025,1117012568181407864),(1030,108505778314892924187762710),(1031,140204713124072),(1036,623995533130310268431912976580),(1039,70126220901793329763860616),(1042,1139543212245655721),(1043,711649014467035166),(1049,140752589152401),(1054,37783433390982034291671069),(1056,529896371009440431784713445429),(1057,287221736446443472858439221268),(1060,131956026753228),(1062,11806488226453558583313),(1063,1000371008844342418963274612780),(1064,3210026235790281318431),(1065,299617156655956188533887336477),(1067,314473344264642967556929617951),(1070,1116972980930379863),(1071,1044949476651892871),(1072,4464643549974282149956),(1073,114861087508177387602190381),(1075,8560253110688288637014),(1076,136348636741648),(1077,4279937393164946939933),(1078,1116972981131706488),(1080,4685981958111746310182),(1082,139104932995287),(1084,945894393560890520941710073926),(1088,1044949476652384391),(1094,114852565098911131977130029),(1099,16711688304),(1100,131956429471856),(1102,140202833707143),(1105,131951932645510),(1106,1044962121102794887),(1107,16375849093),(1109,1080982120351064196),(1110,572025875844210719),(1112,1153060609405649084),(1114,1044962121035686024),(1115,140754603188397),(1121,314471832037259129113675030548),(1127,77380587633871627583520972),(1139,11806353092076257116189),(1142,1085495068646211720),(1143,299617157098853693286393544736),(1145,11363649242107861958661),(1146,314474553374993096960435986461),(1149,7932955736241568268438),(1150,77380661380311127124476073),(1152,1116972980930379896),(1153,108205022599511867673821254),(1155,2072772),(1161,63473212956936797456579324201593569311),(1169,1720444884227702831),(1175,35061247124809994245414941),(1176,117658347823127),(1181,9408695262138332397718),(1189,1157564208629153856),(1201,11806208974138932191261),(1202,139105000063037),(1203,1720444885033467966),(1204,1720444885032951839),(1205,1148541613997826237),(1206,2353039321721917269672125079879748),(1207,3383607),(1208,3416445),(1213,2072724),(1214,11437512784544503603222),(1215,4686035980413466746909),(1216,140754603188460),(1217,3383679),(1219,314474553190408551085539557407),(1222,2072645),(1223,38388006967746293205008432),(1227,140754468921580),(1228,108203214782563847118823494),(1230,1148557009576534204),(1231,9150310206077084893214),(1232,309521886338974364513270726688),(1233,1153060606586691772),(1235,314474552489432272435614580767),(1236,140754200477928),(1237,11437512786193771044895),(1238,3121461),(1239,139103321989303),(1240,7932847631706153353351),(1241,35062058781549237465686036),(1242,1049444274347475008),(1247,15503909014),(1248,1720444885033468014),(1249,1999053),(1250,9445881522748867313852),(1251,1720444884831707191),(1252,1998869),(1253,1130534363857469609),(1254,8486529217774857560160),(1256,2629943),(1257,1679508),(1258,140753663434912),(1259,127558718603428),(1260,1139548161054310509),(1261,38388006967746293205024816),(1263,262470492037476332793191841836),(1264,3121463),(1265,968383332164452484),(1266,257522057164172478927826354196),(1267,314473646274736963220564008998),(1268,1085494518889906311),(1269,127557107761288),(1270,3416373),(1271,135254359924871),(1272,13758603411),(1275,14093884496544365289527),(1276,140754468757692),(1278,3383655),(1279,140204712927420),(1280,1144045712428294318),(1283,703187724824897537175839735820),(1284,26296534932603932728795168),(1285,2039956),(1287,136354877857879),(1288,11400650854583918886972),(1289,309521886338902304169849552916),(1292,38385793119740276106379296),(1293,314474553190408538990710325280),(1295,76775091562264502229016737),(1297,9445818464106941358256),(1300,633901471333153050184327495884),(1302,11363716799950899028004),(1303,15385147574505182167100),(1305,11437512784544503603238),(1306,11437553318590417379366),(1308,9335160520960953245874),(1309,14020097521899197399100),(1310,11363937507118831517716),(1311,136903560536150),(1312,1324087980348203017),(1314,287221736446443471758726266900),(1315,9408924972108614082722),(1316,37783433354935644281241632),(1317,132506252222621),(1321,1441249191900200992),(1326,1157562001888608368),(1328,756683909819277361),(1331,4685909879624235917343),(1332,9445881522749001547966),(1334,14093884496544566927422),(1336,1720444884832100455),(1337,15790975927630359339028),(1340,9224480056518695641235),(1343,14020088513050473963612),(1348,1212485),(1350,1441220604597764125),(1351,2150128559605231334346751075393563),(1353,38387564232378273640202288),(1356,13171538285660035973180),(1357,118210789040275),(1358,9150553435095270719608),(1359,314470321470415540720478142508),(1363,140752589529248),(1366,633901773896676373164203974816),(1368,14093884496542821785631),(1369,108203214782563847118823462),(1373,1085494518890414216),(1374,140754200363223),(1375,1720444884832165950),(1377,1153061709319897316),(1382,1396180759832092691),(1385,140754200477937),(1386,136353804632183),(1387,229),(1391,1117010918779379832),(1392,67128407373934418065678652638176313366),(1395,7674638256169058181253),(1396,1153060609606557853),(1399,11437512784544503578655),(1401,14020097521898996146236),(1402,9150553421901131186296),(1403,14093884496544902029359),(1404,1085495067438268552),(1405,1108003719122182303),(1406,1396146124343336982),(1407,37783101291044111051563044),(1410,107598678076773038438522948),(1411,210015244697707),(1412,1720444884764598331),(1413,130857387729111),(1415,11806488233050628382752),(1416,108312969494662),(1417,11806479192865621934111),(1419,14093884491596093415511),(1421,9076766447803705073727),(1423,11437512780695877238815),(1426,981902380337037398),(1427,14429905031),(1429,132504910086280),(1430,9408956502805039865976),(1432,14905446628856175190060),(1433,1860056469454905366),(1434,1860056473280626750),(1437,1085494518219407496),(1438,1117025213370474616),(1440,421967749342159459622661963987299036446724),(1441,314474553190408538990576066592),(1442,2576128490155799620174094440783916),(1444,13245293703768039637030),(1445,9076883579334148350118),(1447,1148554810352271575),(1450,968386082956894272),(1454,20771581045703949374912865425217019933),(1461,7261909810680282510471119617310798),(1463,1085495066833854599),(1464,127557309087877),(1469,4685968426418586255391),(1470,1148554810553671912),(1471,314471831225602389870454898708),(1474,11437512786193771020319),(1475,2535563673064669834444415701450756),(1476,136352327540800),(1477,2072805),(1481,1108003719121903763),(1482,14020088513050138124341),(1484,16711712916),(1486,1153060609606951141),(1490,1720444884228038718),(1491,14093884491596093202463),(1493,1008926177124458592),(1494,1121513966301528118),(1496,1720444885033214014),(1497,14362673249),(1499,140204712665245),(1500,140204713017569),(1502,38387896287284599928447056),(1503,1999077),(1504,9445818463007429894320),(1505,14362673273),(1510,1998981),(1511,2039941),(1512,314474553190408538990575878175),(1513,864791189852258327),(1514,136903559659574),(1515,1157565304919687264),(1516,38388006706498477456834582),(1517,11806208971389683367967),(1519,1286277),(1520,7261830582517546880698291272990726),(1522,1108018014988288207),(1526,38387748731322766442594336),(1527,9445872513900344778909),(1528,1876116),(1530,119860593524904),(1531,1000352269977598010409483690016),(1533,135254360318102),(1534,140204444647665),(1535,2474746160557239841457292339200020),(1536,16980582548),(1537,11437512784544503603231),(1541,2040037),(1542,292173496603584993957834391574),(1544,1720444885033033783),(1547,1396180210076278806),(1548,1396185707164639263),(1551,2039829),(1552,1080994217999245484),(1553,7261830582517546880698291272990743),(1554,292172589650920817312087097366),(1555,14020088505352482988085),(1558,9187577559523157352663),(1559,132506654990502),(1560,9335137996365948010660),(1562,38388006967746293205090369),(1563,11363757332347545362452),(1565,93091568047714663261249556),(1566,2072781),(1569,11363739317949035880468),(1571,1441187618913443871),(1573,14905446628856040955950),(1575,16376438989),(1578,314466089824173476203163025430),(1579,2072597),(1580,32038674285319895036256262),(1581,2535600817613557656686692804059165),(1584,32039153918684608174850087),(1585,1008926177124515936),(1586,11474446838078146199614),(1587,4686022490505305563183),(1588,1720444884496162871),(1590,9076897086833689796755),(1593,140204444549313),(1594,292173496529775496914805170198),(1597,114362498449541),(1598,131957302001805),(1600,140752589545632),(1601,11806488200064943783967),(1606,1085469776657326242),(1607,115457101795695838296924199),(1608,72844643581776435227148424),(1609,7220825055145248243908484553678899),(1610,9445818464106471358633),(1612,11806425149670295044143),(1614,115457101795695841719599151),(1617,2292174748148151892795913272614918),(1619,1117016416337518712),(1620,33853833920188962826453008),(1622,9445872513900344778913),(1623,8855464081656862548032),(1624,15348222528170928521238),(1625,14093884494345342009395),(1628,1148554810553598177),(1630,1148554259522486392),(1631,8523220018653901873302),(1632,1153054010859167904),(1634,126456051982423),(1635,1616862092798517310),(1636,11437553330685716389941),(1639,140754200477925),(1641,1153060609204117692),(1642,77078356138431724748464290),(1643,127557309071495),(1644,8855464099249048592480),(1645,4685765761687045324832),(1646,1008892084880941089),(1647,1139544861982810300),(1648,1860056473280192567),(1649,1860056472676524094),(1653,132505782591621),(1654,15369216147),(1655,1013422078559510582),(1656,5132053817007005693838160425140381),(1657,1144014372185055295),(1664,1117018059967471669),(1665,51177428023221085793878941840464576518),(1666,67128589940392043390561083994692386836),(1668,1139547611433074913),(1669,117660630065216),(1671,105563720646689),(1672,16979828883),(1674,9335169459981761642526),(1678,1139548711078707320),(1684,138003139313814),(1685,819742003734659205),(1686,7932987261437885997188),(1690,1466516),(1692,4685909879623765975069),(1693,4686035998006323879967),(1694,500914421643819640010504582637496452988972),(1708,2040004),(1710,882785800307114081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b422c830b0859 0x8da022c45f0c66 0x16b45e6841d0c66 0xc601a8031008a) (w 0xd422f84590031 0xd42318030806b 0x183c18087ac8063 0x11616888dc806b)) (q (w 0xe62081c24504f5 0xa64494411b8236 0x208c2318d0a82f3 0xc445c41c3935e) (w 0x17a20e1c1c3045f 0x242c41588bb10b2 0xbec21881790386 0x6720bcc2f105fe))) (q (q (w 0xa6c16541c3818e 0x1c8438883270ea2 0x3032119c2ed0be2 0x245211bc2450572) (w 0x7dc0f7864d0d06 0x2e2c486819311e6 0x2cc48c880f1236 0xa5446883210576)) (q (w 0x8644728911038e 0x242c008890f003a 0xa3445c8245009a 0xa5446841ef8a0a) (w 0x135444b425b8572 0x12440bf89e511a2 0x2464486834f0576 0x2dc6888bf11732)))) (q (q (q (w 0x1e44059825b100a 0x243c00e81ef00c6 0xa3445c82450022 0x2fc4126890c803b) (w 0x6cc05680b31682 0x14fc53683170b26 0x28640cb88e51222 0x17d41228c0d018e)) (q (w 0x260c4b78011121e 0xc9c38d89ed0e32 0x64c64841ef85da 0x16d40e681d7173a) (w 0x2454341830d0a5e 0x55450c819503de 0x2f7c3c8891b00c6 0x242c42a8d11101e))) (q (q (w 0xa544688245009a 0x14142e9828d1172 0x1aac024891884b7 0x2cc12d896f12e2) (w 0x1c6c0cc8197018e 0x291440288830e32 0x24bc1938a19181a 0x17b4472891102aa)) (q (w 0xbb41228011121e 0x2ff448d890d0b9a 0x28fc46840498ba6 0x99e29f8914818f) (w 0x161a0a7c14f0961 0x9a0f8ca6903e2 0x127c28584a3015e 0x9e24884d70b8a))))) (q (q (q (q (w 0x24c048814700e1 0x2dac1cb83cf07a6 0x1be435f8733044a 0x27400386a30d56) (w 0x1a403187e70f22 0x5fc0e3805900ce 0xa3c013817b02fa 0x6540cb81990a06)) (q (w 0x1ddc4fe82d31332 0x1eb43d587050d86 0x135c248860f0f6a 0x22e433288e50b8a) (w 0x243c29e88d10472 0x242a038c9150a9e 0x243421983590b5e 0x234433f854f00e2))) (q (q (w 0x32544854071922a 0x19fc11c80710866 0x1c6441891511a2 0x1c40d784331215) (w 0x28fc48b407191a2 0x18ea038c8d100e2 0x112c18040918b4a 0xfe44404093858a)) (q (w 0x100c66b409d802a 0x24c445c409d813a 0xc3c336422584fa 0x18a4334831284fb) (w 0xa660188bc28517 0xcca148c45d0521 0x11b418342998532 0xb2e2e38c3a8583)))) (q (q (q (w 0xb02149c5d90525 0x2b5c44342c1987a 0x225410786c105a3 0x22241868293111e) (w 0x20740ae887d0022 0xa6444885fd0582 0x92c0188884841f 0x83e14c8891041e)) (q (w 0xb0644282939766 0x87443882ad18b1 0x29841c5809685a7 0x14fc32e8d0907ca) (w 0x308463e81f317ea 0x268c44a8cf30b6a 0x133c245864d120e 0x123409a829704da))) (q (q (w 0x1a144bd826507de 0x21f400888890ba6 0xa64448856502ba 0x2fd20f9c2c11716) (w 0xb4a160c467187a 0xbcc5bd82dd06d6 0x173429f81e30d82 0x48c1aa855e85a7)) (q (w 0xb4c44a89ff0516 0x123409a82c1103a 0x185413280ad07de 0xa4c442868512f6) (w 0x221c0f982730bfe 0x174c41f888b1716 0x57443e80111112 0x83c44182991122)))))) (q (q (q (q (q (w 0x9b460041f38aca 0xc3414b85b50c96 0x223c341815d0ba6 0x17fc14c889103e6) (w 0x22440f9888f061a 0x57414b41f38532 0x2982136c2991122 0x223c08a89db0196)) (q (w 0x92c44280111112 0x225430f8cf3110e 0x57443e81f31126 0x275208ac2991122) (w 0x16405080fd026a 0x102c1c68393069e 0xd9425a811509fe 0x6640cb85a90856))) (q (q (w 0x1b24388827504f2 0x2ccc3a687d50f9a 0x222c44a8cf31762 0x17cc0ae887d10fe) (w 0x92c44280111112 0x21ec06a82991122 0x1724136820f1106 0x2860f98893110e)) (q (w 0x20745fa811113a5 0x284234846508b6 0x92c442889310f6 0x28614c889103e6) (w 0x174c232845b049d 0xa64448824b110a 0x2c4191411183e6 0x119c14881590ff6)))) (q (q (q (w 0x1bf40ba881d111e 0x185415d8111112a 0x222444385c90142 0x220c0ae887d0022) (w 0x92c4428893041e 0x2b5c14c889103e6 0x9a41288a888143 0x1f343bb888f02ea)) (q (w 0x1a3c0ae826b1382 0x22140508679112a 0x17cc0f988930496 0x44444820f1106) (w 0x28616882991122 0x320a088c2ad0629 0x248a08ac2f30a36 0x1044be41f385e2))) (q (q (w 0xbb4473420f9466 0x21604280568497 0x572127c5a314e1 0x246c218895d009a) (w 0x25ac4ff415d8062 0x225c2b2845b07de 0x11944e1880284a3 0x94612885d908b6)) (q (w 0x83426284d90f79 0x2edc1a282d50556 0x215403885d913fe 0x5741288431063e) (w 0x2c695415d8062 0x94614780a08017 0x1312135c2391929 0x2a3a136c77b10c2))))) (q (q (q (q (w 0x13546338bbd07e2 0x1fc449f82fd184a 0x252468a8813126a 0x14dc0f089cb04da) (w 0x120419f864d0a2e 0x944122815d0be2 0x4d41ef83cb009a 0x894640816302c2)) (q (w 0x114018827308ce 0x241c1a7861d063e 0xe7c1f1826b119e 0x98a136c68d0bb2) (w 0x1c244f68c431a02 0xb3410b819504f6 0x8a413682ab065e 0x25ec46780ad0c5a))) (q (q (w 0x9142ec815d0be2 0x32041cf804d04a2 0x9cc233822507ca 0xf8c135818d0062) (w 0x123210bcad70d1a 0x1a3413283ef143e 0x18ac65642258bb2 0x89404a89d508fe)) (q (w 0x194c346821715ae 0x2842ec803102ba 0x85e14a80a082bb 0x3382112c5331091) (w 0x8a60d987190b26 0x192a132c2ed064e 0x9ae314855f06aa 0x28ca136c56d0995)))) (q (q (q (w 0x17c44b78983191e 0xa14050427585f6 0xae0158422850b 0x1142144c2890141) (w 0x3182145c6f50ec2 0x170c62d428f843a 0x6960d280a08523 0xa4e12280b10595)) (q (w 0x28214bc04d0141 0x124c0504299851a 0x2e7400d80d68583 0x2e7415580488037) (w 0x1a0c2e785b50c96 0xa3445c82971216 0x173c30d80a10926 0x31c05085010d06))) (q (q (w 0x5744d788b88093 0x7560ea80a081af 0x210214bc7c90cad 0xa3445c878f0b26) (w 0x243c48a853f022e 0xb3618f82ab0022 0x2014160825b0141 0x246c0508049059a)) (q (w 0x31c15582c103aa 0xb1c00e80d084b7 0x7f40ca87210466 0x13540fd86ef0e62) (w 0xab415b8c4b0922 0x302c0f7890d0572 0x18dc12282ed06e6 0x243c29f88e51222))))))) (q (q (q (q (q (q (w 0x242c0aa825b0022 0xb0451f88d1009a 0x245405081d51236 0x760508bad0092) (w 0x12631486730c8d 0xb3a0f7c2030bc5 0x32542898c8d049a 0x196c020853d0412)) (q (w 0x2ccc4f68b090b3e 0x1c6c26b88831306 0xc9c4778cdb0e32 0x1a2442a89110556) (w 0x171406b88d105da 0x2f942624041921a 0x18ac1a78b2510c2 0x192c48385170b6a))) (q (q (w 0x4d4020807513f2 0x176448689d5187a 0x246c3068ad50d12 0x282020c8b903de) (w 0x6e34480410036 0x282020c8250141 0x140c050407589d6 0x7ee27d80a083df)) (q (w 0x28ba0d3c1a70141 0x303438d85970b4a 0x272461b41fd864e 0x1414050423393da) (w 0xb14225863e849b 0xb36310873484b7 0x22c1e1847118c5 0x11ac42c8a4711fa)))) (q (q (q (w 0xf52045c0a10cfe 0x22e045890b0022 0xb3e239846d18c5 0x3272168cd1d0c95) (w 0x1c744be417982f2 0x4448742d38be2 0xbfe13985f515aa 0xc1e0aa813f1055)) (q (w 0x1fa2185c15519b9 0x4fc41b431382aa 0xc860a48812862f 0x2182191c4311009) (w 0xcbe2e185230bbe 0xcce21980311255 0x21221a2ccd308f5 0x2821aac46b08e2))) (q (q (w 0x13442e41c7838e 0x13601887910142 0xdf602684330f4d 0x10840aa80ad0365) (w 0x124c3b9884b0576 0x1e8c55e8b7d0d22 0x1e9c0ef828d0a02 0xe2e1a485d3009a)) (q (w 0x21bc3b185c90142 0xe761a4879106fa 0x21ca1d3c5010141 0x21bc0ef839d10ea) (w 0x10bc3c8834906fa 0x26821cec04d0f4e 0x187c17684930b96 0xa3442343a982aa))))) (q (q (q (q (w 0x11bc23b8362851b 0xea406d88771036 0x5542e884ab0a2e 0x212c0d5804d0f4e) (w 0xe2c3c885f3052a 0x30c43b883490b96 0xd34588839d09e6 0xa3400887a503be)) (q (w 0x13616080a10692 0x136026837d1201 0xbfa06dc771120e 0x102c1f741ab8bee) (w 0xa5623085e2851b 0xb3a06fc0e901bd 0x54c18942cf88c6 0xc4e26a842485ff))) (q (q (w 0x40a030c15700c1 0x17bc10541038bd6 0x82e2e4888c82af 0x83a1a4c5e710c1) (w 0x181413e420f8bd6 0xd8e09f8bda84fb 0x7b21bec5f11019 0x179447a41ed8b8a)) (q (w 0x2a60af80a88717 0xe920afc5cd03c5 0xaec05a413b8276 0x78e2f284d0816b) (w 0x5321cec5ed10f1 0x17c434f414d8bb2 0x7c633881f0874b 0x193a099c5d90265)))) (q (q (q (w 0x91457043a98bca 0x8d611a80a0875b 0x28211cc2390141 0x13c405043af89ca) (w 0x8ee11d80a08763 0x282116c22d0141 0x1a405041b7836e 0x18e03180a080d3)) (q (w 0x2820ddc1bb0141 0x684050419f833e 0x19e03380a08343 0x2820dcc1b90141) (w 0x2c1c14e40a1837e 0x84c1a584c6837f 0x1dcc1a681df0a9e 0x1e8c1a58afa8427))) (q (q (w 0x2f445a18b1b104e 0x1e9a06dc0db1436 0xa7602680311aba 0x84a026c04d1ab1) (w 0x21720efc1df00ea 0x84e14e8791009a 0x32a20efc60103bd 0x77c3b9434b95ee)) (q (w 0xd36218891883bf 0x225c470887511a1 0x18ac5f743c3808a 0xf3e2a489988793) (w 0xe763e987870739 0x30da1eac3eb0909 0x1ac45fb43df8576 0x256c15d818887d7)))))) (q (q (q (q (q (w 0x25ec593807a8313 0xbb42f8827887df 0x10662ee8c4e84f3 0x1d52212c0b70425) (w 0xbf41d444518bca 0x29c448f43a98b8e 0xf9c20e4459937e 0x247c32c82fd1176)) (q (w 0x15940c685d914e2 0x201a0c6c3090bca 0x247430781e317be 0x14f44558b0b19b2) (w 0x15944b489c11176 0x117e49088e90bca 0x114648f84d908a1 0x11640c6892908be))) (q (q (w 0x84a0c6c3090b8e 0x15741ed87dd16e2 0x181c58584e3092a 0x7bc5b8445986ee) (w 0x2a6c075845f8426 0x34444b4892881d7 0x4f407e80b1100e 0x18c03480ed0fd2)) (q (w 0x1f540f7839300b2 0x306438787110d9e 0x3b645d80c31056 0x3b407080e708bd) (w 0x109420f40e181d6 0xb3c41540e7964e 0x1ed43888c1901db 0x260c0c680ec884b)))) (q (q (q (w 0x179430f860f0f56 0x171c1cf84711256 0x16c40d38176831b 0xec430382df08fa) (w 0xe0c29e853f123e 0x8a16fc5650ca6 0x1a9c07e82690e4a 0xec410f813d123e)) (q (w 0x1ddc3cd85790fd2 0x1ecc1f484050da2 0xe3c4f587b50f5a 0x11c30782c30566) (w 0x2b413085eb0f7a 0xd4c4e988bb1056 0x30c45584750766 0x180c235842d1092))) (q (q (w 0x14640c682df1256 0x2f7c2b2892110b2 0x171c21984311216 0x4f656b891c8047) (w 0x2062011c4330046 0x336448f83590bba 0x159401184d309b2 0x107a011c6370866)) (q (w 0x18c03387a7014a 0x11ac631418d8722 0x24ac16fc471043f 0x22ec41588ad073f) (w 0xd6c1a98d2d059e 0x27344df8377031a 0x10c4485885909a6 0xe7a202c43315ae))))) (q (q (q (q (w 0xb3c45d882b025a 0x21641ad83531a5a 0x26fc1bb818d137e 0x8240c1439f89d2) (w 0x2664611824702fa 0x3f43c181b50976 0x1eac368870513fa 0xe5402c860f0f6a)) (q (w 0xdc44158403026e 0x248442c846b08ea 0x179c20f80ad0b8a 0x10141cf891f0922) (w 0x81c20e85d91252 0x2b5c48e84311216 0x60e1b28433100e 0x1eac14089fd1205))) (q (q (w 0x24ac2d5860f05c2 0x2945c983650306 0x107c2e287a701ce 0x247c24885e70b66) (w 0x17644948405073e 0x10c44858207083a 0x10cc45d8ad7123a 0x26641238a9e814b)) (q (w 0x1c144fe84370f06 0x1ed43d58ceb06ca 0x14941ca8391123e 0x19c1cf860f0a46) (w 0x81c05284050716 0x2b5c48e85c511d2 0x22ec593860b03de 0x179421884331216)))) (q (q (q (w 0xd0c1b087a68307 0x16fc20d80aa836b 0x9541b8843f0882 0xf9c3d3842d092e) (w 0x21641ad83531a5a 0x24aa055cb270c16 0x2ac48389290306 0x10c44858ad71176)) (q (w 0x11ac67541838866 0x2c9c0528067072a 0x242c30181ef1176 0xaa2104c4330862) (w 0xde41bb81b5139a 0xaa621984311216 0x824154818d0859 0x2b5c218890b0c06))) (q (q (w 0x1ef2104c43303de 0x6d405882c5080a 0x60c154839100c6 0x10cc0f78ad70412) (w 0x2cd417b8b408307 0x2d12104c92111d2 0xf3c1048acd082e 0x319c318873f065e)) (q (w 0x10cc49088e90c3e 0x115c013817f12e2 0x1c4412287ab13fa 0x1ddc3da87050922) (w 0x17ac2e2860f0f5a 0x318c5958924804f 0x278c031846b0046 0x11c45ef88590f4e)))))))) (q (q (q (q (q (q (q (w 0x27c421984311216 0x30f44944209854a 0x11c42358c630412 0x210a104c4311216) (w 0x33403542a985d6 0x24a423a882b060e 0x4448f85f5101e 0xa6416088bb124e)) (q (w 0x249c10b88d3049a 0x85c469406b8412 0xf3e0ea83e086c3 0x2d0436b810901b1) (w 0xba4598870302fe 0x2bfc38482a10c42 0x91403e89b307be 0x102415d80b510a2))) (q (q (w 0x31cc14c88d31176 0x24844748519049a 0x2ff44928011123e 0x247203ec5cb0ba6) (w 0x2b405e807d177e 0x36649385d3022e 0xc9c0038b311175 0x2bc05980fb0532)) (q (w 0xb0403e84090576 0x45c49088e90072 0xd3c2c2877d0e42 0x247c63988d30846) (w 0x2ff449285190022 0x2fc448e85c90ba6 0x242c49383cf01b2 0x24940bb820900d6)))) (q (q (q (w 0x82449385d317fa 0x1ae1048927049a 0x24a446985d91339 0x1f615582c50572) (w 0x71a01ac5c70069 0x69c23e40af8432 0xebc0fc40b386f6 0x3641af89be81b3)) (q (w 0x136466c891f17e2 0xddc40f41098aca 0xa2445d41f98762 0x1f408487bd0413) (w 0x249c40381098162 0xd4c10342a1842e 0xba6238846b18c6 0xa8617482a111a5))) (q (q (w 0x24940f781a9043d 0x292150c4710542 0x26643c48705186e 0x241c2c689290a7a) (w 0x180c1b28385070e 0x24740f7806300ce 0x1f405885e715ae 0x63203ec06b100e)) (q (w 0x180c235842d1756 0x6d2052c1ef08e2 0x2734052838500fa 0x22c11c8ad7123e) (w 0x249c031892517ae 0xd4c10f407d842e 0x4240da408b88e2 0xa84031807d0116))))) (q (q (q (q (w 0x1ac4038217124e 0x9141f5407d91a6 0x24a414c85cb1176 0x2ff40ed8749124a) (w 0x18342e9824d086a 0x2c40a484271242 0x1ac403807d0572 0x22c20289268117)) (q (w 0x2b5c0558182814b 0x247a084c06b100e 0x1a40e281f90bce 0xdc05a87e90f5a) (w 0x4f42e388590a32 0x1ef445d8109124a 0x1f415c80b1014a 0x22c493806b100e))) (q (q (w 0x22e5e6835e80fb 0x1f44948c3d05bd 0x111c086407d85d2 0x8400f86d9023a) (w 0x26c0cc805f0002 0x1acc38d827b01fa 0x1af436b896f0d9e 0xfac37d870313da)) (q (w 0x35412283df05c6 0x52445d88511412 0x93463988d30532 0x17cc49082c50b96) (w 0x2ff44928011123e 0x24a2010c0b10ba6 0xb04485802103aa 0x1f44858431124e)))) (q (q (q (w 0x20aa010c06b100e 0x234a035c2cf025a 0x32cc577407d84a2 0x1ed43d587111306) (w 0x319460b409b85fa 0x33404d860f0b26 0x170c3aa409b85fa 0x20ac1678c3d1252)) (q (w 0x10c448585ed0136 0x1364010892b0a7e 0x29605581b48137 0x1eac38889830749) (w 0x336441581c50f6a 0xd4c1ac82cf123a 0x249c2f28565040e 0x30c010892b0022))) (q (q (w 0xd7c4bd4109937e 0x24a42ec894b0792 0x1c443ea8abf0c3e 0x22ec00582fd1832) (w 0x234c2b28897124e 0x318c19c882b137e 0x38420183f9059e 0x8449589bf06ee)) (q (w 0x234c2b28897124e 0x244c4e0400b80fa 0x23a421b846d1056 0x1eac4c1849103da) (w 0x7143d68971065e 0x247430f891f139a 0x8449585e515ae 0xfe40758bfa81c3)))))) (q (q (q (q (q (w 0x182c42c8c6306e2 0x225c19c892681d7 0xd94013412d8aca 0xd4c2018929071a) (w 0x24ac0f7891d187a 0x24aa013cad70042 0x1632035c02100d6 0x1ac494894b07c6)) (q (w 0x8e40f78c6307f2 0x273409688bb004e 0x249c005891f15ae 0x1f44698565112e) (w 0xaac2448b04827b 0xd3c323864b0a2e 0x17644a589070c56 0x1ac49441838b9a))) (q (q (w 0x22ec013813d0306 0x2c48f89cd025a 0x2b5c44b891d124e 0x2e03e88d30aca) (w 0xe2a013c2cf0251 0x201c48e8cd90a32 0xddc071802308b2 0x2494010892b137e)) (q (w 0x24ac01388bb08a2 0x171c1d189250042 0x71421288ba804f 0xd6448e8cd90156) (w 0x17940138929120e 0x9e1d180211256 0x9c035c217124d 0x9e005807d11a6)))) (q (q (q (w 0x14fc0118377123d 0x14641c58383100e 0x24ac56b891d19b2 0x1ac011c9250042) (w 0x2ac63d88aa8253 0x1c444c183a51176 0x336430787b50f56 0x8449585e50b8e)) (q (w 0x20ac1ec8ad70186 0x3b2096c47317f6 0x247c45d84d90752 0x249c09686070c16) (w 0x30f4631837106c2 0x249401381291252 0x8449588590016 0x1aa005c07d11a6))) (q (q (w 0x234c005890b0862 0x260c12786b68017 0xdc457c40278bda 0x132a035c85918c6) (w 0x17f42168365198e 0x18ac4ec834880fb 0x7bc483806b069e 0x27342e288ef0556)) (q (w 0x26c4928ad7123a 0x8449585e505da 0x30f4005830b066e 0xb0449384311216) (w 0x2b5c052409b8966 0xfcc1a240a5964e 0xaac03583f90c56 0x20ac33584e91676))))) (q (q (q (q (w 0x42416780c3124a 0x30f404d891f137e 0x22ec19b80211256 0x249c218890b014a) (w 0x1ae005830b0582 0xd044e680b30425 0x23bc29e84d315ae 0x187c2e182bf0f1e)) (q (w 0x201c185806b1252 0x22ec17683430bca 0x249c218890b014a 0x2c010892b0582) (w 0x31a4522406b854a 0x303438c80f71306 0x24ac17685f1064e 0x1ac122800b0042))) (q (q (w 0x312c3a484348137 0x24a443a892506e6 0x109c490809b0576 0x91400580211256) (w 0x249c008891f00d6 0x21d45d289248137 0x27b43ea83df1252 0x3ec4be87090e22)) (q (w 0x4448f809b01f2 0x24ac17685f1124e 0x26e035800b0042 0x1c9c4948c3d059d) (w 0x8449580f9060e 0x3b604d806b0016 0x134c29e80b31399 0x183c32d8ad70f4e)))) (q (q (q (w 0x1eac3ea8d1117be 0x8dc5998711100e 0xb3c41580cd1356 0x24ac17685f1187a) (w 0x1ac2e3800b0042 0x23ba084c0ed0136 0x42449482bb080a 0xbb404d85c701da)) (q (w 0x1ac010892b0be2 0x6a4075409b8016 0x10141cf80e103de 0x26c45d806b0046) (w 0x249c04d84c28047 0x241a011c9290046 0x26c45d8ad70156 0x38614c89268137))) (q (q (w 0x382011c09b0045 0x8c04dc90b0862 0x10c4605892681c3 0x64a075c0231216) (w 0x1540e3809703ea 0x103c5b7823b009e 0xaac458404f8012 0x24a41868683064e)) (q (w 0xbb42e985ef0346 0x33244b7871901aa 0x3ac48e8429124a 0x24ac00580e11176) (w 0x249c008891f0042 0x1ac011890b0862 0x2b9c68887a680ab 0x103c11d804f1252))))))) (q (q (q (q (q (q (w 0x3ec17f830b07be 0x9344928055026a 0x27b4075891d0852 0x38445d8cc90e12) (w 0x10c44938011123e 0x8449580231216 0x84a011c00b00d6 0x13e6008d110176)) (q (w 0x14e02986771175 0xb3a025c04b0859 0xaa02acd5906a6 0x11c025402b805e) (w 0x17f41c2842c808f 0x201c02789288097 0x247c2f682370676 0x24ac41582f30022))) (q (q (w 0x22ec00583070186 0x1546ac804b01c6 0x17f402387a70042 0xb0401185d30056) (w 0xd0c1a087a68057 0x6cc07b8c0c8097 0x24a202ac24505da 0xaec15c88071a22)) (q (w 0x1e9c03482ff00aa 0x24ac2f28023005e 0x12c2e3800b0042 0x24a2017c02b124e) (w 0x1ae00582bb120e 0x1ac02a806905fd 0x8c02585c7005e 0x24ac01589270bca)))) (q (q (q (w 0x23ea017c00b0042 0x273447782e10372 0xbfc0718255137e 0x1ac03380690f4e) (w 0x2942e38ad70156 0x8c005802f1176 0x24ac01589270bca 0xae01180630042)) (q (w 0xb02017c0690045 0x10c406a89270346 0xac48585ef05fe 0x2c010892b005e) (w 0x201c11b82c08097 0x18c03387a71a22 0x10c449382ff01aa 0x2c176804b1252))) (q (q (w 0xac48585ef0046 0x8601780211256 0x8445d802b0135 0x8e29f87408043) (w 0x2702017c2b30629 0x127a025c5ed153e 0x1ae2e5852502fa 0x172c16185251532)) (q (w 0x18a429686468137 0x8944c040a5866a 0x2ae561816d08d6 0x6400a800f0425) (w 0x101c298858a801f 0x9540608d34802b 0x1174233800e8033 0x119422d800e8177))))) (q (q (q (q (w 0x29400740e1954e 0x179c2f588be814b 0x1ae0358b4081c7 0x2712075c51f1229) (w 0x18043388cd503e2 0x8d400a40ed8a9e 0x13242dc827d052a 0x1d42a78601034a)) (q (w 0x11c400740158cfa 0x69c0e3410988d6 0x18c03381de8253 0x1d45118108825b) (w 0x1d611c867f0a9e 0x29633e84650149 0x1262eb85330091 0x4263398aa70529))) (q (q (w 0xd5209ec5991079 0x4c109416d987a 0xaa006c017001a 0x5e01880138866) (w 0x11ac4f189f106e1 0x40a015c00d17be 0x19d4055418381a2 0x9841af40ab801a)) (q (w 0xe3410880670712 0xd4c1bb89bf0722 0x69e1d8818d801a 0x143428489f70941) (w 0x17f4126823c836b 0x3720dcc8c71196 0x80c3fe40438086 0x337c2c082d081bb)))) (q (q (q (w 0xaac0eacb3d07f2 0x231c2e681b30726 0x1e54056886d13c6 0x2f7c0f783ef126a) (w 0x3744ae8ad712f6 0x5540edc5d9001a 0x7b60b6895c83bf 0x30c16941f183be)) (q (w 0x231c30e8d2905da 0xfbc3ca813313c6 0x1a740068ad717be 0x77c0f8865303eb) (w 0x77e2ec8481063e 0x27441b141f190ea 0x9142fa8219170a 0x250c01681c71076))) (q (q (w 0xa6412689ef0372 0x11c11f801102da 0x75c67842038bfa 0x212451c825903a2) (w 0xde424b839307b2 0x30f456b8299049a 0x17640278795008e 0x77c0f885fd0022)) (q (w 0x1d6c41b41d1801a 0x25740efcd3903af 0x31d20f8c81301ba 0x91415480cd0b22) (w 0x7b2103c0b10572 0x77e40981df03e2 0x7c649f84d507ed 0x31b20efc1d103bd)))))) (q (q (q (q (q (w 0x2b5c108c00f092e 0xd7c0608bfb187a 0x23142e681b2843f 0x8a412542259266) (w 0x2f3c10f42298572 0x442fe85cf1416 0x7460e881df046b 0x200a0efc0cd0b75)) (q (w 0x11c4235807b13a6 0x8f64ae8237965a 0x7444ad844b1026 0x93e18285108497) (w 0x6ec0db85631445 0x93a0cfc8fb033e 0x84a0dbc2ed0be2 0x231c59381bb821e))) (q (q (w 0x34ec41b8bdf036e 0x256c22588130496 0xaa4463424b83a2 0x10b44e98a9d015a) (w 0x11c4015846b1006 0x299c0a2895d0c06 0x25740ba893e828b 0x20dc57a8475137e)) (q (w 0x2b5c5ef8935028a 0x172c409824b12aa 0x7444ad844b0576 0xd4c1aa869a828b) (w 0x92e2fe824d1352 0x93e18f84811ab2 0xb8c110802503b1 0xcb413b8a2d07be)))) (q (q (q (w 0x1c8438887050a22 0x9612285cb0576 0x76612285f503bd 0x93e0e8824f0289) (w 0x11c11f80af0659 0x5544f6804d0e36 0xb446583df016e 0x2d3c0568299102e)) (q (w 0xe9c2fe8a0b179e 0x112c0a2824f0576 0x271c11987cc815f 0x2dc4f7804c84ab) (w 0x9542fe87ff1042 0x282c5e785d30532 0x2bc69d861f0576 0x71a057c1450896))) (q (q (w 0x2ccc2c186fb147a 0x11c11f80c30726 0x2dc4f1804d085a 0x17341228229102a) (w 0x2b452e89371192 0x2f3c55e8ad70532 0xe9c2b285fd1416 0x2bc114c00d02aa)) (q (w 0x2be0e88145049e 0x7020a2c46d001d 0x1ebc1aa41c188e6 0x19bc09986290cde) (w 0x50c48f41338c52 0x746018891c8287 0xa6429a81d91175 0x20ac4958921124a))))) (q (q (q (q (w 0x7ec0e08d09060e 0x22ac02941c18bfa 0x14fc0af851500fa 0x7444958921124a) (w 0x228c09981c10062 0x17f46ac8a0b179e 0x1d4c43a80110286 0x45c05786370732)) (q (w 0x4ce30f825480a7 0x30b414c892b1176 0xe9c15d85d3169e 0xc418f824a8287) (w 0x14c1f081431ab2 0x146c1934053815e 0x2b5c1a982108287 0x174c1af80c117f6))) (q (q (w 0x446ac8a0b179e 0x43408e40c18bfa 0x14e02980c0821b 0x14c0578031124d) (w 0x256c2e5818880a7 0x47618d835c815f 0xbcc16e859117d9 0x22e04584208313)) (q (w 0x22cc45689ef1045 0xa6410a85fd11c2 0x174c0608795009a 0x13643a8053179e) (w 0x27bc45982711045 0x237446b853f164e 0x13c10b85fd0022 0x7060268053046a)))) (q (q (q (w 0x7462f6853f052d 0x1f343bb82691369 0x356455e834f14e2 0x237446b869b0c3e) (w 0x194c008805311c2 0x13602681c1042e 0x1b6a025c9830095 0x70629082a703ca)) (q (w 0x11ac2388353001d 0x14c10b88e31ab2 0xf9c10f404d809a 0x17644bd841d179a) (w 0xb4a0f2c00d0c16 0x26c441b80c305fa 0x8fc16889ef07ca 0x231c4bd807b008e))) (q (q (w 0x16d416b85d907de 0x14c46f8ae90c3a 0x7ee1f788c6808f 0x151c4f6862703d1) (w 0xbf4138870905a6 0x231c1228c19019a 0x20dc4bd83ef015a 0x45c31b89490eb6)) (q (w 0x14c023868b12aa 0x11e56b89350b9a 0x30944f6811904c5 0x306406682fd0e12) (w 0x46605882450be2 0x4640f2c1e5118d 0x204c0a5875b106e 0x2b5c49a85cd008e))))))))) (q (q (q (q (q (q (q (q (w 0x2aa023c04d124e 0x237c023895d01ba 0x26fa023c04d00a6 0x5cc41b893f15ea) (w 0x231a08cc949115a 0x24d408c81e98512 0x14c46f8ad717be 0x25544ad844b1026)) (q (w 0x4660268927008e 0x2b7c4f8886d0351 0x200a108cbdf03de 0x1ec1a98bfb0226) (w 0x2c9c0738a9d053a 0x20dc45688c70c16 0x112c4098bdf0422 0x11c08c892712b6))) (q (q (w 0xbd44be40e7809a 0x33439a89df010e 0x1c1c0178728810f 0x25b43cf87970e0a) (w 0x95c04385410ae2 0x2b424885f50812 0x69c4e9893f03e2 0x11ac49a88030a32)) (q (w 0x914241847115ae 0x11d441b8289118e 0x252402988df12aa 0x111422485cb11fe) (w 0x2574493804712b6 0x204a029c04d01ce 0x11c4ad844b046e 0x39c4ae8053124e)))) (q (q (q (w 0x26bc4634047809a 0xc4023404d82ba 0x14e14c88b2808f 0x21e2ec808b137d) (w 0x1f1c12d851907ed 0x256c3c180e78e0a 0x249c4aa8245010e 0x75a043c1e91026)) (q (w 0x2572089c53f04e2 0x24fc4aa81130156 0x30da043c08703ca 0x2ae16280b101ce) (w 0x21c4ad895503d2 0xf42043c813124e 0x1baa073c5f50a86 0x1c9441b83d5020a))) (q (q (w 0x9a41de835108ea 0x1de43b58a07023e 0x1f1c3e087c50dba 0x6f44ae825b02fe) (w 0x2b5c49a82870a32 0x23fc4a48047127e 0x41616280b10296 0x25744aa8113127d)) (q (w 0x14f41384113976e 0x5dc41b805108fa 0x1d6c4df83b106ee 0x25742ec89550226) (w 0x14604381fb176e 0x44e56b82871269 0x46649f8955008e 0xec456f846d0319))))) (q (q (q (q (w 0x464456883702bb 0x20da08cc05112b6 0x5060a081bd88ea 0x1e6c14d82a31a79) (w 0x1da438889710602 0xfa4242876f0ece 0x30c056886d071e 0xecc4e9835313e2)) (q (w 0x200c21685190812 0x11c4015893517be 0x7c40a0846b15ae 0x180c4aa88ff008e) (w 0x256c043893f0bea 0x4644ae892700a2 0x11c40d3800e8057 0x4644ae802b08d6))) (q (q (w 0xbf401d402b83d2 0x914058814b1832 0x257201dc0cd0b9a 0x20dc01d80518ffa) (w 0x23fc4a48c3d0eb6 0x1ae201dcad7126a 0x3f400f8b4100de 0x65c0cc82f50202)) (q (w 0x300c08f8121019a 0x1b3c3598837163e 0x1bec381847512de 0xb14141878312ba) (w 0x9142fa803b12b6 0x52c47f8949008e 0x24fc0f488130162 0x17c401d401f924e)))) (q (q (q (w 0x204c4938289118e 0xac00f807512ba 0x1c1461b81e88077 0x256c16286ff0f8e) (w 0x7c03a895d0076 0xac49388130162 0xb442ab852e803f 0x1a2c00685d903de)) (q (w 0x8e400f82d7063e 0x284461b403b8056 0xb0c37740758b96 0x84401540878566) (w 0x22b411e4101803e 0x7c0158101106e 0x7e0f4803b12b6 0x5b42ec81f512b9))) (q (q (w 0x69c49f402b91be 0x11ac3e3800f004a 0x14644ae8c2708e2 0xac4ad82bb1686) (w 0x11c56b89350b9a 0x25540aa88ff1292 0xee493801f11be 0x5743ad810512b5)) (q (w 0xaec2e58b428203 0x34e408088368233 0x7e454d812c8203 0x2ac08288c706ee) (w 0x4044ae816d12b6 0x142055c00d12aa 0x21a40fc893f0322 0x1f1c4e98721039e)))))) (q (q (q (q (q (w 0x14645938c271146 0xec4ad88c70576 0x255405588130056 0x237c4a48047084e) (w 0x2b5c49a85cd003e 0x67a015c00d124e 0xc7414182e10486 0x2fec4ad869915be)) (q (w 0x3a40ae875b0c16 0x34e40d98837118e 0x24d42e6815512ba 0xae4493802b15ae) (w 0xee058801f11be 0x3f406880c50605 0x1bdc113808f00da 0xa7c0f386ef0d4e))) (q (q (w 0x2a3408f81210402 0x29cc38d86cb0d66 0x3744ad831d0126 0xae4058803b0ca6) (w 0x55447f8949008e 0x1594493801f11be 0x43c06d403b8056 0x231c41b860b164e)) (q (w 0x256c15d8b4317a2 0x2f7c11b895d03b6 0x11c015803b1026 0x173400f88df02aa) (w 0x7e4938ad7126a 0xb1405887eb186d 0xee006830e8057 0xb52028c00d06e1)))) (q (q (q (w 0x34188406d801a 0x20e0068082811f 0x156a049c00d05b1 0x344f140ab801a) (w 0x36e00680ec818b 0x5206ec00d03f1 0x334015400d801a 0x7e018801e802b)) (q (w 0x132a074c2170d35 0x1f41b280c306fa 0x14fc2fe82ed0cee 0x8cc07a8cb080fb) (w 0x17c408c82ed00ea 0x3b615d82450c3e 0x15aa07ac2fd18a9 0x238c46b853f04e2))) (q (q (w 0x235a080c011042e 0x2af2082c011042e 0x1eea074c24d01d2 0x187c248875d004e) (w 0x9c66788d4804f 0x172c10b88e30d36 0x9142fe81050c72 0x85c02940278202)) (q (w 0x3d2013c031004e 0x20bc029c0c307d2 0x18c4f7842d0726 0x229c0278d11018a) (w 0x173c12685fd0022 0x24b42e6886b1016 0x250c0aa82ed15ae 0x11c00f80270022))))) (q (q (q (q (w 0x9c43ef882c81eb 0x14fc03e8c3d15ae 0xc64060407d803e 0x13a060c5fd13de) (w 0x20ec10388170406 0x7c01381550182 0x9c07a807d008e 0x3a40108047003e)) (q (w 0xab4147407d803e 0x299c31a86c110e2 0x22f4410815f05e6 0x109c2508ad70182) (w 0x4414c88bf0a7e 0x7c14c81b91176 0x7c013807d01d2 0x1a425f4027808e))) (q (q (w 0x9a060c34f00fb 0x14c41a40278062 0x18c4f7842d0726 0xae4408804f06f2) (w 0x17f456b8c1f044a 0x255c139801f049a 0x11c02281550232 0x13e013892512b2)) (q (w 0x9c02782991189 0x96a013c031003e 0x1072027c783135a 0x11842e982170496) (w 0x7c1268027101e 0x238c4568822804f 0x3b44a04053842e 0x22ea074c943117e)))) (q (q (q (w 0xa6449583e101da 0xe9c2e98875185a 0x4060b8891e81eb 0x2f7c10989f116a9) (w 0x14c14189ef1002 0x17f414c88b3048a 0x225c47184270786 0x14e00f80270aca)) (q (w 0x225c029803111a5 0x14e00f80270aca 0x3562082c8750451 0x11b433180510782) (w 0x16fc07e80c3085a 0x98c002824300b6 0x5fc0be87050696 0x6d445e8a130f8e))) (q (q (w 0x17b430f8a3b161e 0x80410c875901da 0x1b2c3e68511065a 0x159421383010e36) (w 0x125c19f815509fe 0x21d456980e915ae 0x172c00885d30532 0x307c2fe81050576)) (q (w 0x4640ec883a80a3 0x34ec41040ed8576 0x14408280ed1196 0x4414c85d301d2) (w 0x592028c15510ea 0x14407a40e980fa 0x7c013804700a6 0x9c00f84ff169e))))))) (q (q (q (q (q (q (w 0x1e0c4d68af2803f 0xee44b64027858a 0x11e22a83c5077e 0x245c4ad804d0261) (w 0x10ea028c8df003e 0x7044ef4053803e 0x9fc3e38705005e 0x7fc4c740ed8b96)) (q (w 0x2c416280ed0efe 0x146429f861f0eae 0xedc4b640ed89aa 0x23fc07640f58772) (w 0x135424880f51292 0x172c4ae853f0a32 0x187c1b3826c81db 0x1ddc649873e820b))) (q (q (w 0x10e458b81750f9a 0x1464248810501da 0x245c3d88ad7126a 0x257430f85cb003e) (w 0x187c05381e881db 0x20da082c9350a32 0x7a408cc8ad194e 0x252447f87570766)) (q (w 0xa2a08fc92712ba 0xbdc38289710c5e 0xb4c3ea87cd05f6 0x47c1cb85451382) (w 0x41414488c701aa 0x1ec44a48ad7126a 0x257430f801f122e 0x255402888df00a6)))) (q (q (q (w 0x274c66b807a820b 0xa24463811906a6 0x10dc223828d1026 0x3b449f83b1020a) (w 0x14446f8053124e 0x113a076c95512ba 0xefc07a41058de2 0xae40588d0481eb)) (q (w 0x11c39a810502a2 0x1d0a023c5cd01ea 0x54c1fa811b0e56 0x185c2bb8185064a) (w 0x2acc62c82f1043a 0x1cfc079879b048e 0x1f3c3e8836b0e42 0x2c5c13687d50f9a))) (q (q (w 0x62c02386250872 0x173424880f502be 0x1d4c22740478a7e 0x189c3e8884f085e) (w 0xd9c189826d0f0a 0x57c07a80470736 0x2b5c49a85cd0922 0x1cc49f81f10a7e)) (q (w 0x1ec44a488ff12b6 0x11e4ae801f122e 0x3d62178833124d 0x1f1c39081cf0fe2) (w 0x20dc56b893515e6 0x245c4ae82bb0dfa 0xc7c31b8697003e 0x11e4aa80ed008e))))) (q (q (q (q (w 0x88c3cc85530cb9 0x14fc0af849102a6 0x2dec651887081db 0x329c41b831705e6) (w 0x27f418989de820b 0xca438c82f105ce 0x132a08dc153039e 0x874079819b06d6)) (q (w 0x2e944388a930f9e 0x1ba43a1851507ea 0x14fc39c86ed0e6a 0x10ac07b8262823f) (w 0x1ab42d285a30e0a 0xc4c1ce826d0f12 0x23fc08d811f06ce 0x17340f887b11292))) (q (q (w 0x10a4217853f02be 0x24fc56b893512ba 0x3de00f891700e6 0x329c41b874f174d) (w 0x1cc49f80f70766 0x245c217802112ba 0xf2c68e40f7803e 0x14d428b873512ca)) (q (w 0x252447f815301da 0xab456b89350f62 0x3b600f891712ba 0x1b0441b8061194d) (w 0x3b43f8811f06ce 0x24d40af894911fe 0xae4409853f15ae 0xe400f891712ba)))) (q (q (q (w 0x3b41d9810481db 0xae440981770072 0x10a401080f7055a 0x2b5c49a815f085e) (w 0x14fc0f885d91292 0x245c4ad8073127e 0x1444ae8955003e 0x31641788c9881db)) (q (w 0x9744c684a281ef 0x1cfc1b5824701ee 0x12440af826d1566 0x3cc56b89350b9a) (w 0x1f343e787210eee 0x104c58b818b0faa 0x14fc02880ed0c4a 0x256c039893f03e2))) (q (q (w 0x1ec44ae89551292 0x462076c01f122e 0x10bc056892713a6 0x187c00f891700ea) (w 0x6fa079c95d03d2 0x7a41618c190a9a 0x1eec388898301e6 0x2b5c49a8a7f0f8e)) (q (w 0x7c48b87b111fe 0x2554023895d0c3e 0x46449340f781da 0x245c14488c7085e) (w 0xecc076895d003e 0x237a07bc8df01ee 0x32408340f381e6 0xe41b7842b019e)))))) (q (q (q (q (q (w 0x49439786d700f6 0x3fc0b080870de6 0x10f4217800b02ae 0x29fc3dd86511306) (w 0x187c4a48ad7126a 0x245c209839b11be 0xb0c15982ab003e 0x3dc07982c51026)) (q (w 0x11c00f89170f62 0x44c4aa895d01da 0x25544ae804701da 0x7c07a89168017) (w 0x20dc39081cf0fe2 0x28ec34b89870f8e 0x172c005831f0576 0x257402380ed0c6e))) (q (q (w 0x2e4aa801f122e 0xac02c83b10729 0xd4c09a81611026 0x7c48b80d501c2) (w 0x116c65e828d0d02 0x2c4638053124e 0x24fc039895b11be 0x237a023c01f122e)) (q (w 0x11e02380878512 0x25bc09c80a300d5 0x1bec380870305ea 0xac3c189b300ba) (w 0x95c40987f1058a 0x267c0b08163015a 0x1a0407083bb026a 0x24d4248842f124e)))) (q (q (q (w 0x252447f8ad703e2 0x91425988df12aa 0x11c02885cb01aa 0x11e005801f122e) (w 0x11e0238087118d 0xaec4288469106d 0x19cc0a6405192b6 0x231c028806b8c52)) (q (w 0x7c023800b122e 0x25ea028c053124e 0x9ac0248aad0246 0x27fc45b803b197a) (w 0x1cc2ec86290ce6 0x11c18f801f122e 0x1443028053124e 0x1ad419640498016))) (q (q (w 0x3bc019893a810f 0x6944528393038e 0xdac02f40338762 0x124457f84bb02fe) (w 0xcc49f8a0f03e2 0x1bbc35d86e91482 0xb8417782190442 0x2c4c193832d01fa)) (q (w 0x11a441b8317019e 0x1c6c3658781081a 0xdc05a87f110d2 0xeec49a80ad0a32) (w 0x256c2e582bb15ae 0x252402882730092 0x11c0058955122e 0x2e0298927003e))))) (q (q (q (q (w 0x267c005869513a9 0x4ac46f8053124e 0x71c0d883928067 0x4dc463801500b2) (w 0x14ec0e681f70512 0xcc41b823106a6 0x204c56b804d12b6 0x8e42c68bc11496)) (q (w 0x14c49386950816 0x7c00581ef11be 0x257446181e8802b 0xcc41b80150156) (w 0x204c16280b10b96 0x7c48b800b1496 0x14c493804d12b6 0x173416e401591be))) (q (q (w 0x329c49a895d106e 0xae461e8ad7197a 0x249c40980b1002a 0xda4215403380a6) (w 0x148c22380d313be 0x1c7c2ca822b1a06 0x27b405a83010ca2 0xae436586c90d9e)) (q (w 0x13a449f40478162 0x111c28b8589153e 0x2e5429e8219089a 0x27045468a3b0416) (w 0x1c144c1871b0f8e 0x102c47f86fb13da 0x2b5c49a8053124e 0x7c48b87b10016)))) (q (q (q (w 0x25741ee82e70c3e 0xc84019895b0b96 0x204c05880150572 0x10ac3a58a8c8093) (w 0x3f402d803f044e 0x340c35380d30dee 0x11c02485950e26 0x1ec41ee82f105ce)) (q (w 0x15944a488ff12ba 0x2c400a82b90642 0xcc4ad85cb1026 0x7c48b8ad7126a) (w 0x7bc03e40338016 0x32f40b28353007f 0xcc33e80e108d2 0xc7c0058053124e))) (q (q (w 0x152c10d4033802a 0x1a8c00386ef0a2a 0xeac07e800780ba 0x2ac43ea87cd0da2) (w 0xadc156864b0c3a 0xe406782dd0556 0x1fc43ec895d106e 0x32c65e8ca70426)) (q (w 0x1a2461e8bdf0f2a 0x17342488053124e 0x24fc5078ad7126a 0x23fc4ad80730bb2) (w 0x2c00f89171292 0x272023c033002a 0x2404653835303de 0x231c5ef810f08ba)))))))) (q (q (q (q (w 0x2c15d85cb0366 0x18dc00a80af12ba 0x14c4938033008e 0x1365ef81ba8093) (w 0x329c030807b13a5 0x2bc02481530fe2 0x11c31b8033002a 0x335a023c053124e)) (q (w 0xd4c4e9807b03de 0x249c2058047197a 0x2e019800b00a6 0x1a019c3750109) (w 0x15444ad400780b6 0x274c653883712f6 0x245c4ae8053124e 0x2c0568015003e))) (q (q (w 0x14c1da8926802b 0x2e00580ad002a 0x9e200ac68101c1 0x2fc2023caf313c2) (w 0x12b405083d700fe 0x146448684f906b2 0x22e4122804f0a2e 0x7c00e89190022)) (q (w 0xa6400540498016 0x7c48a8049009f 0x1462e7818e8093 0x2012024c42f0091) (w 0x84024801f085e 0x2c00f80c68093 0x98c1d086fa80a7 0x14202dc2450b96)))) (q (q (q (w 0x12041f08685049a 0x17e02480518016 0x238c16280b100b5 0x4446b85d31972) (w 0x2c12682171166 0x17c024804f008a 0x22e4032891a809f 0x250a02dc01f041a)) (q (w 0x24e2032c8bf12fe 0xaa03dc8bd013e 0xb8c22b89510822 0x524122809f01aa) (w 0x8c1b5800480fb 0x1f446088cb0ff2 0x1c243c083270c2e 0xdc05a817f0e36))) (q (q (w 0x135428c8aff0812 0x19456b807b0922 0x172c31b80b10292 0x331419f831f058a) (w 0x442e98cb900b6 0x17c005824d0092 0x25fc4ac4005809e 0x1446285d31972)) (q (w 0x934027805f0092 0x1600582990016 0x205a011c2170015 0xa6465c87ff013e) (w 0x4440585d3049a 0x17c01188010016 0x1600288110092 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,131951865298997),(3,172881056756032506483202589107991928250377),(5,16643981365),(6,9408924972110761615446),(7,14631420108),(8,2040039),(9,15034146937),(10,140202833617056),(11,1761401),(12,824257148569550901),(13,76473450434696399421382742),(14,139104932773974),(15,14429388853),(16,1835104),(17,12952993845),(18,589389830986674317663465021281771559755808),(19,38388006967745190472073245),(21,37780961243513644143263752),(22,17047003262),(23,11363757363134139375636),(24,1843415),(25,7637699731475139723399),(26,309521584181288437595578474516),(27,309520072839564478126647050257),(29,140200551833772),(31,132506252247185),(32,139104396026081),(33,487330542497219261398660118514996592435218),(34,16107044928),(35,2576175538829464428093154028568598),(37,8376949640860850669282137370738732),(38,100615985537158),(40,1080987613949526069),(41,65976469553205),(42,314472437570102613450466697248),(48,923325345322639495),(49,1122439),(51,1122437),(52,1187977),(53,140204713050337),(54,1148557009576845505),(56,1148535560240545856),(57,139103723774005),(58,37783433282875301598502932),(59,130302598029444),(61,5152296594996175408535400117444661),(65,1153060609606402205),(67,279807093712908628154850344992),(68,131402243891334),(69,134150888808501),(71,9408979015306290061469),(72,14020088509751603200051),(73,1153060609002422324),(74,132506252222623),(77,37783433336941040000999469),(79,38388006967746290789048373),(82,9408979020803848486964),(83,4612235516959246426141),(84,9445881515600766017681),(85,1148550411634614465),(89,130857454854279),(90,15385147566805177770004),(92,10000425012),(93,15101165727),(94,10537312308),(95,10000310324),(96,127558449504325),(98,118210855846020),(104,1787965339640979460),(107,1139534415145738326),(108,15504023685),(109,77078356151944722721333431),(110,127008022913160),(111,824246153117728854),(112,140754602959008),(113,126456051998839),(115,3991987216445864941503620972782266136431878188),(116,70125999455292752317890716),(117,8855464093751490453590),(120,117659959279767),(128,1035946118641090590),(129,11437526291494960676886),(132,1148557008301195350),(134,386607625934602947442883108186377607593996),(136,11363716802699946532884),(138,38387896309778955611930655),(142,76773873955544700342730805),(147,846764701547470995),(148,8560329678483184746631),(153,73749161032472793459384373),(157,38387859353240412939870237),(158,37783322710517592034361373),(161,38387896309778955746377760),(162,118211326083231),(167,38388006967746293205024828),(179,37783285587324972227100694),(180,224307217989731),(181,216060880781411),(183,1148557009375518910),(185,314474553079791145836574335029),(187,134150955778161),(188,7748194942846118547145597597253679),(192,1315079681447600132),(193,983018087408021405684189151236),(195,279807698323392388059114111008),(196,38385793119739175386734612),(198,8560329701576352047157),(201,1026915284114505781),(206,767611684758568444479169282054),(208,11745419399),(209,314474553264073912597447180310),(210,15503646887),(212,132506722082952),(213,14362271799),(214,85771571175457),(215,1013416031312355440),(217,314471831225602389870454767636),(218,1720444883825246273),(219,4686035998006323896373),(222,1148554258850709534),(225,767611684758568444479169257478),(226,1693419988264484965),(227,1044931881714614408),(228,35062058781549237465686049),(229,1806001728584532012),(231,1441214007528095761),(232,314473646385435442613838282814),(233,38387859407305049750503455),(234,76473708774696669494607992),(236,31132238202052501259419679),(238,72240992360238507778736264),(239,35665710025607360463241247),(241,7646782895130054720405976321114141),(245,11363685274753373151252),(246,9335169525960445771896),(247,1974505),(248,1117019159479066729),(249,1720444884227727407),(254,2535593386949125638319018499899414),(258,1148550411634614448),(259,2398324456700952961053),(260,123158255108150),(262,963856087936049173),(263,11437526295343385714695),(265,9798992004),(267,2040001),(277,11807303351597028188189),(278,16174686383),(279,123707272642614),(281,15385683504506348167221),(285,16174686353),(288,279808000370424893023302664236),(294,2040041),(296,1581108),(297,348491185552484619823908299273798363037749),(303,1387141674136010772),(306,38385793119740276307656724),(307,8855400995527280353366),(308,13134644792563942072388),(311,11074183220),(314,15237582629110666403887),(322,1499188),(324,1581239),(328,309521584181288422752305537053),(329,11363739320697814949917),(330,140202833707094),(332,2039991),(333,11437512783995016241174),(338,1286196),(340,287221736372633977464543240212),(346,126035128867289459990233148),(352,2039860),(355,11806488200064608370720),(356,8301899612812734611484),(357,93091752515155400356765716),(358,122408351476000664844861506),(360,77380587624864426046750840),(365,138555177050236),(366,38387674710156541597835284),(380,4686036011203685056615),(388,123159664599136),(395,1116979577060073505),(400,1116978477548445729),(401,117658214146076),(405,68009751991578509574258824),(408,1720444884026351671),(409,139652406165625),(411,2007092),(414,9408979024651467292724),(415,1491011),(416,1204276),(417,1089588),(419,16979828788),(421,63473212966842433723160133025906655248),(422,138552827412601),(427,126458199482487),(438,1468220762757849094),(446,13245334262553636167702),(447,76170222760986037715804246),(448,1035945575865442438),(449,572025880273862760),(453,38388007003777839204311069),(467,16712081641),(470,67128407373934418065678654287443755030),(472,1908967),(477,140203840512148),(483,138554371768461),(495,11363757335096324431892),(496,138555176222816),(510,77078319244940828349309135),(511,13208422760010325221414),(516,4612194981816908029997),(524,1876173),(545,115465919361877773749215310),(553,1044962122311065735),(574,1071984270166769830),(581,9335178535359395365025),(610,126458199482470),(645,11363739315200122454036),(649,32040297616812779986280454),(650,14905541226988472623148),(659,11363757365882650009629),(668,126035128889807458127020068),(673,108203030288100962167349295),(682,1144046262788145329),(688,1144046262788145326),(701,73753035326197800407015537),(717,37783396461468940560269372),(718,633901471333153050184327495877),(725,572025880273813566),(746,7896071240446439505981),(776,108505778346419773397311553),(785,14020088509751603241019),(792,113945944534689999508381741),(813,210015244632126),(814,4685968426419525910560),(848,1396185707164516383),(849,1787965337157812228),(851,1751958533056086060),(852,3318039),(857,3514653),(864,38387564200851426310103071),(866,1769972931565568044),(871,3514649),(872,3547417),(880,3547423),(882,3186983),(884,3252519),(887,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(894,4686035992508765798431),(898,3547445),(904,3547447),(905,11363649248705133256724),(912,3547457),(920,3318087),(923,1787978535861379090),(925,1801489334743490578),(926,1288065231247106062),(930,130568490055422470280331314),(931,3285353),(955,3416421),(957,125358687854692),(959,38388006967746293205008422),(961,1387177408264028189),(970,16375849107),(974,4686036011203080978492),(988,299617157098853693286259228704),(990,4464580473187998277652),(991,314473344264642967556124311583),(1005,1441221704109490207),(1014,299617157098894247123717963793),(1019,1148557009308385505),(1020,5152356030023180206816579912515638),(1031,140204713124072),(1054,37783433390982034291671069),(1062,11806488226453558583313),(1064,3210026235790281318431),(1065,299617156655956188533887336477),(1067,314473344264642967556929617951),(1071,1044949476651892871),(1073,114861087508177387602190381),(1075,8560253110688288637014),(1076,136348636741648),(1078,1116972981131706488),(1100,131956429471856),(1102,140202833707143),(1110,572025875844210719),(1114,1044962121035686024),(1121,314471832037259129113675030548),(1142,1085495068646211720),(1143,299617157098853693286393544736),(1145,11363649242107861958661),(1201,11806208974138932191261),(1203,1720444885033467966),(1204,1720444885032951839),(1207,3383607),(1208,3416445),(1213,2072724),(1217,3383679),(1227,140754468921580),(1232,309521886338974364513270726688),(1235,314474552489432272435614580767),(1236,140754200477928),(1241,35062058781549237465686036),(1249,1999053),(1257,1679508),(1258,140753663434912),(1259,127558718603428),(1261,38388006967746293205024816),(1267,314473646274736963220564008998),(1268,1085494518889906311),(1270,3416373),(1272,13758603411),(1278,3383655),(1279,140204712927420),(1280,1144045712428294318),(1287,136354877857879),(1300,633901471333153050184327495884),(1306,11437553318590417379366),(1316,37783433354935644281241632),(1317,132506252222621),(1321,1441249191900200992),(1340,9224480056518695641235),(1350,1441220604597764125),(1357,118210789040275),(1363,140752589529248),(1373,1085494518890414216),(1382,1396180759832092691),(1386,136353804632183),(1387,229),(1406,1396146124343336982),(1407,37783101291044111051563044),(1430,9408956502805039865976),(1433,1860056469454905366),(1440,421967749342159459622661963987299036446724),(1444,13245293703768039637030),(1445,9076883579334148350118),(1454,20771581045703949374912865425217019933),(1470,1148554810553671912),(1471,314471831225602389870454898708),(1475,2535563673064669834444415701450756),(1476,136352327540800),(1486,1153060609606951141),(1490,1720444884228038718),(1491,14093884491596093202463),(1500,140204713017569),(1504,9445818463007429894320),(1513,864791189852258327),(1514,136903559659574),(1516,38388006706498477456834582),(1519,1286277),(1520,7261830582517546880698291272990726),(1535,2474746160557239841457292339200020),(1536,16980582548),(1541,2040037),(1544,1720444885033033783),(1548,1396185707164639263),(1551,2039829),(1552,1080994217999245484),(1555,14020088505352482988085),(1559,132506654990502),(1562,38388006967746293205090369),(1566,2072781),(1569,11363739317949035880468),(1571,1441187618913443871),(1579,2072597),(1584,32039153918684608174850087),(1586,11474446838078146199614),(1619,1117016416337518712),(1623,8855464081656862548032),(1628,1148554810553598177),(1630,1148554259522486392),(1631,8523220018653901873302),(1632,1153054010859167904),(1634,126456051982423),(1636,11437553330685716389941),(1643,127557309071495),(1649,1860056472676524094),(1654,15369216147),(1655,1013422078559510582),(1668,1139547611433074913),(1669,117660630065216),(1671,105563720646689),(1672,16979828883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8200ec01d1231 0x10bc00e4049885e 0x144010800b003e 0x1460248052809f) (w 0x16e03380630425 0x18400783fb10bd 0x9a42a18b8680bf 0x1f1c3118c2702fe)) (q (w 0x2bfc204877d0f12 0x9424884d50a32 0x244448788b9121a 0x172c0058011003e) (w 0x10bc19f81550576 0x14400582991816 0x7c44c8021009e 0x1a402f8176804b))) (q (q (w 0x2c12685d3000a 0x20a468781d880bf 0x246c33c84690152 0x4400f890f013e) (w 0xaec00280250016 0xb9c6304005809e 0x5cc471406185e2 0x22cc46a88d711b2)) (q (w 0x11c4a140658022 0xfb41664047925a 0x21c52483ad07e2 0x1f615d81530446) (w 0x1f43f9845d00bd 0x20ec26a85190812 0x11c04f807b12a2 0x6ac00280d510a2)))) (q (q (q (w 0xaec19f8011048a 0x174c1268cb900ca 0xa6400f8c0b042e 0x16027800b004a) (w 0x53c3bf840900c1 0x230445e88cb0ff2 0x19415d8005117e 0xa6460582171972)) (q (w 0x13c31b8011049a 0x1600580250ba6 0x35417681c90345 0xa6465c88c512b2) (w 0x17cc2e985cb049a 0x11415d8011127a 0x17e22e800e808f 0x9400280471229))) (q (q (w 0x16027800b003e 0x2c00e81b717a9 0x22e2012c01f00a6 0x1a3c4d485ff0266) (w 0xe9c2e980251216 0x2c00e82bb000a 0x246a012c01f00a6 0x141d3802516fa)) (q (w 0x7e005801f0ba6 0x2382012ccc10175 0x208a023c6830d22 0x2b42e688c30176) (w 0x238c61e82ab11aa 0x192c5ce84211166 0xa6410b880f0b6a 0x14416d85d31352))))) (q (q (q (q (w 0x141d3801f008e 0xb2401240478016 0x1bc08640259046 0x1743518b410da6) (w 0xb1405881470056 0x1c0c35986fb12de 0x2752015c2450f06 0x66401587e302b6)) (q (w 0x104c20a896f04f6 0x1bec41182f705f6 0x1e0c46189b317fe 0x23342e580b1058a) (w 0x91430f85f311b2 0xbf46328c188057 0x124429e802b004a 0x2b5c4e188d51452))) (q (q (w 0x2f4c459861f0816 0x17cc65c85ff11c6 0x8c46b85d31352 0x11c31b80510d1e) (w 0x141d3801f0022 0x64c0e340238016 0x84c0e6822d0342 0x2f7c688808300b6)) (q (w 0x12400f402595ae 0x11e4cb89a88057 0xaec66482330e11 0x99405d883a809f) (w 0xaac4ea8851026a 0x3004325852d015a 0x174c011801f008e 0xb6c68485b5101e)))) (q (q (q (w 0xac0058005074e 0x71c1168a0080a3 0x1e540d640538726 0x164034805b01fa) (w 0x1b3c13d819500a6 0xf7c37d870312de 0x102c4e18a29183e 0x16dc027802d13ae)) (q (w 0xe9c2e989a916fa 0x446628023000a 0x354122802b0016 0xb60288637003e) (w 0x33bc09a81891041 0x14b405682ab13aa 0x8c0238c010c96 0x2df446589a90b6a))) (q (q (w 0x1400583a70ba6 0x20844e18cee808f 0x11c1f082bb0dfa 0x232c011801f0902) (w 0x2c1d385d316fa 0xa64015802d000a 0x1a3c02440238016 0x7c002800b0046)) (q (w 0xe3466b8380800b 0x1bbc28981828017 0x7e139833f000a 0x2342011c20f0a25) (w 0x318425c402b81ae 0xac48c402d896e 0x171c04882628057 0x5e40164047800a)))))) (q (q (q (q (q (w 0x14fc2f385a50b4e 0x1460938212809f 0x22e2029c0711235 0x5c4874059802e) (w 0x18600b891880bb 0x19639b839b0885 0x2342037c0171051 0x5c4854071802e)) (q (w 0x1f600b891080f7 0x11a03fc01711c9 0x442023c2c303d6 0x183a041c0050b8e) (w 0x21600285c70c62 0x98a043c4910135 0x142e382470562 0x26e015890a8123))) (q (q (w 0x1417680231469 0x27600b890c8047 0x27e06c8ced0425 0x10cc01080310135) (w 0xc426240a1800a 0x69403481c68147 0xc445c87e70762 0x73c12f821902f6)) (q (w 0x10cc01082b910a6 0x183c3da87050e42 0x1582054c0050b8e 0x2cc01985bd197e) (w 0x694229806301ca 0x20a445c83b1009a 0xce0108031100a 0x159401981490151)))) (q (q (q (w 0x142f286530866 0x1f9c1d8857a8067 0x842ec8031100a 0xcc0e9813b0446) (w 0xce00284330b8e 0xca026c0311231 0x1c1438880830046 0x171c2f2860f0f6a)) (q (w 0x260c0f98c57000a 0x171c2f2860f0f56 0xccc48d4023800a 0x134011806b0153) (w 0x10cc01080a10146 0x2452011c0050aca 0xc401040af802e 0x32600b8004818f))) (q (q (w 0x9408e808b04a5 0x3c315845d0916 0x27540d286091696 0x1a242ec8c3d0036) (w 0x194c064891503de 0xc7c00284330042 0x5c006801a804b 0x13401280a9015e)) (q (w 0x10cc01080a10146 0x1403e80050046 0x2a6c02d80dc8047 0xcfc47888e506ee) (w 0x11b40c6800e804b 0x114c04f404d88e6 0x10cc002408b892a 0x2b5c55d80ea8147))))) (q (q (q (q (w 0x1e54109805b06f6 0x20a2065c5d917be 0x2d2c007818908ba 0x24540d28609187a) (w 0x243402a84db1172 0x83456b82b90292 0x26c48580cb0646 0x142e385e50146)) (q (w 0x2464487802309a6 0x1b403840cf8192 0x84a036c91b0bb2 0x125406c845314f2) (w 0x36c48a84db013a 0x1764314860109a6 0x83415440d39236 0x32c09a82ab00de))) (q (q (w 0x8408489ff08d2 0x1b406980590866 0x243c48c80cf1236 0x142e380230192) (w 0x1b61d8808a8047 0x8e00284310045 0x171c02a80fb16fd 0x1ba02ac0050bd6)) (q (w 0x424234813503be 0x245411080551236 0x84050801b056e 0x9cc12285eb0866) (w 0x32426280730046 0xa244684055800a 0x2d2c02f408b9172 0x2862198021187a)))) (q (q (q (w 0x136c065cad71219 0x20a405089150066 0x22e430481a50762 0x2432019c00500e6) (w 0x1c6c4f68ad70e26 0x22c15b80330fb6 0x3a2019cc5700e6 0x4242348ad71842)) (q (w 0x10cc010808f1772 0x246c01d828902de 0x1cc02a88b90066 0x13141d8802303c2) (w 0x3241a680050192 0x10c44884023800a 0x31c218809a8067 0x10c07e403b800a))) (q (q (w 0x14541a586a9000e 0x16942d38249009e 0x4ec0488853064e 0x524149822b0596) (w 0x1b4439080b10572 0x6d44fe87b50e0a 0x171c30787ab1306 0x196a003c0050bce)) (q (w 0x15241b6404385da 0x1bcc398802d17c2 0x196a027c6c50dce 0x1eac4c1854b05e2) (w 0x142f385c70c1e 0x13e389804e80ab 0x3324021801b04cd 0x260c3da871104e6))))))) (q (q (q (q (q (q (w 0x179c2e3860f0f56 0x20c0274043800a 0x1eac4fe87b50e0a 0x142f385c70c1e) (w 0x2b5c4868c570922 0x34445ef82130072 0x10c0198007100a 0x10c401d80050612)) (q (w 0x32401d8055000a 0x2452003c0230146 0xc243bd84310082 0x1c26b84d90192) (w 0x1e01180a3000a 0x23a4011c03111c9 0x28c00380050862 0x246c4e18294800f))) (q (q (w 0x5c18484310bb2 0x1e0518007000a 0xd32019caa70175 0x28c00289290062) (w 0xec40264007800e 0x1fd440588050077 0x10e23981448083 0x11a026c0171009)) (q (w 0x1eb44b887b50e0a 0x242c234891a808f 0x2342027c06f002e 0xc00f40559496) (w 0x1d1439b80018002 0xcc437a86ef02d2 0x111c4b7898304ea 0x1bec38285210ace)))) (q (q (q (w 0x29c01387bd00ea 0x17942e382c50a4e 0x9e122861f000a 0x1ce4178463121d) (w 0x20e1d8803110cd 0x344081803d01f9 0x1c4436886ef003e 0x7141c187b50a8e)) (q (w 0x5ec04184db11e6 0xbc621850b0586 0x9142f280250b8e 0x335a00fc00500e6) (w 0xdfc1ac809f0802 0x134c0208031121a 0x1c31b800509b6 0x96051802100e6))) (q (q (w 0x20144148bdf00a1 0x14f41d8847d06ee 0x6740ca80390706 0x1ba409a80f90206) (w 0x1c1413a86ef003e 0x1eac15582b30e22 0x183c3de80850f6a 0x9140138073004a)) (q (w 0x1c30f85e50b8e 0x7e0518021000a 0x22a012c101121d 0x14027801f002e) (w 0xc0e1401f8146 0x5ac37287450e76 0x13743c6878b0e8e 0x1e4c00080648007))))) (q (q (q (q (w 0x126c37a86ef0e8a 0x259c17b80030a4a 0x111c4b7898304ea 0x1ef403a86fb0e0a) (w 0x171c1628527014e 0x91430f80050bca 0xc402a80408003 0x22e2001c0a30042)) (q (w 0x400b88d1035e 0x8400f80450006 0x14051804f000e 0x20ac01d890a8003) (w 0x274c05d4003923e 0x9e0188829003f 0x28c00080ad0006 0x1426c82f88003))) (q (q (w 0x20a2001c005009e 0x8401888d1012a 0x1c0518003008a 0x600284310002) (w 0x248421880311221 0x605180050002 0xe2a001c20911a5 0xbe002851909b6)) (q (w 0x22b400180310115 0x600080a3000e 0x136c1bf84190139 0x201410682c50f7a) (w 0x5c48d801502c2 0x1c002807b0c6e 0xa2402c40038146 0x14a001c0050006)))) (q (q (q (w 0x40388003002e 0x60028431000a 0x9a001c4310009 0x4fc08a4015815a) (w 0x187c00285e50576 0x246c4e98294804f 0x1400a8027002e 0x2b40018001000e)) (q (w 0xb7200ac0a30042 0x9e15d80050b8e 0x1a5c0f781a900bd 0x2dc019846700b6) (w 0x2014414801f02b2 0xc7c31b860d0062 0xce00280270ca6 0xee01880030195))) (q (q (w 0x19c06f80190501 0x50c00782e10352 0x30bc00285e508ba 0x182401d802f122a) (w 0x187c01283b1034a 0x5240d9822f022e 0x20a415d80050b8e 0x28c01980270062)) (q (w 0x1c00080150006 0x1eac173804a8033 0x23bc0438447089a 0x171c26b879d0c1e) (w 0x187c00285e50576 0x8c01880190196 0x400a80330292 0x28c0108003000e)))))) (q (q (q (q (q (w 0x166c06087e68033 0x171c28c84db006e 0x8e01882bb000a 0xec40118ad70139) (w 0x245400a8001000e 0x14051807b0062 0x11a403740258006 0x14051804e804f)) (q (w 0xa52017c0030032 0xff4006800b06a6 0xc40f7840b15ae 0x362d3802c8017) (w 0x1c144fe824104c6 0x111c226820105ca 0x1ee43da87ab008e 0x136430780350522))) (q (q (w 0x2454012805d06ae 0xbc10380590016 0x18dc2e380311236 0x1f400a80070576) (w 0xc00c807b00fe 0x40a480050146 0x1b4011809c804b 0x16400589150762)) (q (w 0x11a4414813f0552 0x246c00282bb0b8e 0x32011c0310c6e 0x2d44fe82630ad2) (w 0x11c10e82e50e0a 0x23bc3da87ad0f56 0xd5c26c860f0f72 0x2c48a802300ba)))) (q (q (q (w 0x20a409f82a900b2 0x171c018891b08d2 0x1403e82bb0c6e 0x6403d8025009a) (w 0x28c0008003002a 0x82000c007000a 0xd6c10940038866 0x7bc02d88ed13d2)) (q (w 0x8ec4f88164800b 0x141fe800f01c2 0x19f423480ab040a 0x1e56b81ef08b6) (w 0xa12005c00104a1 0x4160400d8002 0x560188914801f 0x2f200cc0010549))) (q (q (w 0x405c40238002 0xb600080be804b 0x602017c00104dd 0x419b40338002) (w 0xde000833c806b 0xd0a01dc0010681 0x41a3403d8002 0x11600080928083)) (q (w 0x237a000c0010149 0xbb45d240478016 0x13e1f0895a8097 0x279c2d28b4907fd) (w 0x1ec49340518be2 0x17942f888c680a7 0x16c017812880ab 0xd401d84210426))))) (q (q (q (q (w 0x16e219895a805f 0x42c0468445134d 0x72c37b86d5044e 0x2b3457e812f0d4e) (w 0x1c6438886e1058e 0x59c59987d5057a 0x25a408a883d17b2 0x20dc17680cd0b92)) (q (w 0x4c4638949126a 0x2b5c0aa80550c3e 0x21b40ea839280bf 0xf401a803b018a) (w 0x1c6462382ab03de 0x255441b80cd1666 0x17c02d8013118e 0xf42198916807b))) (q (q (w 0x10a01ec0211712 0x172441e4043987a 0x10c409895b0c3e 0x10e56b89350032) (w 0xf400988c705da 0x17e0018916807b 0x4c468403d807a 0x4e010803d11be)) (q (w 0x96012802d0425 0x39a009c00d0025 0x1b8414d812f07a6 0x1b041be87d50e22) (w 0x7c429f8491174a 0xbb449a8949127e 0x20f4409402d95ae 0x16c00c861f0b92)))) (q (q (q (w 0xb41d888b505a2 0x24d401a805510d2 0x88442687f105da 0x311c1558155058e) (w 0x231c0668b330e32 0xbb40218ad7106e 0x159434e8003118e 0x8402f80130ca6)) (q (w 0x4c5c488d28027 0x10bc007800b001a 0x8601880138042 0x24d2016cad7121a) (w 0x8c00f403d801e 0xf4218802c803f 0xc400d402d95ae 0x1eac4c18c10807b))) (q (q (w 0x179401685c50c1e 0x4c01e80608087 0x64400403d84e6 0x10e02188d080ab) (w 0x135c487803b0009 0xf401680130086 0x25ea002c00b0042 0x3445c403b804a)) (q (w 0x4a002c021000a 0x245a002c005002a 0x1400ac021001e 0xf615f8142800b) (w 0x10e17e81370c3e 0x77202dc4310009 0x18c653816500ee 0x27545e0858d0012)))))))) (q (q (q (q (q (q (w 0x102c0f78c3d0076 0x1a240228041045a 0x6440940458016 0x142f788370086) (w 0x204c190803c8087 0x187c17680050bde 0x256c0218013003e 0x2c46f8013008a)) (q (w 0x3c02d800d118e 0x142188954807b 0xea002c00f007a 0x88414d85130072) (w 0x334350804b043a 0x244409f88570f7e 0x260c3da87111232 0x17c426d860f0f56))) (q (q (w 0x243400e89170b8a 0xe656b80050042 0x2040a48a530131 0x103401d801f0646) (w 0x1c8401c882902b6 0x183c3f387b500d2 0x245c2e284db0fda 0x14009801d1232)) (q (w 0xbb42f88021121a 0x136c2d5401d95ae 0x1400e82ed122e 0x7e56b8021121a) (w 0x88415783cd01cd 0x18444ed814f03a2 0x14fc26a8491186a 0x146400f8011121e)))) (q (q (q (w 0x2434002801d0c3e 0x2b5c17680211222 0x4600680211172 0x4c00880310055) (w 0x1a9c3718032803b 0x183c0f18054803f 0x159446a88d9195e 0x179419f80050022)) (q (w 0x2c56b801d0b86 0x7a008c00d002a 0x10c400840158052 0x1e4370873c803b) (w 0x3c45d380570faa 0x442138005106e 0xcaa00fc01d118e 0x8643f88081081a))) (q (q (w 0x338c38c865d109a 0x14fc176801d0026 0x6541b2801f000a 0x1244028837d096e) (w 0xbb401685ef0a7e 0x14020832101aa 0x7400888c70076 0xf6c2aa802e8023)) (q (w 0xec41bd80b30726 0x2400285650ca6 0x7c4008400980c6 0xec0318009127e) (w 0x26002801d001e 0x204c19082bf1341 0x3c46382ed0032 0x13c28c85c90c3e))))) (q (q (q (q (w 0x4c240801d0012 0x11a002c02d000a 0x340078005003a 0x24d4218809c800b) (w 0x27fc054400995ae 0x1bc62382ab0006 0x46002806100b2 0x11a400140138862)) (q (w 0x10c400280171236 0x7143da87210026 0x2426b84b301c6 0x245c01b895a8007) (w 0x4e002800312ba 0x762178045124d 0x249a00fc42f0025 0x257400e801f00d6))) (q (q (w 0x14001895b0026 0x17544b180268007 0xc448d8019009a 0x7143da8721063e) (w 0x38c001800509ae 0x1ec02c80090966 0x9421040138866 0x7f200fc035003b)) (q (w 0x20dc28c80c305d6 0xde423a8955085a 0x204c15f801f165a 0xc402981550032) (w 0x144ae89170c06 0xabc1718326803f 0x2241e380968043 0xfc11d859d0b1e)))) (q (q (q (w 0x102c0f7816500d2 0x7c001402795ae 0x4c46385f50012 0xafc0aa8b5c8027) (w 0xa62188012803f 0xae4aa851903f9 0x8c10989d31139 0x8e01a8bdf0f2a)) (q (w 0x9c65e835319ad 0x19f420581ef01c2 0x20dc18b82eb0056 0x8c40982bf063e) (w 0x11a4002863712ba 0x283c00180090092 0x231c06a895d0966 0x3400280130052))) (q (q (w 0x10c400280a88007 0x5c00d80068013 0x14e400a82b48027 0x146415f8863043a) (w 0x1ddc0a48a8d0042 0x11a4008401592e2 0x1ed43d68721002a 0x4c05784db0c1e)) (q (w 0x10cc03d8019009a 0x2400b88b915aa 0x1714001805d00fa 0x262188ad7013a) (w 0xd44ae8b2d0039 0x4f400f4011800a 0x4448b401385d6 0x7b448b40118012)))))) (q (q (q (w 0x256c00280090022 0x4c0de40118012 0x204c49a85c912ba 0x14a009c00515ae) (w 0x64008801308c2 0x24463895d122e 0x1a008c42f000a 0xc49f845b0002)) (q (w 0x24008892712ba 0xafc0c34001800a 0x1fc44ad82230a32 0x14f41f4840d0fee) (w 0xdec03180b30726 0xeec4098321004a 0x257449a83b10032 0x444938003127e))) (q (w 0x2b5c004800112aa 0x6007800d000a 0x11c00580171a16 0xf0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1131 21),(R u100 Z2048 100),(R u121 Z3036 121)⟩,⟨⟨Z331,(R Z4021 u20 20),Z331,Z331⟩,Z1393,Z2435,Z3300⟩,⟨⟨Z619,Z4098,Z619,Z619⟩,Z1574,Z2691,Z3568⟩,⟨(R Z904 u20 20),Z1817,Z2899,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1197,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z415 1),Z4041,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1462 21),Z2564,Z3318⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1608,Z2768,Z3619⟩,⟨Z968,(R u101 Z1890 101),(R u57 Z2923 57),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R u111 (R u101 Z2317 101) 111),Z3183⟩,⟨⟨(R Z506 u76 76),Z4059,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1517,Z2630,Z3388⟩,⟨⟨(R u12 Z784 12),Z4152,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2812,Z3689⟩,⟨(R u92 Z1030 92),(R u101 Z1932 101),Z2946,Z3876⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4004,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1310 u28 28),(R u111 Z2414 111),Z3239⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,Z1553,Z2675,Z3467⟩,⟨Z819,(R u106 Z1756 106),Z2856,Z3749⟩,⟨Z1076,(R u101 Z1996 101),(R u121 (R u106 Z2982 106) 121),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z2052,(R u121 Z3040 121)⟩,⟨⟨(R Z352 u69 69),(R Z4027 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1425 92),(R u111 Z2470 111),Z3304⟩,⟨⟨(R Z642 u5 5),Z4102,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1586,(R u37 (R u21 Z2716 21) 37),Z3574⟩,⟨Z924,(R u100 Z1857 100),Z2908,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,(R u44 Z2179 44),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1496,Z2588,Z3326⟩,⟨⟨(R Z723 u110 110),Z4139,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1630 u64 64),Z2791,Z3641⟩,⟨Z980,(R u101 Z1895 101),(R u57 Z2928 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),Z2343,Z3206⟩,⟨⟨(R u12 Z516 12),Z4063,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1524,Z2642,Z3432⟩,⟨⟨(R u12 Z789 12),Z4156,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2823,Z3706⟩,⟨(R u21 Z1044 21),(R Z1957 u110 110),(R u57 Z2951 57),Z3880⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4009,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1314 u28 28),(R u111 Z2418 111),(R u111 Z3247 111)⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,Z1558,(R u100 Z2679 100),Z3501⟩,⟨Z830,Z1783,Z2863,Z3761⟩,⟨(R u21 Z1081 21),Z2011,(R u57 Z3002 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),Z2057,(R u92 Z3085 92)⟩,⟨⟨Z376,(R Z4031 u20 20),Z376,Z376⟩,(R u92 Z1433 92),(R u57 Z2490 57),Z3308⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,Z1596,(R u101 (R u85 Z2742 85) 101),Z3579⟩,⟨Z930,(R (R u100 Z1868 100) u108 108),(R u57 Z2914 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3975,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1219,(R u44 (R u12 Z2233 12) 44),(R u121 Z3144 121)⟩,⟨⟨(R u12 Z471 12),Z4049,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1506,Z2593,Z3333⟩,⟨⟨(R u111 Z757 111),Z4143,(R u111 Z757 111),(R u111 Z757 111)⟩,(R u92 Z1637 92),Z2795,Z3649⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R Z2351 u42 42),(R Z3210 u110 110)⟩,⟨⟨(R u12 Z520 12),Z4069,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1536,Z2646,Z3439⟩,⟨⟨Z793,Z4160,Z793,Z793⟩,(R (R Z1734 u36 36) u42 42),Z2838,Z3724⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u121 Z2974 121),Z3884⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4013,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1339,(R u111 Z2425 111),Z3292⟩,⟨⟨(R Z561 u76 76),Z4089,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1562,(R u100 Z2683 100),Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R Z2880 u64 64),Z3767⟩,⟨(R u85 Z1104 85),Z2027,(R u57 Z3012 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R Z2086 u42 42),(R u92 Z3096 92)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R u92 (R Z1443 u76 76) 92),Z2541,Z3313⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,Z1602,Z2764,Z3614⟩,⟨Z956,(R u37 Z1875 37),(R u57 Z2919 57),Z3828⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,Z1226,(R u37 Z2281 37),(R Z3179 u64 64)⟩,⟨⟨(R u106 Z495 106),Z4055,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1512,Z2616,Z3351⟩,⟨⟨Z779,Z4147,Z779,Z779⟩,(R u92 Z1649 92),Z2803,Z3665⟩,⟨(R u92 Z1023 92),(R u37 Z1910 37),(R u121 Z2939 121),Z3868⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z1282,(R u111 Z2409 111),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,Z1544,Z2652,Z3454⟩,⟨⟨Z807,Z4164,Z807,Z807⟩,(R u106 (R u100 Z1752 100) 106),Z2849,Z3743⟩,⟨(R u85 Z1068 85),(R u111 (R u101 Z1986 101) 111),(R u121 (R u106 Z2978 106) 121),Z3897⟩⟩,⟨⟨⟨Z300,(R Z4017 u20 20),Z300,Z300⟩,(R Z1364 u28 28),(R u111 Z2431 111),Z3296⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4094,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1569,(R u100 Z2687 100),Z3550⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R Z2885 u64 64),Z3778⟩,⟨(R u85 Z1111 85),(R u100 Z2043 100),(R u121 Z3026 121),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1132 21),(R u100 Z2049 100),(R u121 Z3037 121)⟩,⟨⟨Z343,(R Z4024 u20 20),Z343,Z343⟩,(R u92 Z1421 92),(R u44 Z2446 44),Z3301⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,Z1579,(R u100 Z2692 100),Z3569⟩,⟨(R Z906 u20 20),(R u100 Z1845 100),Z2905,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u57 Z3112 57)⟩,⟨⟨Z429,Z4042,Z429,Z429⟩,(R u85 Z1475 85),Z2565,Z3321⟩,⟨⟨Z709,Z4136,Z709,Z709⟩,(R Z1627 u28 28),Z2770,Z3620⟩,⟨Z969,(R u101 Z1891 101),(R u57 Z2924 57),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u101 Z2322 101),(R Z3184 u64 64)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1518,Z2636,Z3399⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,(R u37 (R u1 Z1672 1) 37),Z2813,Z3690⟩,⟨(R u92 Z1032 92),(R u101 Z1934 101),(R u57 Z2947 57),Z3877⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4006,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1311 u28 28),(R u111 Z2415 111),(R u111 Z3240 111)⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,Z1554,(R u100 Z2676 100),Z3488⟩,⟨Z823,(R u106 Z1758 106),Z2858,Z3756⟩,⟨(R u21 Z1077 21),(R u111 (R u101 Z1998 101) 111),Z2999,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u100 Z2054 100),(R u121 Z3041 121)⟩,⟨⟨Z359,(R Z4028 u20 20),Z359,Z359⟩,(R u92 Z1427 92),(R u111 Z2471 111),Z3305⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1588,(R u37 (R u21 Z2719 21) 37),Z3575⟩,⟨Z925,(R u100 Z1860 100),Z2909,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3972,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1214,(R Z2196 u47 47),(R u121 Z3137 121)⟩,⟨⟨(R Z455 u105 105),Z4046,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1500,Z2589,Z3327⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,(R (R Z1631 u28 28) u64 64),Z2792,Z3642⟩,⟨Z982,(R u101 Z1896 101),(R u57 Z2929 57),Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),Z2345,(R Z3207 u110 110)⟩,⟨⟨(R u12 Z517 12),Z4064,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1525,Z2643,Z3433⟩,⟨⟨(R u12 Z790 12),Z4157,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2824,Z3716⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z2953 57),Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4010,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1317 92),(R u111 Z2420 111),(R u111 Z3251 111)⟩,⟨⟨Z558,Z4086,Z558,Z558⟩,Z1559,Z2680,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2866,Z3762⟩,⟨(R u21 Z1083 21),Z2019,(R u57 Z3003 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u92 Z3087 92)⟩,⟨⟨Z378,(R Z4032 u20 20),Z378,Z378⟩,(R u92 Z1435 92),Z2511,Z3309⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1597,(R u101 (R u85 Z2745 85) 101),Z3602⟩,⟨Z934,(R (R u100 Z1869 100) u108 108),(R u57 Z2915 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,(R u44 (R u12 Z2242 12) 44),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z473 12),Z4050,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1507,Z2594,Z3337⟩,⟨⟨Z771,Z4144,Z771,Z771⟩,(R u92 Z1638 92),Z2796,Z3651⟩,⟨(R u92 Z1017 92),Z1905,(R u121 Z2934 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),(R Z2352 u42 42),Z3211⟩,⟨⟨(R u12 Z521 12),Z4070,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1539,Z2647,Z3445⟩,⟨⟨(R u12 Z794 12),Z4161,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u106 (R u100 Z1749 100) 106),Z2839,Z3730⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R u121 (R u106 Z2975 106) 121),Z3885⟩⟩,⟨⟨⟨Z284,Z4014,Z284,Z284⟩,Z1341,(R u111 Z2426 111),Z3293⟩,⟨⟨(R Z563 u76 76),Z4090,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1563,Z2684,Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R Z2881 u64 64),Z3774⟩,⟨(R u85 Z1106 85),Z2031,(R u57 Z3013 57),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1190,(R u106 Z2163 106),(R Z3099 u108 108)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R u21 Z1449 21),Z2542,Z3314⟩,⟨⟨Z687,Z4132,Z687,Z687⟩,Z1603,Z2765,Z3615⟩,⟨(R Z957 u20 20),(R u37 Z1879 37),(R u57 Z2920 57),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1227,(R u37 Z2285 37),(R Z3180 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4056,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1513,Z2618,Z3353⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,(R u92 Z1650 92),Z2804,Z3666⟩,⟨(R u92 Z1024 92),(R u37 Z1911 37),(R u121 Z2941 121),Z3873⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4001,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1288,(R u111 Z2411 111),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z531,Z4074,Z531,Z531⟩,Z1545,Z2658,Z3456⟩,⟨⟨Z812,Z4165,Z812,Z812⟩,(R u106 (R u100 Z1753 100) 106),Z2850,Z3745⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),(R u121 Z2979 121),Z3899⟩⟩,⟨⟨⟨Z305,(R Z4018 u20 20),Z305,Z305⟩,(R Z1365 u28 28),(R u111 Z2432 111),Z3297⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4095,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1571,Z2688,Z3563⟩,⟨Z883,(R u100 Z1801 100),Z2887,Z3780⟩,⟨(R u85 Z1112 85),(R u100 Z2044 100),(R u121 Z3027 121),(R Z3943 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3951,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R u121 Z3038 121)⟩,⟨⟨Z344,(R Z4025 u20 20),Z344,Z344⟩,(R u92 Z1422 92),(R (R Z2459 u47 47) u64 64),Z3302⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1583,(R u100 Z2693 100),Z3570⟩,⟨Z920,(R u100 Z1848 100),Z2906,Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1204 u20 20),(R (R u106 (R Z2168 u105 105) 106) u110 110),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1490 85),Z2566,Z3322⟩,⟨⟨(R Z720 u110 110),Z4137,(R Z720 u110 110),(R Z720 u110 110)⟩,(R (R Z1628 u28 28) u64 64),Z2771,Z3632⟩,⟨Z971,(R u101 Z1892 101),(R u57 Z2925 57),Z3840⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),Z2332,Z3186⟩,⟨⟨(R u12 Z513 12),Z4061,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1519,Z2639,Z3408⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,(R u37 (R u1 Z1677 1) 37),Z2814,Z3701⟩,⟨(R u92 Z1033 92),(R u101 Z1937 101),(R u57 Z2948 57),Z3878⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4007,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1312 u28 28),(R u111 Z2416 111),Z3242⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,Z1556,Z2677,Z3498⟩,⟨(R Z824 u76 76),Z1765,Z2859,Z3758⟩,⟨(R u21 Z1078 21),(R u111 (R u101 Z1999 101) 111),(R u57 Z3000 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R u100 Z2055 100),Z3052⟩,⟨⟨Z363,(R Z4029 u20 20),Z363,Z363⟩,(R u92 Z1429 92),(R (R Z2487 u108 108) u110 110),Z3306⟩,⟨⟨(R Z644 u5 5),Z4125,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1591,(R u37 (R u21 Z2720 21) 37),Z3577⟩,⟨Z927,(R (R u100 Z1865 100) u108 108),Z2910,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,(R (R Z2220 u105 105) u108 108),(R u121 Z3138 121)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,Z1501,Z2590,Z3328⟩,⟨⟨(R Z747 u47 47),Z4141,(R Z747 u47 47),(R Z747 u47 47)⟩,(R (R Z1632 u28 28) u64 64),Z2793,Z3644⟩,⟨Z983,(R u101 Z1898 101),(R u121 Z2930 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2349,(R Z3208 u110 110)⟩,⟨⟨(R u12 Z518 12),Z4065,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1530,Z2644,Z3434⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,(R u101 (R u65 Z1704 65) 101),Z2829,Z3719⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u57 Z2955 57),Z3882⟩⟩,⟨⟨⟨Z258,Z4011,Z258,Z258⟩,(R u92 Z1326 92),(R u111 Z2421 111),Z3259⟩,⟨⟨(R Z559 u76 76),Z4087,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1560,(R u100 Z2681 100),Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),Z2872,Z3763⟩,⟨(R u21 Z1085 21),Z2021,(R u57 Z3010 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u92 Z3091 92)⟩,⟨⟨Z401,(R Z4033 u20 20),Z401,Z401⟩,(R u92 Z1438 92),(R u121 Z2516 121),Z3310⟩,⟨⟨Z657,Z4129,Z657,Z657⟩,Z1598,(R u101 (R u85 Z2746 85) 101),Z3610⟩,⟨Z936,(R (R u100 Z1870 100) u108 108),(R u57 Z2917 57),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3155⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,Z1510,Z2604,Z3339⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,(R u92 Z1639 92),Z2797,Z3661⟩,⟨Z1018,(R u37 Z1906 37),(R u121 Z2935 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1277 121),(R Z2354 u42 42),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u12 Z522 12),Z4071,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1541,Z2648,Z3446⟩,⟨⟨(R u12 Z796 12),Z4162,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u100 Z1750 100),Z2840,Z3733⟩,⟨(R u85 Z1065 85),(R u37 Z1974 37),(R u121 Z2976 121),Z3886⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,(R Z1362 u28 28),(R u111 Z2427 111),Z3294⟩,⟨⟨(R u12 Z566 12),Z4092,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1565,(R u100 Z2685 100),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R Z2883 u64 64),Z3775⟩,⟨(R u85 Z1108 85),(R Z2033 u36 36),(R u57 Z3014 57),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3963 u20 20),Z35,Z35⟩,Z1191,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110),Z3105⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,(R u21 Z1452 21),Z2562,Z3315⟩,⟨⟨Z692,Z4133,Z692,Z692⟩,Z1604,Z2766,Z3616⟩,⟨(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3981 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1229,(R Z2299 u47 47),(R Z3181 u64 64)⟩,⟨⟨(R u106 Z504 106),Z4057,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1515,Z2619,Z3357⟩,⟨⟨(R u12 Z782 12),Z4150,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u92 Z1651 92),Z2806,Z3668⟩,⟨(R u92 Z1026 92),(R u37 Z1912 37),(R u121 Z2943 121),Z3874⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4002,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1293,(R u111 Z2412 111),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,Z1546,(R (R Z2670 u20 20) u36 36),Z3458⟩,⟨⟨Z813,Z4166,Z813,Z813⟩,(R u100 Z1754 100),Z2853,Z3746⟩,⟨(R u85 Z1073 85),(R u101 Z1988 101),(R u121 (R u106 Z2980 106) 121),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z308,(R Z4019 u20 20),Z308,Z308⟩,(R Z1366 u28 28),(R u111 Z2433 111),Z3298⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4096,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1572,(R u100 Z2689 100),Z3564⟩,⟨Z901,Z1808,Z2893,Z3783⟩,⟨Z1129,Z2045,(R u121 Z3028 121),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),Z2051,(R u121 Z3039 121)⟩,⟨⟨(R Z349 u69 69),(R Z4026 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1424 92),(R u111 Z2469 111),Z3303⟩,⟨⟨(R Z639 u5 5),Z4101,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1585,(R u37 (R u21 Z2710 21) 37),Z3572⟩,⟨Z922,(R u100 Z1851 100),Z2907,Z3791⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1205 u20 20),Z2170,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1493 85),Z2586,Z3325⟩,⟨⟨(R Z721 u110 110),Z4138,(R Z721 u110 110),(R Z721 u110 110)⟩,(R (R Z1629 u28 28) u64 64),Z2790,Z3639⟩,⟨Z972,(R u101 Z1894 101),(R u57 Z2927 57),Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),Z2339,(R Z3205 u110 110)⟩,⟨⟨(R u12 Z515 12),Z4062,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1520,Z2641,Z3428⟩,⟨⟨(R u12 Z788 12),Z4155,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u37 (R u1 Z1678 1) 37),Z2815,Z3703⟩,⟨Z1038,(R u101 Z1941 101),(R u57 Z2950 57),Z3879⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4008,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1313,(R u111 Z2417 111),(R u111 Z3245 111)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,Z1557,Z2678,Z3500⟩,⟨(R Z829 u76 76),Z1782,Z2860,Z3759⟩,⟨(R u21 Z1079 21),(R u101 Z2000 101),(R u57 Z3001 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R u100 Z2056 100),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z365,(R Z4030 u20 20),Z365,Z365⟩,(R u92 Z1431 92),Z2488,Z3307⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,Z1592,(R u101 (R u85 Z2736 85) 101),Z3578⟩,⟨Z929,(R (R u100 Z1866 100) u108 108),Z2911,Z3797⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u44 (R u12 Z2230 12) 44),(R u121 Z3143 121)⟩,⟨⟨(R u12 Z462 12),Z4048,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1504,Z2591,Z3331⟩,⟨⟨(R Z749 u47 47),Z4142,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1635,Z2794,Z3645⟩,⟨Z985,(R u101 Z1901 101),(R u121 Z2931 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1265 121),(R Z2350 u42 42),(R Z3209 u110 110)⟩,⟨⟨(R u12 Z519 12),Z4066,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1533,Z2645,Z3437⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1712,Z2837,Z3722⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),(R u121 Z2973 121),Z3883⟩⟩,⟨⟨⟨Z261,Z4012,Z261,Z261⟩,(R u92 Z1328 92),(R u111 Z2424 111),Z3291⟩,⟨⟨(R Z560 u76 76),Z4088,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1561,Z2682,Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),Z2875,Z3764⟩,⟨(R u85 Z1103 85),Z2025,(R u57 Z3011 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R u57 Z2083 57),(R u92 Z3093 92)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u92 (R Z1441 u76 76) 92),Z2537,Z3312⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,Z1600,Z2753,Z3611⟩,⟨Z954,(R u37 Z1873 37),(R u57 Z2918 57),Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,Z2276,Z3158⟩,⟨⟨(R u106 Z492 106),Z4052,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1511,Z2615,Z3341⟩,⟨⟨(R u12 Z778 12),Z4146,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u92 Z1644 92),Z2802,Z3663⟩,⟨(R u92 Z1020 92),(R u37 Z1907 37),(R u121 Z2936 121),Z3866⟩⟩,⟨⟨⟨Z139,Z3999,Z139,Z139⟩,(R u121 Z1280 121),(R Z2355 u42 42),(R Z3233 u64 64)⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,Z1542,Z2649,Z3447⟩,⟨⟨Z805,Z4163,Z805,Z805⟩,(R u100 Z1751 100),Z2842,Z3742⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z2977 121),Z3896⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4016,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1363 u28 28),(R u111 Z2428 111),Z3295⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4093,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1566,Z2686,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R Z2884 u64 64),Z3776⟩,⟨(R u85 Z1109 85),(R u100 Z2042 100),(R u57 Z3015 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1192,(R (R (R u106 (R Z2165 u105 105) 106) u108 108) u110 110),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1461 21),Z2563,Z3317⟩,⟨⟨Z694,Z4134,Z694,Z694⟩,Z1606,Z2767,Z3618⟩,⟨Z967,(R u101 Z1889 101),(R u57 Z2922 57),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3982 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1230,(R u111 (R u101 Z2316 101) 111),(R Z3182 u64 64)⟩,⟨⟨(R u106 Z505 106),Z4058,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1516,Z2626,Z3375⟩,⟨⟨(R u12 Z783 12),Z4151,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1659,Z2811,Z3670⟩,⟨(R u92 Z1029 92),(R u37 Z1913 37),(R u121 (R Z2945 u105 105) 121),Z3875⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4003,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1309 u28 28),(R u111 Z2413 111),(R Z3237 u47 47)⟩,⟨⟨Z550,Z4076,Z550,Z550⟩,Z1547,Z2674,Z3465⟩,⟨⟨Z818,Z4167,Z818,Z818⟩,(R u106 Z1755 106),Z2855,Z3747⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u111 (R u101 Z1995 101) 111),(R u121 Z2981 121),Z3901⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4020 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1375 92),(R u111 Z2434 111),Z3299⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1573,(R u100 Z2690 100),Z3566⟩,⟨Z903,Z1811,Z2894,Z3784⟩,⟨(R u21 Z1130 21),Z2046,(R u121 Z3029 121),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
