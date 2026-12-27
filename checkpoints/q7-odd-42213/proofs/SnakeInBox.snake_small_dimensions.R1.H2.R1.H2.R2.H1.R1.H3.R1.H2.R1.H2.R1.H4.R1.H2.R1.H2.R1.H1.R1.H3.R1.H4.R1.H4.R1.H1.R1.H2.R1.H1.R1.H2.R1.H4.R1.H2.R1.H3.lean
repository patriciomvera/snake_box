import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 468414498119122952) (lf 2056427)) (node (node (lf 110512261111941) (lf 1597547) (lf 110512261111941) (lf 110512261111941)) (lf 12953460881) (lf 53331750395977) (lf 2056403)) (node (lf 1319063) (lf 35738221912093) (lf 16846135515) (lf 17249067201)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 106993846205060452603936802) (lf 3342691))) (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 745539) (lf 69826438291503)) (node (node (lf 113259362508934) (lf 123159530176596) (lf 113259362508934) (lf 113259362508934)) (lf 522450545680990228) (lf 5704933395) (lf 16443547861)) (node (lf 102265051635858) (lf 103915996946589) (lf 121510733455517) (lf 3211529)) (node (lf 125906229502117) (lf 55531042054213) (lf 9003056068993060733092) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 6241755205) (lf 17248936169)) (node (node (lf 29139004465171) (lf 15033262176) (lf 29139004465171) (lf 29139004465171)) (lf 9002857884217955877012) (lf 14832804037) (lf 17114816699)) (node (lf 4228128791) (lf 516155) (lf 53332690001999) (lf 3309867)) (node (lf 127005338427527) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 15772155968) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 7449747535) (lf 1007699)) (node (node (lf 12147925125) (lf 17047576702) (lf 12147925125) (lf 12147925125)) (lf 8254890043) (lf 1761493) (lf 69827176546366)) (node (lf 12953329821) (lf 292768064666468384) (lf 140202699579599) (lf 3227975)) (node (lf 101716705222823) (lf 127008023109831) (lf 15638257865) (lf 11274616867)))) (node (node (node (node (lf 286727) (lf 15436374118) (lf 286727) (lf 286727)) (lf 1925293) (lf 14027399367) (lf 16980484325)) (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 3959857203) (lf 15101206735) (lf 1728691)) (node (lf 1220745) (lf 106115557187765) (lf 53332555817045) (lf 141304224555201)) (node (lf 55528894341157) (lf 1597507) (lf 59930162520101) (lf 3342701))) (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 1794253) (lf 16040911055)) (node (node (lf 6493974569610265067656) (lf 15772319828) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996995749) (lf 14698602707) (lf 17114783959)) (node (lf 51129237069845) (lf 7084401006900703232156) (lf 123709890863261) (lf 3326235)) (node (lf 8412526040113556504708) (lf 55531042021381) (lf 61029942616135) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 14832771277) (lf 17248886961)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 4161159206) (lf 1761367) (lf 141304224653501)) (node (lf 423372451980984334) (lf 8523341871) (lf 6510338127) (lf 3244337)) (node (lf 26940786663461) (lf 43435608825863) (lf 7047274597) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 14027448519) (lf 679987)) (node (lf 117110136283269) (lf 12819341499) (lf 1843413) (lf 141304358756543)) (node (lf 15101075617) (lf 106115691421873) (lf 53332690051105) (lf 3195211)) (node (lf 128105521160357) (lf 7896134315035445444742) (lf 15638241449) (lf 12885426211)))) (node (node (node (node (lf 1106053) (lf 2064419) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 15638012101) (lf 16980484269)) (node (node (lf 918828892453732493) (lf 123158724870216) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550840499) (lf 14027432081) (lf 958549)) (node (lf 1515657) (lf 139100906021045) (lf 53332555767837) (lf 3195139)) (node (lf 88255274378863047984037892) (lf 811075) (lf 4280113054993776934948) (lf 3309935))) (node (node (node (lf 4630814725) (lf 16912810024) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 1925327) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 1744981) (lf 8523833435)) (node (lf 51131384602653) (lf 4362592315) (lf 139103053652125) (lf 3326245)) (node (lf 6912548903) (lf 125908377215173) (lf 495453140528414790) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 15906480325) (lf 1153052362329948336)) (node (node (lf 10182981046450943836164) (lf 139653278580836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115288703145) (lf 47834259308566) (lf 9445872513900345131196)) (node (lf 4362346513) (lf 105565935583406) (lf 69825364418639) (lf 3350935)) (node (lf 57727649128487) (lf 56630687948871) (lf 7047274537) (lf 117658213859356))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 11879702673) (lf 16040714439) (lf 2007267)) (node (lf 5838659603) (lf 16845889723) (lf 1794139) (lf 9445881521099733975230)) (node (lf 417827) (lf 106115691323553) (lf 436900847076114464) (lf 3342667)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 1925227) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 630851) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 15772221512) (lf 113809185431687) (lf 113809185431687)) (lf 29140480991253) (lf 8265082710607389065360) (lf 7852433461)) (node (lf 3959660571) (lf 139101174472885) (lf 12839352759550854397980) (lf 3293443)) (node (lf 125905692598437) (lf 1859779) (lf 130307497435301) (lf 3219847))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 1679437) (lf 16040960233)) (node (node (lf 3422740499) (lf 16913186902) (lf 3422740499) (lf 3422740499)) (lf 6936804533563976614036) (lf 522468140014780436) (lf 17114833147)) (node (lf 6936696433977169445004) (lf 8523358271) (lf 1826911) (lf 3162411)) (node (lf 88859811084653856798556166) (lf 125908377182341) (lf 131407277777095) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 15906480269) (lf 958563)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 105565532881064) (lf 14430036119) (lf 9445872510601273245884)) (node (lf 53328528777233) (lf 35738356162593) (lf 140202833862875) (lf 3293509)) (node (lf 468396903785332744) (lf 98531217821735768159698950) (lf 7047028777) (lf 10469859356))) (node (node (node (lf 11342520455) (lf 15302418532) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 16040714383) (lf 2023651)) (node (lf 5838659591) (lf 35738222026781) (lf 6376087635) (lf 17249067261)) (node (lf 1466531) (lf 141300197728433) (lf 15101305041) (lf 3277149)) (node (lf 8560118009301034107016) (lf 44535120437257) (lf 1007723) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 1433773) (lf 468418346611163144) (lf 1941613)) (node (node (lf 11342585993) (lf 1925315) (lf 11342585993) (lf 11342585993)) (lf 7084346957107568115856) (lf 53331750363153) (lf 2056371)) (node (lf 1237129) (lf 33538661785629) (lf 14832853147) (lf 141304358772929)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 15504023779) (lf 3178861))) (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 113261375783055) (lf 125358553464916) (lf 113261375783055) (lf 113261375783055)) (lf 522446697188851732) (lf 5839151123) (lf 16443547829)) (node (lf 119859250954395) (lf 139100905971885) (lf 139103053766813) (lf 3211535)) (node (lf 125906229436549) (lf 46734143692805) (lf 9003074083391570215076) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 7315497029) (lf 16040927409)) (node (node (lf 46731190509587) (lf 15772418144) (lf 46731190509587) (lf 46731190509587)) (lf 9002857885867424645268) (lf 14832803989) (lf 16846119099)) (node (lf 6375612439) (lf 8523341883) (lf 69825498701911) (lf 3326251)) (node (lf 783718705347707014) (lf 1630279) (lf 9076870068535266164902) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 16913006656) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 6375989319) (lf 1007667)) (node (node (lf 14295670933) (lf 17047715966) (lf 14295670933) (lf 14295670933)) (lf 4228341787) (lf 15101255881) (lf 69827176415294)) (node (lf 15100813469) (lf 35738289045536) (lf 1008928926708973774) (lf 3293511)) (node (lf 128104984289447) (lf 127007486173319) (lf 15638257833) (lf 11275624488)))) (node (node (node (node (lf 548871) (lf 1925155) (lf 548871) (lf 548871)) (lf 1433763) (lf 15638012103) (lf 15906676941)) (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 14027448465) (lf 9224480056518695862450)) (node (lf 1515669) (lf 106115557187741) (lf 53332555816989) (lf 17248821441)) (node (lf 55528357404677) (lf 565315) (lf 55531981545509) (lf 3211631))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 1925325) (lf 16040911023)) (node (node (lf 7674638247921714299016) (lf 16913170516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517816152213) (lf 14430134419) (lf 16577781975)) (node (lf 51131384569883) (lf 9298023808194401697964) (lf 139103322218653) (lf 3178789)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 61029942616103) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 16912908340) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 15906513101) (lf 1153052362330144976)) (node (node (lf 46732801187861) (lf 15301697636) (lf 46732801187861) (lf 46732801187861)) (lf 4161159190) (lf 52232641372183) (lf 139104664527069)) (node (lf 1318945) (lf 1040447) (lf 8523620447) (lf 3244349)) (node (lf 22542605918217) (lf 56630687899719) (lf 57731273498697) (lf 13087506460))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 14966989007) (lf 549502932790951986)) (node (lf 7822230220957683957892) (lf 16845873339) (lf 1745097) (lf 140203773386943)) (node (lf 1335331) (lf 106115691421857) (lf 53332689952801) (lf 3244363)) (node (lf 128104447385737) (lf 8486430125394151096454) (lf 128108474212521) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 2064547) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 13490495625) (lf 15906480301)) (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 15101206729) (lf 958517)) (node (lf 828750302433935496) (lf 139100906021021) (lf 53332555702301) (lf 3227907)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 4280131069392286416932) (lf 3342703))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 1794243) (lf 140203773452495)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 134702591025301) (lf 51132995624981) (lf 8523833403)) (node (lf 51131384569877) (lf 69823350956091) (lf 8265136760400524181660) (lf 3211559)) (node (lf 56627600613383) (lf 125907571875973) (lf 495453140528414758) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 109964048269376) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 13758931085) (lf 1153052362061512880)) (node (node (lf 10537312403) (lf 15435915366) (lf 10537312403) (lf 10537312403)) (lf 12953526453) (lf 51682885550102) (lf 9445872513900345000124)) (node (lf 6509830161) (lf 139650796044462) (lf 6376054863) (lf 3178821)) (node (lf 26940786647049) (lf 56630687883271) (lf 7047258185) (lf 123155772080156))) (node (node (node (lf 9740061023700435124228) (lf 15033172035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751766697) (lf 13893165199) (lf 2007251)) (node (lf 188423) (lf 16845856923) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 811043) (lf 141300197744817) (lf 53332622934048) (lf 3178833)) (node (lf 8560081976655523119240) (lf 57729259987013) (lf 893035) (lf 13422362659)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 647235) (lf 9298226494919463764140)) (node (node (lf 113811198713999) (lf 16913072200) (lf 113811198713999) (lf 113811198713999)) (lf 33538661720085) (lf 1728595) (lf 16980549861)) (node (lf 10404369013426366930962) (lf 106115557073053) (lf 139103322218715) (lf 3326211)) (node (lf 99517145063557) (lf 1613893) (lf 9003074085041039229124) (lf 3277179))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 5436448837) (lf 17248936173)) (node (node (lf 3025491222364862709779) (lf 139652339056726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002857885867424759972) (lf 522464291522641940) (lf 16980599003)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 53332690034775) (lf 3195179)) (node (lf 96218610196615) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 16912613392))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 1695823) (lf 958547)) (node (node (lf 10537312389) (lf 2064491) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 9076798001593970114710) (lf 2089087)) (node (lf 53330676293661) (lf 35738221944865) (lf 140202833862871) (lf 3342661)) (node (lf 468400752277372936) (lf 127007486189767) (lf 15638257893) (lf 15771861020))) (node (node (node (lf 110512261111943) (lf 15436636262) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 8781650092566125265038) (lf 2023635)) (node (lf 14429642899) (lf 33539064504349) (lf 8255168603) (lf 141304359002337)) (node (lf 1859747) (lf 141300197728417) (lf 9445746397716005126304) (lf 3342685)) (node (lf 368675) (lf 468418346611163204) (lf 1941739) (lf 14362001443))))) (node (node (node (node (node (lf 286725) (lf 15302156388) (lf 286725) (lf 286725)) (lf 1417379) (lf 468418346611146760) (lf 1639370194860933196)) (node (node (lf 13490069641) (lf 2064451) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 12396576851988690042896) (lf 1859795)) (node (lf 1515671) (lf 11658630518499585654812) (lf 9224371956933029675162) (lf 17249050849)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 8634112179769926238370) (lf 3244397))) (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1695949) (lf 13503584176538449985582)) (node (node (lf 113261375774854) (lf 126458065109076) (lf 113261375774854) (lf 113261375774854)) (lf 522450545680875540) (lf 14430150867) (lf 16443416757)) (node (lf 119859250946194) (lf 139100905971869) (lf 139103322218709) (lf 3178773)) (node (lf 6641602578041397330052) (lf 55530236715013) (lf 9003074085041038983332) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 7315628109) (lf 16040730801)) (node (node (lf 46732801122323) (lf 16913268832) (lf 46732801122323) (lf 46732801122323)) (lf 3422871575) (lf 121510330671253) (lf 9372081034554964132026)) (node (lf 6375858209) (lf 8523341883) (lf 6510338135) (lf 3178801)) (node (lf 1035923583015338118) (lf 47834058006599) (lf 9076870067985174806694) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 7449731143) (lf 811091)) (node (lf 99516339626117) (lf 8254906427) (lf 1843415) (lf 69826371108926)) (node (lf 12953329809) (lf 35738154827808) (lf 1843297) (lf 3342663)) (node (lf 101716705222821) (lf 127008023044231) (lf 128108608430249) (lf 12080021539)))) (node (node (node (node (lf 286739) (lf 1335403) (lf 286739) (lf 286739)) (lf 1532079) (lf 14027399365) (lf 15906676909)) (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (lf 483379) (lf 14027432137) (lf 2007157)) (node (lf 1319049) (lf 139101174472891) (lf 51133398294557) (lf 3162371)) (node (lf 55528894275589) (lf 581699) (lf 4280131071041755430980) (lf 3244399))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 1695939) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 139652204838996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916265447589) (lf 14698569875) (lf 139654554501334)) (node (lf 33537319477269) (lf 9298023808194401632412) (lf 139103053717709) (lf 3227941)) (node (lf 3154452519) (lf 97926681079912863791333380) (lf 56631493189671) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 14027432077) (lf 1153052362330144944)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 3355754518) (lf 51682885648454) (lf 139104127525053)) (node (lf 4362346525) (lf 140200686117051) (lf 6376087639) (lf 3277117)) (node (lf 57727112241189) (lf 47833655336967) (lf 57731273498665) (lf 109961632350236))) (node (node (node (lf 40134925950983) (lf 14228676692) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 16040730831) (lf 2023669)) (node (lf 1237015) (lf 12819325107) (lf 1843401) (lf 9445881521099734106334)) (node (lf 303139) (lf 106115691389105) (lf 53332555735073) (lf 3260747)) (node (lf 128105521225897) (lf 8486466154191170060422) (lf 15638012073) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 8560226109437932765320) (lf 139104127590605)) (node (node (lf 1171471) (lf 126457259802696) (lf 1171471) (lf 1171471)) (lf 12550824083) (lf 14027399313) (lf 7852564565)) (node (lf 1269787) (lf 106115557138605) (lf 51132995575837) (lf 3252619)) (node (lf 99517413531813) (lf 1630403) (lf 4280131071041755185188) (lf 3252619))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 1925339) (lf 140203773452463)) (node (node (lf 3422724115) (lf 14362173526) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 51132995510293) (lf 8255135803)) (node (lf 88521223397517) (lf 4362592303) (lf 9298167940976811278492) (lf 3309863)) (node (lf 6912598055) (lf 125908377247941) (lf 468430992672604198) (lf 125353990062096))) (node (node (node (lf 9597689991) (lf 116561118134336) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 15906611405) (lf 1153051262549885104)) (node (node (lf 12147925139) (lf 15772467302) (lf 12147925139) (lf 12147925139)) (lf 12416622761) (lf 14430134471) (lf 9445872513899808129212)) (node (lf 6510092321) (lf 1581121) (lf 8523604055) (lf 3227973)) (node (lf 57727649128485) (lf 98530627489893313900199942) (lf 7047258153) (lf 125354795368476))) (node (node (node (lf 9740205138888510980100) (lf 15033983072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686313) (lf 16040845519) (lf 2007219)) (node (lf 5838659591) (lf 1548349) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 1351843) (lf 106115557171377) (lf 53332622835744) (lf 3178845)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 909419) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 745551) (lf 1957999)) (node (node (lf 113811198697607) (lf 139651399532616) (lf 113811198697607) (lf 113811198697607)) (lf 270245118056103956) (lf 5839167571) (lf 16980549845)) (node (lf 120407060603027) (lf 139101174472877) (lf 123709890977949) (lf 3350935)) (node (lf 125906229469349) (lf 46734412161093) (lf 9003074085041039229092) (lf 3309947))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 3288719375) (lf 6241787981) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424759956) (lf 4280059003001081724948) (lf 16980598971)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 69825498701915) (lf 3244331)) (node (lf 127005338443943) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 139647641436176))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 8781505959783715618958) (lf 5436465223) (lf 958515)) (node (node (lf 12147990677) (lf 2064619) (lf 12147990677) (lf 12147990677)) (lf 4228358203) (lf 15101255893) (lf 69826438225983)) (node (lf 53330676293649) (lf 35738289143856) (lf 140202833862863) (lf 3162439)) (node (lf 468400752277356552) (lf 127008023060679) (lf 128108608659657) (lf 16912711708))) (node (node (node (lf 9731907717) (lf 876611) (lf 9731907717) (lf 9731907717)) (lf 12953460905) (lf 1712209) (lf 2023603)) (node (lf 14429642887) (lf 35738221977645) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 1351717) (lf 7121298999747529801888) (lf 1859683) (lf 3318163)) (node (lf 483375) (lf 360328107062231048) (lf 1958123) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 1532077) (lf 114912455614661) (lf 1639370194860736556)) (node (node (lf 13490266249) (lf 2064579) (lf 13490266249) (lf 13490266249)) (lf 434227) (lf 14027448521) (lf 1859763)) (node (lf 1319061) (lf 11658617006051033448476) (lf 1810525) (lf 17249050817)) (node (lf 55528088969221) (lf 9445602263833815416992) (lf 1876069) (lf 3309933))) (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 1679555) (lf 17114718439)) (node (node (lf 44533509398543) (lf 14227955796) (lf 44533509398543) (lf 44533509398543)) (lf 101716973740197) (lf 14295916691) (lf 17114783975)) (node (lf 1286173) (lf 139100905906333) (lf 139103322218701) (lf 3227925)) (node (lf 8412490009117514285188) (lf 55531042086981) (lf 1892455) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 14027432133) (lf 17248886993)) (node (node (lf 29139004465157) (lf 139653010145376) (lf 29139004465157) (lf 29139004465157)) (lf 4228177943) (lf 9003002017000365523092) (lf 141304224768189)) (node (lf 423355958903881742) (lf 516143) (lf 69825498701903) (lf 3211569)) (node (lf 1384489) (lf 56630151028807) (lf 1908841) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 7449862223) (lf 811059)) (node (lf 117110136348821) (lf 4501284810151336230938) (lf 1761481) (lf 572024230268092478)) (node (lf 15100813457) (lf 106115691421881) (lf 53332690051153) (lf 3162443)) (node (lf 128104984289445) (lf 8486466157489772093634) (lf 15638241481) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 114912455598217) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 117661166649416) (lf 918828891648401540) (lf 918828891648401540)) (lf 417811) (lf 15101206733) (lf 958565)) (node (lf 1515681) (lf 103916399665309) (lf 53332555767885) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 680003) (lf 4280131071041755430948) (lf 3285391))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 1794255) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447573) (lf 8043744303020015894674) (lf 2056315)) (node (lf 51129505521685) (lf 1564735) (lf 139103053717661) (lf 3309861)) (node (lf 2751782919) (lf 125907840344261) (lf 61029808136231) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 14832738501) (lf 1071986469257216176)) (node (node (lf 10182836931262867980292) (lf 16913301604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4161060886) (lf 51682885648406) (lf 9445872513900345131228)) (node (lf 6509830173) (lf 140200686117039) (lf 8523604059) (lf 3326269)) (node (lf 26940786663433) (lf 56629748359175) (lf 7047274569) (lf 116558702215196))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 12953460911) (lf 14966972615) (lf 2056437)) (node (lf 188435) (lf 12819325083) (lf 123159665344712) (lf 9445881521099734106302)) (node (lf 319523) (lf 141300197744825) (lf 53332622934096) (lf 3293515)) (node (lf 6789194545579406164104) (lf 1646665) (lf 1049465172316979368) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 647245) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 13422649416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1482805) (lf 15101206673) (lf 7852564533)) (node (lf 1946378259) (lf 106115557138589) (lf 12839366271999406604316) (lf 3260675)) (node (lf 95119098552453) (lf 1728707) (lf 130307766132901) (lf 3187075))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 15772336214) (lf 1812127763) (lf 1812127763)) (lf 134702322458773) (lf 522468140014780484) (lf 13946306040904549089338)) (node (lf 121508719763613) (lf 532543) (lf 9298154428528259072156) (lf 3326247)) (node (lf 6912532487) (lf 117111747289221) (lf 495453140528185382) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 14832738445) (lf 1007733)) (node (node (lf 99516339626131) (lf 16913317990) (lf 99516339626131) (lf 99516339626131)) (lf 12953526441) (lf 14967038103) (lf 9335178535360133824700)) (node (lf 35736342732817) (lf 35738356260913) (lf 8523604047) (lf 3260741)) (node (lf 468400752277372964) (lf 98531217785703672605851654) (lf 57731139051561) (lf 126454307012636))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 106114751766673) (lf 14966972559) (lf 2056439)) (node (lf 712727) (lf 35738222026805) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 1368227) (lf 106115557105825) (lf 53332488618016) (lf 3195229)) (node (lf 8560118009301034123400) (lf 57729796874311) (lf 876643) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 876623) (lf 69826438291535)) (node (node (lf 95667176464518) (lf 117661971955796) (lf 95667176464518) (lf 95667176464518)) (lf 522450545680990244) (lf 6107603027) (lf 16980549813)) (node (lf 120409073885339) (lf 139101174472861) (lf 139103053766869) (lf 3178761)) (node (lf 125905424130181) (lf 55530505183301) (lf 8707908163813707907236) (lf 3342715))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 7315529805) (lf 16040960177)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 522468140014665748) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 8523358271) (lf 6510338139) (lf 3260715)) (node (lf 127004935774343) (lf 8412670170696942895236) (lf 8781695141208057757862) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 12885778496) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 6376005711) (lf 1007715)) (node (node (lf 14295474325) (lf 17046683755) (lf 14295474325) (lf 14295474325)) (lf 4094124083) (lf 14430150857) (lf 69827176546398)) (node (lf 10805813393) (lf 35738289143840) (lf 140202699612375) (lf 3211591)) (node (lf 97318121824421) (lf 127007083520135) (lf 128108608659625) (lf 139648446742556))) (node (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 11879653521) (lf 53331750412361) (lf 2056419)) (node (lf 117657878806662) (lf 35738221977629) (lf 14967087323) (lf 17249067233)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 6913040483) (lf 3309923)) (node (lf 483363) (lf 3837283095438648967176) (lf 1925347) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a35bc5f90d6d 0x239e0a688e5866e 0x1332474c3cb0999 0xb0a1e8c3d10a82) (w 0x133a15cc2b90cea 0xd3c10a48eb893a 0x198437148ed869a 0x10562f2841491df)) (q (w 0x1b5636c866f0da9 0xc5c36cc2d30579 0x16d433382cc91e3 0x23d61e584d291e7) (w 0x167e2cf86710b49 0x8041a481ad0591 0x1c54395873d0322 0x3c38687130e1e))) (q (q (w 0x19ec34086ec8b4b 0x23e633182ca91ef 0x19a426748fb8dc6 0x23fe14382ca91fb) (w 0x1ae4367490181ee 0x127425c49038d3a 0x241e07b84d0920b 0x18244214909893a)) (q (w 0xb4c40d490b9096 0x15fc2d8490d85aa 0x20ec275883c921f 0x1ae437e86d29223) (w 0x245630489029227 0x2154431886510b6 0x20c448a8828922f 0x1da248ac8231066)))) (q (q (q (w 0x13a441349198f32 0x1ae4369491b9046 0xc6434f8912923b 0x224427588a0923f) (w 0x13b4274888c9243 0x22ba490c9211247 0x223a492c89109ce 0x2494272892789da)) (q (w 0x24a63328590924b 0x2152495c6090b35 0xa8a496c85309d6 0x198436f492f850e) (w 0x12fe34884be9263 0x24ce42984ed10b1 0x24d644e84ed118d 0x85249bc6b90da1))) (q (q (w 0x5d40ca819d119a 0x24ee19c86e29273 0x22f249ec6fb1239 0x38c3e7493f8b92) (w 0x19f415e49418f8a 0x251613982149287 0x251e3e382d70f85 0x1fe445488ed1159)) (q (w 0x24be349892e9293 0x90e12382430591 0xd8a123c27d070d 0x13b43e9494b865e) (w 0x180c36b494d8f9a 0xa724a8c507129f 0x20ea14ec2a50cba 0x1b52152c88d01c6))))) (q (q (q (q (w 0x6ac164465d8c12 0x20d416b881892a7 0x38c4564955921a 0x1df43b74957909a) (w 0x256610084230e82 0xaf24adc62f0429 0x257e06c895d8526 0x19324b0c27d06fd)) (q (w 0x259630489638c5e 0x259e34f83190da5 0x1d0e100871d0e85 0xdfa4b4c49d0975) (w 0x25ae18c819511da 0x1b4a4b6c6670b21 0x8524b7c3250d3e 0x37c41e49718d7a))) (q (q (w 0x85206fc94101ba 0x183c36a4941844a 0xce41b149738a62 0x21040b4883492eb) (w 0x22840b4885492ef 0x22bc0b4885692f3 0x25f613e81f892f7 0x21624bfc57f0b21)) (q (w 0x7d24c0c16302c2 0x1b524c1c17502ee 0x1a444b449858c06 0x261e35886e292d3) (w 0x14124c4c6090c95 0x19a425d498b8d76 0x1d063a08200931b 0x263e2f281bf03ed)))) (q (q (q (w 0x14124c8c52b12dd 0x133a08ec4ad023a 0x9f40fb499391de 0xc7c1c349958bda) (w 0xcdc1ae499782c2 0x266e19c82c89333 0x2676129824d06f9 0x1a2a4cfc3b10b41)) (q (w 0x19a415046c38d86 0x108c48c878a9343 0x198c49d49198c46 0x150c4d2c99b1347) (w 0x26a60aa8974934f 0x1c4a4d5c6b90dd9 0x3c39e89ad8f2a 0xc441918214935f))) (q (q (w 0x3c4d6876a9363 0xa1c14f49ad8846 0x26d63ca876a9367 0x166a4dbc5430999) (w 0xbd415e49b98c2a 0x26f614382c89377 0xc9e18983270429 0x1c6a4dfc54b0ae9)) (q (w 0xa4c05e471b8e3a 0x12dc332858c817b 0x12dc1cd859a8e3b 0x257606b895c9383) (w 0x13324e1c18503ad 0xce44de49c5893a 0x272635d868a938f 0x14444e5c0cb0971)))))) (q (q (q (q (q (w 0xd2c37149cd8d32 0x6142eb8590939f 0x216c1d0885293a3 0x275617a838293a7) (w 0x19342348613086d 0x192a4ebc3950ca6 0x186c4ecc6530452 0x7840e149db8c96)) (q (w 0x1b0410a49dd849a 0x27861d084b693bf 0x3a4f1c47d0aed 0xdfa389c7150e26) (w 0x12e238ac253049a 0x210a4f2c2a30cd2 0x1e4a4f3c83b0742 0x6f410a49e98e86))) (q (q (w 0x26be4d7820093d7 0x8024f6c4830aed 0x199c164473d8e7a 0x1dae3b5842293df) (w 0x8524f8c3090429 0xaf2187c321061e 0x22409f49f38456 0x27de30b859c93eb)) (q (w 0x12da4fcc6630dc5 0x1c3400749fb8a1e 0x144425c470d8e1e 0x14442b9470f8fba) (w 0x277e30089de93fb 0x1bba4ffc337059d 0x5dc4ee4a018d72 0x188c19989e893bb)))) (q (q (q (w 0x27a636f86e30492 0x1342501c2870599 0x150c4194a058cd2 0x14444824a07904a) (w 0x2ba504c0cb0d32 0x32c1504a0b8106 0x283e19b89bc941b 0x15ca508c0bf0971)) (q (w 0x1ac0894a13829e 0xc544f84a1581da 0x282e13f8a0a93e3 0x193250bc5551275) (w 0x1b9a225c6530896 0x16c2373c5b10cbe 0xaea50cc4d10cca 0x8a43688683044a))) (q (q (w 0x287631a82149437 0x1a541d089290975 0xe1c11282b8943f 0xc6446e89f09443) (w 0xc2c18d82149447 0x289634a84ba8617 0xaea513c57f0b65 0x28a61038291034e)) (q (w 0x28ae30f862112b1 0x16f2516c6650b69 0x9bc1c24a2f8b06 0x28ce1f884b69463) (w 0x28d645c855511c5 0xaf251bc0dd0571 0x2fc3698a398d06 0x28ee25b84bb0a0e))))) (q (q (q (q (w 0x28f62bf83cb0b69 0xae251fc39b0b21 0x1332520c033006a 0x2252516c3cb145a) (w 0x70a521c5d90ba2 0x1b42522c25300c6 0xf2c2684a478c12 0x250612789409493)) (q (w 0x2502525c05b0b81 0xe1c15e82c30522 0x171433f86ee8587 0x1a1c15d4a4d8d4e) (w 0x1a1c15f4a4f8ce2 0x1aac2e24a518ce2 0x295622c809294a7 0x16f238dc71b001d))) (q (q (w 0x9643284a578d4e 0x170252cc26f070a 0x296e2c185db0d56 0x194a52ec0710809) (w 0xf0c2664a5f8912 0x27ce4f982be94c3 0x298e009801101fd 0x1b5a532c57f0b69)) (q (w 0x8bc36a4a678d5e 0x29ae4ef86ee94d3 0x29b602c805f0151 0x29be18e830d0429) (w 0x277a538c5830b75 0x29ce37a86f10c5e 0xeb421189b50ea9 0xc5413c83868eab)))) (q (q (q (w 0x29d633f85a2936b 0x17ec3684a778d9e 0xe0415e82c30d06 0x19dc37a42c38632) (w 0xe8446746f38de6 0x8b40d346f59136 0x5dc522403b8076 0xee0ba803a845b)) (q (w 0x18da362c6010d89 0xe541f346378bfa 0xfae1ca83ea87cf 0xfa22c2c3990b09) (w 0xe5c25743e9872a 0xf061c983c0895f 0xef21ddc3930775 0xe4c1df43bd8726))) (q (q (w 0x70e0bb81c2877f 0xfb20e2c1770389 0x17ec30d43ed872a 0x69e0ba81a68c37) (w 0x6a20d2c1750349 0x5d44a041a982ea 0x23c606e88f09283 0x181a302c5f30c09)) (q (w 0x5bc0dc46078be6 0xeb61c583ac8373 0xf621eac38d07a9 0xe341eb43d9871a) (w 0x63e0b6818e87af 0xeaa312c5f50c49 0x17d431143ab8716 0x16062fb85808c47))))))) (q (q (q (q (q (q (w 0x64a0c8c16d0321 0x1ec4c7419382da 0x267e350899e931f 0x28f24fbc69b13ed) (w 0x1a5c4e84a3d8b96 0x27fe07b89fe93a3 0x286a522c69b14ed 0x8244eb4a1b8646)) (q (w 0x8461088a2893af 0x25aa514c5f51455 0x1a7c51d496b82ea 0x16960b685a49457) (w 0x3a38cc719001d 0x1c5c00747118e22 0x1c5e39c8200801f 0x80239cc73b0401))) (q (q (w 0x1d9c21142018e7e 0x1cfe3b484228e77 0x108a3b3c76d0845 0x1dc421147698ede) (w 0x1db63c085808847 0x1ada2c0c77f0b01 0x1e7c35b476f8f36 0x1ade3ce86b68ee3)) (q (w 0x1c5a3aec7970eb9 0x1e5c39d47178f2e 0x1dde3cc87768e77 0x1ce2388c7990e21) (w 0x1e6439f47398f32 0x1c9e3ca87268e7f 0x1d82396c7950e59 0x1e3c3ab47618f2a)))) (q (q (q (w 0x3e3c7800e8eaf 0x1d9a100c78f0401 0x1df43ac47678f1e 0x1d8e3be87628eb3) (w 0x1da238cc77d0e31 0x1d4439847698efa 0x1ca63a887288e63 0x1d3a39bc7510e6d)) (q (w 0x220c011474f8ea2 0x10b621680228ea3 0x8a1cbc3970045 0x220401143938726) (w 0xe261c480228efb 0x8a1cac3950045 0x109c01143998732 0x10ce2198022884f))) (q (q (w 0x8a3bfc81f0045 0x21a4011478190f2 0x1e5643680228f1f 0x8a3cbc8510045) (w 0x222c0114799910e 0x1e7643880228f37 0x8a3cfc87b0045 0x20e4011481f90ea)) (q (w 0x1eb63d680229073 0x10da011c7cb0045 0x1fc421b40218042 0x5e00b84368f97) (w 0x1f2a00ec01d086d 0x203c3a84437901e 0x16160bd85848ea3 0xe223bec80d0ef9))))) (q (q (q (q (w 0x5ec1cc43898fde 0x1db60b9876c8733 0x1dfa2c0c1730b01 0x20143c0477f8fc6) (w 0x1e3e3fa878e8f03 0x1e5a3cac7f90f29 0x204c3cc47978fd6 0x1e6e40b879a8f33)) (q (w 0x1e7a3cec7fd0f39 0x200440f479f9012 0x1fc63f388388f97 0x8a3d1c7a30f59) (w 0x1a7c50d40238f82 0x207e0aa89be8f5b 0xa8a41cc2d112d5 0xcdc48048518cce))) (q (q (w 0x21b60c2859490d3 0x614438c96d053d 0x21e617f87dc90eb 0x21ee2ec85d51125) (w 0x22061458289135d 0xafc4f98035034d 0x21d634b88749107 0xb2a443c2ff06c9)) (q (w 0x25ae19b888b81ee 0x195435e82750651 0x1a6c30486d50d9e 0x1834196496d8bd2) (w 0xae415f859d0522 0x17a40ce86a314a2 0x182c247864a865b 0x27ce1a58900937f)))) (q (q (q (w 0xd7a50dc2870541 0x29de17f8a3b867e 0x29e6348868f1145 0x17cc10e844312b1) (w 0x211253dc58f0b22 0x193253ec83b0796 0x2a062f18a7f8c4e 0x26ac378825906a1)) (q (w 0xe8444e4a838d72 0x66c15f4a8591a2 0x22742e988d0950f 0x228c2e9888c9513) (w 0x1a3c34988429517 0x20ec2e98842951b 0x233c2e9889a951f 0x2a4e07b88ea9523))) (q (q (w 0x1a5c14f4a958aaa 0x95c0544a97830a 0xfc15d4a99849e 0x84610882911537) (w 0xe043d6824f042a 0x4fa3d6c2c3070e 0x26b254ec2b90076 0x16424d6c4a1093e)) (q (w 0x199415c8a9f82fa 0x1a5425f84b7017e 0x2a8e4c682a09543 0x1b54369822912e1) (w 0x25c635c86f08453 0x1eb618c869f0f59 0xaf401f822f034d 0x1b5436986830576)))))) (q (q (q (q (q (w 0xa4410882bc954b 0x9dc13682148423 0x261e29e898684ef 0x15ca553c1b1144d) (w 0x14242114aa98a7e 0x2ab614782ca9557 0x12da554c5091551 0x14f42b94aaf8a12)) (q (w 0x25c2559c5091563 0x141c4c24ab58d52 0x2ae633482ca956f 0x1d3255dc6bd0da5) (w 0x2ac255ec3070402 0x8940d34ab18a16 0x114e2298092957f 0xd92560c33706c5))) (q (q (w 0x6c42da4ac38602 0x2b1e2a586e4958b 0x843cb4ac98696 0xb22565c017003a) (w 0x6bc1664acd8cc6 0x5c00e879a959f 0x1bf44b84ad191c2 0x2b5628384b895a7)) (q (w 0xd143714ad78dae 0x2b66359854b068b 0x5b40b9858f1005 0x2b76347859495b7) (w 0x19aa56fc5490ae9 0x1aa437b4ae1851a 0x8ec11f86e095c7 0xe3c1c584b695cb)))) (q (q (q (w 0x8ec11f86e495cf 0x2bae37e893695d3 0x2bb6370861d0ca1 0x2bbe39d87830c0d) (w 0x2bc62f9821d087e 0x874577c5f315dd 0x8e45668ae495e7 0x1c5c3a24acd8476)) (q (w 0x2b9601785948e8b 0x1216242873b0ee5 0x1d6a3b9c21d0c0d 0xe2c01783ab0e36) (w 0x1d6e37c89aa8757 0x17dc2c74af58c4e 0x2be6241885295ef 0x26c257dc6f91569))) (q (q (w 0x2bf60bb85fd04aa 0xb3a57fc6670b69 0xb22580c23b0472 0x1442da4b038476) (w 0x8fc11c8a26960b 0x2c2631388d6960f 0x16c2585c57f0b1d 0x2c3e2318b0d88ce)) (q (w 0x2c4618c83170fb9 0x1d22582c04f1609 0x10fc3b94b138e26 0x2c5e3138652962b) (w 0x2b9258cc57f0b19 0xc6449b4ae5830e 0x11142ca4b1b8d3e 0x1c1c4274b1d8882))))) (q (q (q (q (w 0x1a0c3694b1f910a 0x11145794b218582 0x1dcc3a187889647 0x17d436f4b258be6) (w 0x197c36f4b278bf2 0x2cae35986e29653 0x247c46f4b2d8666 0x2192597c8db10be)) (q (w 0x238a598c6f90e0e 0x2cc659888630e02 0x2c82599c4450b19 0x189c3794b218d3e) (w 0x2cde1ee85ba966b 0x2c1259cc6270bc2 0x118436f4b3b8afe 0x2bda59ec5470aea))) (q (q (w 0x10c1c94af78be6 0x2d0630881a6967f 0x1e025a1c02d03b1 0x2d1600b8021003a) (w 0x288a5a3c1ab03b5 0x170a5a4c3191026 0x4925a5c6a90c4e 0xec0d3813d0026)) (q (w 0x4f60ba8b3e8027 0x22b2565c8611595 0x10fc38e4b3f8a96 0xa043de4b4d8876) (w 0x17cc2fb858c969f 0x2d4e35986e096a3 0x24da5aac62d1355 0x1a7c1918b578c22)))) (q (q (q (w 0x247637c891c96b3 0x1d843b54b5b8d3e 0x189c2de4b5d87b2 0x98c3a04b5f8bc2) (w 0xcf41b14b6184c2 0x5c00e879c96c7 0x16ea5b2c8b70042 0xf7431384db0d0a)) (q (w 0x19fc37b4b678bc2 0x2d2c5b385bb045a 0x8b61ee86ab0c4e 0x1b5a5a5cb2d12b1) (w 0x268c1654b678d7a 0x1c044768a729347 0x9bc4768a6a96d3 0x762535c70104f2))) (q (q (w 0x1e443114b6b8362 0x8b62f0822c96db 0x173455384650b69 0x112a5b7c1b10afe) (w 0x189c53585e10c4e 0x1af43684b718e02 0x2dd62a588e296e7 0x1b425bbc62b0b85)) (q (w 0x2de610a89b10c22 0x1da25bdc01d0279 0x2aba29ec5470a7a 0x845684aaf893e) (w 0x18743724ad191c2 0x2dfe283857296fb 0x8525c0c4710ded 0x15d213cc27904de)))))))) (q (q (q (q (q (q (q (w 0x1bb44704b838906 0x5d415d4b858c02 0x17f45c24b8782f2 0x2e2624187ae970b) (w 0xafa5accb5911d9 0x9e41bf4b8b8d06 0x136c34285c0971b 0x2e4614087b8971f)) (q (w 0x2e4e3e08317170d 0x16124d1c3391345 0x2a6c15e45858bfe 0x2e560d881d69537) (w 0x4fa4edc62d13b5 0x14b44814b97811a 0x13141604b998c1e 0x2e361088b8c9737))) (q (q (w 0x1b4454d8b410575 0x15d254dc6770cfa 0x2d0623f83fb08c6 0x2c0619b8b0106c5) (w 0x2e760b781710599 0x2c32583cb0706c5 0x2b9c4354b0d878e 0x2e8622883bc973f)) (q (w 0x15d256fc47f15bd 0x14c1ea4b0f961e 0x1d163a282669747 0xb225d2c1c503e5) (w 0xb325d3c335036a 0x11742d84ba9836e 0x2c3e5878bab88c2 0x193a583c33b160d)))) (q (q (q (w 0x63a5d6c5e30c4e 0x1aa459c4baf8442 0x2ec62a285729673 0xaf25d9c15b13f9) (w 0x2540574bb581ba 0x23b418a8a20976f 0x1a7c1614a218e06 0x1b3a5dcc7090587)) (q (w 0x18243674bbb8e0a 0x1a9c3138a6a977b 0x2f061d08400977f 0x1952525c0591495) (w 0x180c2c64bc38c16 0x2baa5e3c57f178b 0x18bc537837f0c7e 0x1bf45004bc99402))) (q (q (w 0x2f3629c89fc9797 0x2f3e4da88ed0701 0x20aa5e8c54511d5 0x27f25e9c8210b9e) (w 0xf2c1fd4bd58a96 0x2f6652885a097af 0x1d4e38687530759 0x1f0a5edc1530ae5)) (q (w 0x1a9415e4bdd863e 0x18340d0859c97bf 0x5542a2857497c3 0x278634a89e097c7) (w 0x1dfa5f2c5830b39 0x2d645e440d781ae 0xc7c29789129793 0x2fa61108aee97cf))))) (q (q (q (q (w 0x16425f5c72d0ed5 0x247c4184bed8742 0x2fc629286d497df 0x35a5f9c3a1097d) (w 0x13e425c40d781ca 0x5c416440e589e6 0xb4412344f982de 0xe041778940848f)) (q (w 0xce44444941870e 0xaf4149813c97eb 0x19aa09ec4c70572 0xe441c78bf7850e) (w 0x2fee2a18bb297f3 0x21ba5fec62f0de5 0xe3c1c684e1120e 0x30062a28a1297ff))) (q (q (w 0x21bc435838d1211 0x21cc484c4e509d2 0xa6c59285929807 0xd7c11c821b05ee) (w 0xcdc0aa8a0f06c6 0x21ac43b88370976 0x1a3434e869b0d3e 0xe441c587ed071e)) (q (w 0xd7a602c8850832 0x1b3c17a86f917ea 0x174c2c64bf58dae 0x180c30488770d1e) (w 0x2392603c3910716 0xe344834c0985ea 0x125c2bd4907871e 0x21ba606c7051817)))) (q (q (q (w 0xf6c2dd4c0f920e 0x304e35386331823 0xae260ac5d50b21 0x1bb260bc2d5033a) (w 0x26da60cc6a70c4e 0x1f2260dc38f071a 0x2bc39c813505f2 0x25c04187230156)) (q (w 0x15d423e80a70f56 0x2c43e87ed0836 0x2541af821b04be 0xd8c08a8149047a) (w 0x15ca053c155066e 0xbe433586910a32 0x1ddc39c82e1051a 0x207413280970e46))) (q (q (w 0x52410d823d014e 0xe3c20d835f06c6 0xe44005887d0fda 0xcdc08a84210832) (w 0xb84570400b82aa 0x2cda04bc391071e 0x77c2de40a78d56 0x18b42ae86f28157)) (q (w 0x32c17f82a0826b 0x106e3488287047b 0x21ac348850715cd 0xe2c0c28c148843) (w 0x1082391c6930722 0x1c24442442197fe 0x13bc26685390af6 0x1dde1c7838d10de)))))) (q (q (q (q (q (w 0x301c570c31f0da9 0x14444428b1f0f92 0x5943bb84e510e6 0x100423e80710f56) (w 0xe341f785d907f6 0x2e7c43583550716 0x139c607477797fe 0x1dde3bb88670f57)) (q (w 0xff423e870b0af5 0x3b429c811300d6 0x13bc26884cd02d2 0xe2c1c7838d10de) (w 0x9f44cb43fd90ce 0x221458f87c9182b 0xff427288730a22 0x2e7c25d80bf0f56))) (q (q (w 0xd541c5838f10d6 0x2ffc3bb881d05ae 0x1dde2888b9e87fb 0xc7c36947ab8f92) (w 0x25064a082b897ff 0x30760ce82d10571 0x1b5a60fc599098d 0x1b42610c69d0a5e)) (q (w 0x185c34d86b9063a 0x25c10d8b249847 0x1fb41b1835f0b26 0x1a3c20c83910716) (w 0x25c10d8abc8833 0x25e1b1835f159a 0xe441c786af0cd5 0x309604181128b27)))) (q (q (q (w 0x15ca613c6991419 0x9941b14c2982aa 0xbcc17786f09857 0x30b60aa836285e7) (w 0x18242ce4c2f866e 0x30ce1dd85a09863 0x30d603c82d703ed 0x2c7c444854b0015)) (q (w 0x2c37c88848017 0x2b9c28383fc8017 0x138443543fd8d22 0x1b3a1fec3fd186f) (w 0x20dc1438593180a 0x219c60386d5064a 0x141c28887c909ce 0x21ac348888515ce))) (q (q (w 0x2c1fe884f09c2 0xff616982c28017 0x303a573c165015d 0x11f42b7400b8016) (w 0x2ef634d8bbc980b 0xce443e87ed012d 0x2e0058c02812f 0x1b3a601c19d057d)) (q (w 0x9443254c078b26 0x30e635e8278981f 0x19425b9c60916e5 0x160c2d04c3b849e) (w 0x291e34d8a46987b 0x2f9a61fc33906b9 0x1afc2824be78d3a 0x11b43794c418ab2))))) (q (q (q (q (w 0x164c36b4c4388d6 0x1aac1ee85c2988b 0xa1c19c82ca988f 0x124404680b09893) (w 0x312e192865c811b 0x291a626c507110a 0x1d2a627c6b9064a 0x1fb43a247278e4e)) (q (w 0x5f42cf474590fa 0x3146318864c8fdb 0x194a629c15b06bd 0x310c3284c558c5a) (w 0x58406e813a98af 0x174c273886698b3 0x21bc1c8838b0b1a 0x316e301868f120e))) (q (q (w 0xcbc62ec15506bd 0xc9c427862f0dde 0xbd461387c9063e 0x1be448186d510d6) (w 0x21fc3f786b90d52 0x2214210890910e6 0x317e143890710de 0x2214210869d1889)) (q (w 0xa6c20c4c45850e 0x28ec4e384bb048a 0x21ac2a581550dca 0x21cc1c5838f188a) (w 0x317c44483391212 0x1d1220cc68f18b6 0x1c8c0ae8c458432 0x8dc1af835d053e)))) (q (q (q (w 0x2fe43e486b3064e 0x21cc43f87ef184e 0xce414388851212 0x1a3c62d8c5f1112) (w 0x21bc61b841905ea 0x1a746034419920e 0xc7c3e489cd10d6 0x10644278b1f0daa)) (q (w 0x10844848873071e 0x316c143868f110a 0x25e04b88888833 0x37409d814b16b6) (w 0x10840058127064a 0x106441b868f110a 0x21cc2588776980f 0x316442747779212))) (q (q (w 0x10840058325180e 0x1eac20c8837110a 0x21dc34784e110d6 0x241c437890910e6) (w 0x2c7c0a580968833 0xc94626813b16b6 0x1ddc25d87c9017e 0xa5c270886b173e)) (q (w 0x1084005838b071e 0x221420c890710de 0x8e40e48c448017 0xce44e3815d06ba) (w 0xbd458f829f17ea 0x222436b86cf0d66 0xa1c62f8bf90b26 0x2424439800b106e))))))) (q (q (q (q (q (q (w 0x1064304869b0842 0x1a4461b400b910a 0x2e005890710de 0x167a04bc32f06b9) (w 0x1a6c49544198c1a 0x164e382865c8843 0x1ae430486f90d9d 0xa6433547778d36)) (q (w 0x149437d89028533 0x38c35282be8f57 0x21de0a68a768f93 0xafa484c5070dad) (w 0x35415f4a778d46 0x1bb258fc6a3033a 0x15745aa4b9f8ab6 0x2fd62e785b096ab))) (q (q (w 0x1bfc212848913b5 0x2fe647e82cc93b7 0x7400b80210f29 0x3843ca4c079152) (w 0xa4415d4c2781aa 0x9a44a24c37833a 0x18ac135864c928b 0x7da622c6d5064e)) (q (w 0xf02626c1bd04d6 0x16ea1e0c041098a 0x1aac1f444c58d4e 0x170a62dc5bd0b7e) (w 0x256262fc6270d4e 0x692630c3430692 0xc943e34c638086 0xc7c38386d498cb)))) (q (q (q (w 0x8541938b6698cf 0x314066871a98d3 0x129c06c80bc98d7 0x36647e82ca817b) (w 0x1b3c11982e90429 0xcc0f74c6d8da6 0x22041504033807e 0x120c0a985749103)) (q (w 0x44c04284ee98df 0x3e4567819098e3 0x1d0439e87190e5a 0xb3402984d098e7) (w 0x11741eb4c7581f2 0x31e624e8a4898ef 0x2a1a63dc3c309a5 0x2fb2074c6a501d2))) (q (q (w 0x23ba543c17302da 0x53451d4c7d8a96 0x242425b4c7f85ea 0x241634889049213) (w 0x284a640c5111425 0x32162888c838a96 0x321e24b8167015d 0x133a644c43b0909)) (q (w 0x160c59c49319262 0x5c40b7899a9917 0x323e3078936991b 0xb32648c2f511cd) (w 0x3dc5ce4c9381ee 0x32560d089f6973b 0x280247dc34b11f5 0x13e264bc6270d4e))))) (q (q (q (q (w 0xb4c64cc7e9066e 0x291c13e8b8c9937 0x202c0b5831906fe 0x1fa25c6cc9b0d3e) (w 0x1ae41978b8d066e 0x13e264ec4f9102a 0x30e41bf4c9f865e 0x326c405816b171a)) (q (w 0x1fa25c6cc9f0632 0x2e3664e8b8d191a 0x2e365c686fd1931 0x13e259bc583166d) (w 0x2e365c688150696 0xeea61cc14b06c5 0x1a0426d4c9988a2 0x5a41c24c9b8dee))) (q (q (w 0x327e2e885b2993b 0x136a5bbc1bd16ed 0xc2461b4ca181da 0x15ba651c2d10d46) (w 0x23b45184ca587e2 0x26d65e789b513e2 0x7da518cb8d1021 0x2ec25c6c27d0bc6)) (q (w 0x174c5434bcf8a0e 0x2a1e51887e50d32 0x1f940b681710545 0x14ac3694ca79462) (w 0x32ae34084c69953 0x342656c62f14dd 0x3400283050e4e 0x15ca002c1ff03f6)))) (q (q (q (w 0x19844db400d8a86 0x15d20fdcb3d08ba 0x172453241ff88fa 0x299617a8ab68e4f) (w 0x14c455bc0430775 0x1a6c36a859d0b36 0x32c60b08382995f 0xbd412f83570fd2)) (q (w 0x19fc6574357865e 0x1efc14f82f5148e 0x200c3048ca70196 0x139c3fb87f3150e) (w 0x1fec0b6817109c2 0x28c43f28693173a 0x1f943498ada994f 0x123c32a4adb9462))) (q (q (w 0xcbc4b84caf8c1e 0x20541978ab49967 0x1fec0b78c8d137a 0x323651887e5173a) (w 0x2dcc0b082790705 0xbd440187bf0d36 0xa7c543832f0196 0x32343f484f90546)) (q (w 0x5b4405816b02e2 0x1fdc51887e50d26 0x1fec27387f309c2 0x2a1c401416b973a) (w 0x2dfc32e480b8bd2 0x1fdc543880302aa 0x14e45ce87fb09c2 0x75a3fbc2f502d6)))))) (q (q (q (q (q (w 0x202c3df87e106ae 0x329c2e3816f0196 0x1a4c0b6829f0546 0xd5e0b88a310fca) (w 0x14099812d0ae5 0x14e43fb84f906ae 0x204414f82a302d6 0x28c43f2869302da)) (q (w 0x1d741ea400582e2 0x16d42d9878308ca 0x75c2c884430ee6 0x1f844018adb100e) (w 0x1fcc2f685e70bc2 0x5b4004816f000a 0x1f943498b9d02e6 0x204465385c71462))) (q (q (w 0x2618f8972800b 0x1fec00284e50ffd 0x266c3f44005973a 0x5bc37c8707102a) (w 0x16408800502e2 0x16020b5c0bf125d 0xe443b6416d8722 0x5c622783c082df)) (q (w 0x325a0b9c6fd1845 0x38c61343578df2 0x2638380088723 0x2cea1e0c5c9144d) (w 0x1a6c5b944f98b92 0x1d7637c8c4e8b03 0x31623b6c5e31899 0x1a8c61b4773862e)))) (q (q (q (w 0x1f8616a8b1e8f7f 0x21b23f2c5e316ed 0x10c44ed47e98d2e 0x1fde59889168fe7) (w 0x2a8a3fdc6fd1071 0x1a9c5b847ff8d32 0x1c7634a871c9007 0x2a6a403c6951699)) (q (w 0x1a7c552480b8cda 0x205638089b49023 0x4f241cc70116b1 0x1a7c5bc413d8d4a) (w 0x245e3808bc890db 0x170a4dac5e31889 0x1f822dfc5bf0cf2 0x173455345c38526))) (q (q (w 0x276e3498a1a8fc3 0x201a401c42b1005 0x1a7c48b4807887a 0x17442ea88c8922f) (w 0x289e0c2892e9437 0x26b46358aab096d 0x1004240847f00da 0x28c600280cd07f6)) (q (w 0x2a1e284850f0845 0x15fc0c286970b21 0x2a8e2958c4a9537 0x1b545908681183d) (w 0x39c192852f0da6 0x2a9e0108b7a954b 0x79420686530c62 0x11440d383bd03d2))))) (q (q (q (q (w 0x131c15e82150086 0x1af435d8175045e 0x1b5430086810d06 0x39c192896f1642) (w 0x2f4a0f2c69d0a5e 0x172454d41e99486 0x1ac414c84ba9537 0xa40258aef135a)) (q (w 0xfec200843f0442 0x15fc2c685910e4e 0x1fa214cc0050b92 0x174c43a89e114ca) (w 0x2cc58289ae94cb 0xa8c14f823b05ba 0xa1c4de82cd03ae 0xa7a4d7c0050362))) (q (q (w 0xa1c4d781d70436 0x9c15149af8362 0x7640058287135e 0x6c42e68697135f) (w 0x1f842fa81850afe 0x1e363c686249557 0x1d4a56dc18d0545 0x1bec4d54753800a)) (q (w 0x2cee37f8c0a963f 0xb325a6cad50d9d 0x14ac3e34b598362 0x1aec291896e96e3) (w 0x2dde2c2868a96e7 0x2ada5bcc4510da9 0x1d145894b7b889e 0xb223a2c00504ce)))) (q (q (q (w 0x16ca589c2dd05be 0x8fc11d89ef93de 0x220c03c8396847f 0x220e0ba8689006a) (w 0x15fc5bfc3cb0b61 0x2d164668b44973b 0x2f2630883230da9 0x2f4e33286590971)) (q (w 0x2ed232cc65910a1 0x3ec3cd485185aa 0x17544194bb581fa 0x151454988ac9817) (w 0x307e44e893509d6 0x23d42a2870b118d 0x22ec2e288d9183e 0x44c07680fd00ca))) (q (q (w 0x85403c81bb04b2 0x66c0ca82ab0f36 0x19f4169881711c2 0x307e14882930d0e) (w 0x16d2611c70911c5 0x136c5e98539194a 0x2f4e25f83ef09de 0x241444e84e71175)) (q (w 0x308c463851117a6 0x18c03385c711b2 0x7bc0fc81ab037e 0x255c3ef879b00f2) (w 0x2fc06e80e101c6 0x1a241498c1f0572 0xb4c1be82970cfa 0x2f4e283857692af))))))))) (q (q (q (q (q (q (q (q (w 0x307e35484a909b5 0x3c4611c28f0599 0x1c3439280ce984f 0x8640c94c37800a) (w 0x11422b8090988b 0x2f5c46b40458982 0x194423e88b91136 0x2d242e381bd04aa)) (q (w 0xe6c1dc83b70c36 0x7bc0fc8045098e 0x1a940b2837706f6 0xc5c18c831500fe) (w 0x13ac071819b0572 0x138416980e90d12 0x235c2a188f4808b 0x7ba048c89b1172))) (q (q (w 0x27c44a280e984aa 0x298c08943b78bfa 0x38c03f84e1008a 0x14d4263404585a6) (w 0x109c21983930983 0x186e13e81ee8a6b 0x1a24149853500c6 0xc6435282bf02f2)) (q (w 0xef42634a63862e 0x1b14214850117af 0xc643528601102a 0x151445d45018612) (w 0xc6444d46c58a96 0x151445b88149897 0x1ab45bb4c4d8d8a 0x23745a488150eda)))) (q (q (q (w 0x138435285010632 0x298c15481750202 0xb4c02284eb0206 0x313447a42a981c6) (w 0x312c2f188b911ae 0xe5c031827d186a 0x298c0ba82a9094e 0x13ac02282d301c6)) (q (w 0x404076831909c2 0x1b1447a42a98206 0x1bbc44c88b711aa 0x17141bc8369128a) (w 0x14d4031806503de 0x1a0c0bc8689076e 0x67415f8a510cfa 0x3b408182a90b86))) (q (q (w 0x11416980e30d4a 0xc2418c84e109d6 0x6ec5a44065862e 0x1e4089837703de) (w 0xafc0bc86890a6a 0x38c35285c3033a 0xc5c18c804505a6 0x1264328410380ca)) (q (w 0x27c421584310bf6 0xddc1bd81ef0376 0x1e408983b702ca 0x5e434482930a6a) (w 0xb4c07186a5057e 0xc2418c84eb008a 0xc6446e42a9862e 0x3dc47a88d686f3))))) (q (q (q (q (w 0x17141dbc6c50632 0x97445c889b00c2 0x14060dd83190dde 0x1a42dc847107cd) (w 0x6ec61a850104b6 0x19ec3408685072e 0x18c41f3806888e3 0x13fc5eb450184b6)) (q (w 0x226a2dcc5630852 0x16e437988b9076e 0x1a94280825d013a 0x14d43b681bb0632) (w 0x138427586a508e2 0x25144f883170632 0x5d4184804506f2 0xdec1b581030552))) (q (q (w 0x38c03282d30226 0x10a42818bd6813b 0x2f625380bd0246 0x11407186a5013a) (w 0x19418b830909d6 0x1a9405e409d8206 0x1a944418534817b 0x1302091c17501c6)) (q (w 0x2f40914379877a 0x40c154809d00f2 0xc64184831700ca 0x13ac02282d301c6) (w 0x17ec368837880cb 0x91c0b0842b086a 0x1a243418c1d008a 0x1a9407182d3057a)))) (q (q (q (w 0x2f638388dc813b 0x27603284eb013a 0x20c505864703ed 0x24604889568207) (w 0x131c2838bdb0f75 0x1a2460e84eb077a 0x1c1c35280e3057a 0xb4c27087010d8a)) (q (w 0x44c07680908247 0x48c21380790eda 0xdf44ce82570206 0xaf41498b8709d6) (w 0x9f435280e305a6 0x24627087010e0e 0x1eec2ba84831135 0x244081c14b02ca))) (q (q (w 0x11438387010d8a 0xa4410a84e109d6 0xae40ca809d057a 0x1943528b8701c6) (w 0x10bc1bc409185a6 0x14d403483e7084a 0xaa636285728247 0x1db409189670a0e)) (q (w 0x40408688ed04ae 0xdfc38a814b02c2 0x27410a8091048e 0xa4c148819504fa) (w 0x2e1c15c86830d12 0x1a940328c1d057a 0x13ac02282d301c6 0x155463d406589c2)))))) (q (q (q (q (q (w 0x23b412b88c700d2 0x2460dd88011186 0x155404ec34b1325 0x1c04463412381ee) (w 0x242184c37f0246 0x231438383870202 0x85403c80f70612 0xa440ca87cb128a)) (q (w 0x1a9415e82b90526 0x230c02282d301c6 0x19427088af1002 0x11418c88c4808b) (w 0x54c3d0404580ca 0x17f450e4065829e 0x181a048c6a70b8a 0x196c2c8858d0442))) (q (q (w 0x843d143098cca 0xde63dc801d002e 0x136a1bdc52b0dad 0xb3a1dbc6a90ab6) (w 0xf5a1f3c34b01ee 0x174c1fd44258eca 0x15d421e85728853 0x11c600289e8885f)) (q (w 0x29ea253c0051451 0x1438644c1800a 0x3e002800e8a03 0x26b229ac0050e21) (w 0x1438d45b9800a 0x196e00287128c8f 0x1d02386c0050e31 0x143a14711800a)))) (q (q (q (w 0x1c66002873c8e27 0x1ce238bc0050e2d 0x14100471b800a 0x1ce60028b4a8403) (w 0x2d8239ec00512b1 0x1455e4741800a 0xeae00283aa8e87 0x3182441c0051649)) (q (w 0x144404957800a 0x25660028c6a9103 0x158a002c00518e5 0x11fc39e499389fe) (w 0x1c3439a81b8935b 0x27a63b387788e6b 0x2cda4f8c33f18b9 0x1c343884a1d8bba))) (q (q (w 0x22c40c288249453 0x29ee04181ee94c7 0x1eea55ec1ab03dd 0x108a592c89b0906) (w 0x140438f4b3792b2 0x644386872e8e3f 0x2d862bf8bec9697 0x8400b801d0f95)) (q (w 0x12343254b779186 0x191c2114bd78c1e 0xd94198874097b7 0x199c2d94c4b86be) (w 0x113c5bc4c4d859a 0x1b5435d853296f3 0x6141514c4f8da2 0x31866568bca98b3))))) (q (q (q (q (w 0xd60fb803503e1 0x1ae4500866d0d9d 0x27ae0bb89ea98d7 0xb45a54c738b7e) (w 0x13325a5c29f0542 0x5ba2a8c551078a 0x32361e583cd12b2 0x325e3498189053d)) (q (w 0x1aac0df83e50b81 0x329e0598c36994b 0x15dc25c847f0b71 0x1daa656c39d0746) (w 0x8f229dc5410a76 0x1aa45c2423d8d32 0x2f6a65ac01715a2 0x1c45c84cb7873a))) (q (q (w 0x32ee13e882e9973 0x32ea65ec1c30b89 0x2d1c2de4cbf8baa 0x16725a3c5ff0bfa) (w 0x17ec215859b156e 0x6ac2de4cc18bfe 0x33162ec8cba9987 0x2e42663c32f1201)) (q (w 0x1a743684b918906 0xfa2664c5fb0c02 0x19b42dd4ccb80b6 0x192c20684090b36) (w 0x32fc4668cc51132 0x17fc2fd85fd0b8e 0x333666388b68813 0x17842ff85fd014e)))) (q (q (q (w 0x334603881dc999f 0x97c0c2828106f2 0x334e21a84310856 0x3304038866d168d) (w 0x97c14085db06f2 0x226421a84310856 0x72c0b58112968f 0xa1c16589bd01da)) (q (w 0x2d1c466416b80d6 0xdcc20484b119a6 0x9f44178ccf1132 0x33362708ccc968f) (w 0x772667c5db0b79 0x33344544cd3830a 0x13ac44c4b47968e 0x28541654ccd80e2))) (q (q (w 0x20bc0be828503ba 0x38c02282b9057a 0x13a4352837104be 0x2d1c424832f06da) (w 0x10261b9840906d2 0x17fc2fe81e70155 0x16f403385ba8157 0x33562ff85fd142b)) (q (w 0xaec66bc69f11b9 0x78c41781d702fa 0x171c424825f0356 0x336e66b868a99b3) (w 0x33642e283e5095e 0x17f4300801919aa 0x12be42485ff086a 0x102c1f484d519b5))))))) (q (q (q (q (q (q (w 0x17142ff84310c02 0x13562ff85fd0b7a 0x70a66cc0dd0fb5 0x12bc10784d504fa) (w 0x21241b683690812 0x1d841eb44af968e 0x1b4446e44d58ed6 0x1804257866d19b7)) (q (w 0x12be1b483730bf6 0x84c10786db06a5 0xf944a985c499bb 0x22da4a9c5ff0bfa) (w 0x14e44a98cdf9526 0x22a41978cdd170a 0x19f41b982850812 0x136465e4409895e))) (q (q (w 0x38415c81130156 0x29042ff820f0bfa 0x10243a883690cfa 0x2d1c42484af0526) (w 0xfa21b8c36d06e2 0x70c2de85c50816 0xdc407082b90156 0x19f414984090ea2)) (q (w 0x17f45a38849095e 0xdb42ff8431041e 0x6c451e437186d2 0x180434f86d08813) (w 0x14e4549440b8bf6 0x13660d882c8895f 0xda44a9c40b11b9 0x6c40ed436986e6)))) (q (q (q (w 0x32f614384d8968f 0x20ba664ccc911b9 0x2354197827d197a 0xda61b4884906e2) (w 0x22621b8c5d11975 0xa041bc825f19a2 0x5f421584350862 0x32ee2fd85ff0b3a)) (q (w 0x32ea668c5110aed 0x17f42cd864b081a 0x103641785ff0bf6 0x179c44c8071168d) (w 0xde4417825f081a 0x10ac21a84310502 0x5f45ca440d86e2 0x97c20686490b3a))) (q (q (w 0xdc441785ff0bf6 0x10362a5856e86e3 0x23341b8869b11b9 0x1bcc354856286e3) (w 0x14e466f4cbb8dde 0x180437786f30d52 0x2d2415d4cdd8bfa 0x5f40c2884905a6)) (q (w 0x6c4107825f03ae 0x1734377866d0cfa 0x18042fe8369105e 0x2d1a66fc70106e2) (w 0x97c27388991972 0x2d941b8882f0b9a 0xdc62158431086a 0x270a65cc4e51185))))) (q (q (q (q (w 0x6c41f34ce18362 0x20bc1b88cdf11c2 0x1bf4205437184fa 0xf9e10788dd1692) (w 0x109266fc6a70ddd 0x2e4444c44258c8e 0x237461087da9723 0x83c5a4840a9843)) (q (w 0x1c46694ce391ba 0x17842ed8899168a 0x10d4218842b0b8e 0x2334336859c99a7) (w 0x6ac0be81850b7a 0x331403881db03ba 0xa041bc85fb04be 0xdc446a827d105e))) (q (q (w 0x10ac21884350bfe 0x318c2cd4ce58bfa 0x17ec1048ce78b3a 0x48c4704ce98bfe) (w 0x22dc2de86a719d7 0x17fc6728899014e 0x33961b888d50bfa 0x19b4676ccd50385)) (q (w 0x5f40c288cd0b3a 0x97c67281ab03ae 0x9f441785fb041e 0x33962ff837111aa) (w 0x19b4676cced0b79 0x339465f88cd19d2 0x235414b820f04fa 0x32fe2fe85ff06e2)))) (q (q (q (w 0xde2672c2871925 0x10ac12f828119a6 0xdc446a84350862 0x133a1bcc82f197e) (w 0x1a9c5e54cbf81e2 0xde613e837899d3 0x1bbc37b87030ac5 0x180409188e10d4e)) (q (w 0x132421a84310bfa 0x354070875099df 0xda467788b699e3 0x13941b4c37111aa) (w 0x1a8c2ed8cc099df 0x2e441fd83a1119a 0xf0c2588cef1186 0x226466283791092))) (q (q (w 0xdc446a836907ba 0x331627088a89723 0x1ee21b4c3691722 0x44c0ed8165199a) (w 0x171c417806300b2 0x16ec0d581e30386 0x17fc10785fd0b8a 0xda41b888d504be)) (q (w 0xde442480e305a6 0x19f45a482bc9723 0xb4c35280e31722 0x2e4610783791092) (w 0x141c666c6d711b9 0x2d2415e80bf0972 0x1aac45b8691093a 0x83c300866d0cfa)))))) (q (q (q (q (q (w 0x1b5a677c2d30bf6 0x338c384869f0a66 0x10d4215860111ba 0xe844664cf38bf6) (w 0x3745c88cf299eb 0x83c5a483791092 0xae267bc3791092 0x5f467b811306ee)) (q (w 0x1642e3882f03ae 0x6ac0f181c300c6 0xb4c67785c50b76 0x83c2fe83791092) (w 0xdc446a825f0bfe 0xda65c888a906d2 0xb021b8c14d12e9 0x22da1bcc35d05ea))) (q (q (w 0x16ec5c8c6ab0246 0x192c37f88e10bfe 0xa0c2fe85fb092e 0x33be107820906d2) (w 0xfa25c8cb9111c1 0x33de21884c909da 0x33dc67cc4e5116d 0x1bfc6778b9119aa)) (q (w 0x17ec2fe84970c96 0xda410782090506 0x33be1978c2c99ab 0x268a67bc0f709a5) (w 0x97c4d44cfb81ee 0x218466a88c319fb 0x33b266ac8e106d2 0x17fc2fe8cd50d4e)))) (q (q (q (w 0x254c4244cd5841e 0x97c1b2888705ea 0x19240a6836910c2 0x221e1b4886119aa) (w 0x2f6a664c2f51991 0x2cc21e84f308be 0x12dc26684d107f6 0x17c424e83a10976)) (q (w 0x14543b54ced90fe 0x17c432d8c370a1a 0xce44704cff90fe 0xa3c0d582cb0122) (w 0x203c1048c2701e2 0x2372680c5ff0426 0x340467f8d0394ca 0x33b425d84b7078a))) (q (q (w 0x1b41d0868f093a 0x25bc46e4cff80de 0x180428388870fb6 0x337a443ccd50c92) (w 0x266c16488e1065e 0x212444389e10cd2 0x17140d581d7030a 0x180467f88b70d56)) (q (w 0x171c12f85ff0bfa 0x21842f088990c92 0xda466a85db119a 0x2fc1bc4cff905e) (w 0x19f447084bb0672 0x24442485b90cda 0x61422e88070b8a 0x6ac0d7817d030e))))) (q (q (q (q (w 0x76c0ee8401080a 0x84c40785fd19fe 0x97c43f85ff0be2 0x20bc34788610b8e) (w 0x23342f088990742 0xda41048cd50bb6 0xe8444384b686f3 0x22642ed88cd0d1e)) (q (w 0x221e4248cd50bc2 0x17c42dc847f1971 0x33fe037806d10fe 0x22dc67f8d03110d) (w 0x1b4037880719da 0xde41e1840107f6 0x226432485c70742 0x176c466868f0bc2))) (q (q (w 0xa7a1bcc82f19aa 0x221e14381851992 0x30fc470809719bd 0x192412f85fd0c02) (w 0x25e1b48cd510c2 0x212404b82f512a5 0x1a3c1bc88a9110e 0x335432485db119a)) (q (w 0xde62f18097905e 0x17ec300869d0d9d 0x233449c859c910f 0x17fc2fd8213041e) (w 0x97c4d488e092a7 0x33261b488611186 0xae24fcc9f90591 0xbd40ad884919b2)))) (q (q (q (w 0x7841ae8363137a 0x2ac2de832f0356 0xde466486a70dee 0x17fc2fe86011186) (w 0x25c1b4886104be 0x1a9c58f88dc8157 0xb3a055c0ab0bfa 0xce44fc83630286)) (q (w 0x97c0d580ab11c2 0x2e42055c36910c2 0x17f405585bd0d4e 0x2ae04b85e30bfe) (w 0x2184266866912d5 0x2ac1e1853906d2 0x230a5c8c3e5116e 0x2ac12f855b185e))) (q (q (w 0x2382664c36910c2 0x218466489a5934a 0x6ac055853906d2 0x1aac2fe85ff0b7a) (w 0x10c45c883e906f2 0x17f41bc85be9723 0x78c26289a486f3 0x17fc2fe83790356)) (q (w 0x14e404b836910c2 0x13ac45440978156 0x22dc1e18539138a 0x25c5c880ab07ba) (w 0x2ae17e8c96812f 0x30820f1ca3f098d 0x17ec30082f505fe 0x269628384b686f3)))))))) (q (q (q (q (q (q (q (w 0x1b524e2c29b097d 0x218251fc52b0e0a 0x1bba5c8c369067e 0xcbc5c888e10dfe) (w 0x23725c8c5fd0c02 0xbd417f87db147e 0x97c2fd8b9106ba 0x30b251fc36910c2)) (q (w 0x230c1b4886104be 0x1a8c4a94b91947e 0x132c1674953919a 0x308666b88488997) (w 0x25aa64bc02d031d 0x88c2c74cc9850a 0x5443dc4cd5843e 0x97c19b836304fe))) (q (q (w 0x2e7a66bc36910c2 0x2e7e2fe86010d52 0x33b617b82fd0e25 0x3012670c5cd19c1) (w 0x2bfc4cd4c058a0e 0x191c3b24cff8362 0x340e38288dc9a03 0x17ec14184970c96)) (q (w 0x230c10782090bfa 0x2182682c36919ae 0x33f6682836919fa 0xda4430825f19dd) (w 0x125c37f864a99df 0x30ba682c5fb0bfa 0x238468288c304be 0x82466b828319fa)))) (q (q (q (w 0xa0e1b48861041e 0x336203ac71f00e9 0x33bc65d471f82b6 0x10d421885fd0c02) (w 0x34c3a84cbb8aca 0xa0c3248cba99af 0x336632482829977 0xb22677c0f711e9)) (q (w 0x212257fc1b115fe 0x1b44205866d147e 0x17ec300835d05ea 0xda4430833704be) (w 0x237465d88c319b2 0x269e0d889a6947f 0x32ee336867d0575 0x32e266cc1b113f1))) (q (q (w 0x28fc470825f1352 0x241265cc36910c2 0x38c3ed88a90262 0xbd415e80bf01ba) (w 0x218412f836306ba 0x308465c88b706d2 0xa0c0f68b911092 0xce404b8cb90d5a)) (q (w 0xda44308a3f11c2 0x33fc26589f883db 0x20bc265c1b10672 0xa0c2e381ed0d5b) (w 0xda4430809711aa 0x32e445b8a3f11c2 0xa0c2e386ac83db 0xda4430809711aa))))) (q (q (q (q (w 0x32e445b8a3f11c2 0x1ab60a88364812f 0x1ee41b4886104be 0x336a04bc09704fe) (w 0x1804324809705ea 0xa0c0f686750bf6 0x7b60be829e812f 0xa0e46e869f0dad)) (q (w 0xa721b4c3390dc9 0xc5c3ed4a3f82fa 0x18603083ea9723 0xa82610c03f0349) (w 0x254c4174cb985ea 0x16445d7858c92a7 0x336e14682c8975f 0x33f62a3861f0dbd))) (q (q (w 0x1d02682c4f90e19 0x98c0ee4d078e1a 0xea42c84d098302 0xf4c3934d0b830e) (w 0x2ccc2bb4d0d8366 0x2d4a687c481073e 0xc941bd4d118666 0xdee2fd86010d3e)) (q (w 0x196a689c5110fb5 0xb3468ac719035e 0x346634d86d69a2f 0x235268dc1b117f1) (w 0x14944434d1d8362 0x347e2878576910f 0x168a690c54b11c1 0x348e2ff85fb0d36)))) (q (q (q (w 0x1cca692c0530c8d 0x118c1fd4d278e36 0x349c0dc4d2988be 0xcf419987109a4f) (w 0x1ee40ab835e9a57 0x1944205849705ea 0x25c2fd85fd0e0a 0x218419f837b0fb6)) (q (w 0x23743848ce286f7 0x338e2aa8cfa8817 0xdee205837b11b9 0x102e2ed8cf50801) (w 0x334c20183cb11a9 0x22643dc826500e2 0x194423e8493092e 0x17ec2fe87050c9a))) (q (q (w 0x16bc14c4cd3812e 0x15441d08b7f147a 0x226424e88d50afe 0x124c45485e3119a) (w 0x1944443882f0bd2 0x17f43828cd30c9a 0x25c43f85fb0be2 0x23741bd88490d26)) (q (w 0x230c67c88c310c2 0x1c242958ae08533 0xdec4ed884899a7 0xbd41a9838299f3) (w 0x334c3ed80cb19f2 0x83c38488871152 0x1b6c04b85fb0426 0x23740b4837b1092)))))) (q (q (q (q (q (w 0x221e1a58cbc86f7 0xa66461837b0531 0x84c107835119b9 0x238427488a90dfe) (w 0x23841f382991186 0x50c1af437b8532 0x2124434886099bb 0x6c46494cf986f6)) (q (w 0x18046638cdf11aa 0x324e14387030bfa 0x20bc16b8cc70709 0x33e40b487031926) (w 0x230c04b837b1092 0x2e7a1bdc29911c2 0x23841bd88b70dfe 0x254a14cc8c30532))) (q (q (w 0xdee2e385d90ba6 0x19324a9c219053d 0x25c2fd85fd1a06 0xa6614c85c71186) (w 0x12542ba815d0f71 0x26b224ac29908fa 0x230e1318261085e 0x1cf24d6c4830f71)) (q (w 0x27f44544b9f88c2 0x31ec0484c938fb6 0x203c10481ab058e 0x25aa163c5ff0426) (w 0x203e2a280f711fa 0x7e40f785e30389 0xa64407886098f7 0x6c416388d499f3)))) (q (q (q (w 0x3dc5fc88fd0596 0xb1e67582990a8a 0x22a45e8c0f717a1 0x33e4163882f008a) (w 0xb1e14c85651092 0x2fe267cc80f0531 0x158c3794cfb81ee 0x159421a84310bfa)) (q (w 0x218466387010532 0xb1c67584c919f2 0x90412485b2858f 0xcdc62e829899d7) (w 0x72414f4cf990c2 0x340e143835d137a 0x44c27080370775 0x2e441be4d2d8856))) (q (q (w 0xa6404b814b02b2 0x2f43284b9185a6 0x2e442ba847d1a5f 0xa6404b85fb0bfa) (w 0x22a464087da9723 0x5941be84e1062e 0xa6404b8b910f72 0xb4c5c8c2c7116e)) (q (w 0xd1c0a08d169a63 0x21fc2f880c50682 0xb1c45b8cc5050e 0x34ba0a0c849105e) (w 0x11f404b85fb0bfa 0x34c414c81410aea 0xa7c0c1817f065e 0x2124349828713b6))))) (q (q (q (q (w 0x20bc67c832f1a62 0xb5c1978b908283 0x1ee25c8ccf90282 0x226468bc08318de) (w 0x52c27381131a5f 0x3092699c0bf0532 0x226424187b902ca 0xa64699857509ce)) (q (w 0x7ba612c0bf05ae 0xb343a881ab00fe 0x25c07680fd01f6 0x276c14f817d184a) (w 0xb5c16388b7050e 0x21243498cf90282 0x34c467c41419722 0x30962ed88cc9723))) (q (q (w 0x17142de83c30815 0x6ac0d888d50d56 0xb1c45b85ff0bfa 0xf9e1f383528817) (w 0x33e45c88213041e 0x14445f989389723 0x37408487db03de 0x25c109820f017e)) (q (w 0x27f43ed49398532 0x34ce14c814b02c2 0x120c2e18cf50809 0x20c03c87b90ea2) (w 0x33d614c806b00fe 0x6143558c250b79 0x32f414f81ab11aa 0x17fc2fe8287137a)))) (q (q (q (w 0x309634982c7116e 0x3092696c4e71a59 0x2e44424882f0282 0x139c69781ee984b) (w 0x26f414f81ab02fa 0x22dc14c8097050e 0x21243498141058e 0x33e461282d71722)) (q (w 0x37438f8c928283 0x1d0a5c8c29901c6 0xd8c4fe821b04c2 0x309641782990be2) (w 0xa6420581cf1859 0x3092649c337105e 0xa646498b1302aa 0x30a2612c3370282))) (q (q (w 0x30946624c938a0e 0xb1c45b84e71132 0x2a842838282984b 0x226427088a90742) (w 0xb1c45b85fb0c02 0x2e4460b84e7119a 0x50417a82c7116e 0xa0e4248c2505aa)) (q (w 0x1804339849b15ad 0xcdc65e4ad78bf6 0xe8432c89d09723 0x139c45b49d1830a) (w 0x8e439e4c25858e 0x10bc1b1850908fe 0x21fc2f885730aea 0xcdc4de81550532))))))) (q (q (q (q (q (q (w 0xb1c45b84e71132 0xde445482f705fa 0x218414182990282 0x83c1f38d308507) (w 0x23721bcc2830426 0x10ac30085331a32 0xa642b285fb086a 0x2f41c143e785ea)) (q (w 0x50417a8097065e 0x15ba454c2831a66 0xf0c51884b507f2 0x72c35585c5125e) (w 0x32f40d5840b11aa 0x309444c88a9137a 0x21fc2ff85f10bfa 0x1a4c14c82c7116e))) (q (q (w 0x267a454c3791092 0x15fc4d74a318bce 0x22a466249af830a 0x22a616388b7105e) (w 0x120c0698d130add 0x20c03c87b90ea2 0xcc497817d03de 0xce14c8097017e)) (q (w 0x22640198d170225 0xcbc4de81ab09ce 0x22dc04b8d3306fa 0xbd4163829905ae) (w 0x22a41bc88490282 0xb1c45b8cc50506 0xcbc699837c8067 0x50417a80970596)))) (q (q (q (w 0x3b414188a905ae 0xde44248033050e 0xce16388b7198a 0xabc15985331999) (w 0x10d4215860101ba 0xa6425885650bf6 0x1a2c3548d208283 0x17fc30084ab0526)) (q (w 0xcc16388b70532 0x23341cd8d228507 0x13c6538bf3097e 0xa1415382cb0592) (w 0x24a2153c84910fe 0x23344f082af8742 0xa9c160817d0346 0x49c2838691004a))) (q (q (w 0x212434f86d70a66 0x12c421586010bf6 0xa9e14c8565086a 0xa141f28d1d0591) (w 0x17fc300868b09b6 0xcc29c82c7116e 0x30dc6538aac8567 0x126c56b84b70746)) (q (w 0x49c283869110fe 0x212434f86d70a66 0x12c421586010bf6 0xde614c8565086a) (w 0x76433483f5096d 0x5f40d88cff0592 0x1aac16088e111aa 0xde4159867d0d52))))) (q (q (q (q (w 0xa0c1538751008e 0x180434f86d70a0e 0x309444c86910bf6 0xb1c45b83370282) (w 0x218441788dd1092 0x1f6c19288dc8283 0xa6417a835f02b6 0x44a153c3371092)) (q (w 0x102c03581cf1872 0x73e19b8c251132 0xa3c036806f1a0d 0xb240ec81d7051a) (w 0x17c415c817d039e 0xcdc612889910fe 0x144465684be8567 0x33c438f87db008e))) (q (q (w 0x50415980bf01ba 0x21246128899054e 0x1a44417887f0be2 0x335a0a0c29910c2) (w 0x57461542a781b6 0x8f433489cc8567 0x1aac1f285c486f3 0x6ac0e788d5054e)) (q (w 0xb6419b89bd197a 0x50414b83790fb6 0x22dc2ff85fd10c2 0x50614c882f058e) (w 0x1a243a8805b09b5 0x1a8c15e82830cfa 0x44c15c8a41034e 0x8240b0831701ba)))) (q (q (q (w 0xcc29c82c7116e 0x26b42bb41cf85a6 0xa0e14c814b02ca 0x22dc2fe860115c5) (w 0x18060198539058e 0x1c7e01982991a42 0x73c5a484b119e5 0x2e120e7c141041e)) (q (w 0x5ac355836f0a96 0x32f444c840b11aa 0x22dc1978c25137a 0xa640198539058e) (w 0x212441781610e3e 0x23320a0c141039e 0x24bc150818507ce 0xa1c0a087db0196))) (q (q (w 0x12c434881cf1092 0xb1c45b8cc5105e 0x23841a886008283 0xcc109820f0a96) (w 0x120c5e9416b8532 0x83e34d859c839f 0x374109ccf50225 0xb5c0b084e71132)) (q (w 0xb1c45b814102d6 0xcbc0d589bc86df 0x5f41be81ef0817 0xa1c150892f05ea) (w 0x25c05f82a700f2 0x168a153c16105ae 0x23343368cc103d6 0x10141e183a109b6)))))) (q (q (q (q (q (w 0x1d4424184ab0806 0x1fc04180790f72 0xa9c696811300d6 0x139c44c836f1092) (w 0x22dc2ff85fb02c2 0x12c40198539058e 0x5ac16b82990d22 0x29b403241eb8282)) (q (w 0x139c44c8939195a 0x22dc04b887f0be2 0x12fc0a082d7058e 0x1a443ed8511017e) (w 0x33c4023816b0532 0x82421580e10126 0x84a104c10703d6 0x82427388990506))) (q (q (w 0x5ac16b82c7116e 0x7ac3ed85110282 0x139c44c41418532 0xf9c46683a10413) (w 0x22dc14382a1097e 0x14442588691058e 0x50442480cb0532 0x22dc66281eb0fb6)) (q (w 0x1c0465a4141858e 0x3f407d87510a72 0x238421a842b0862 0x5ac14c80330a96) (w 0xce16388b70282 0x29c45b85450929 0x176446a88990c9e 0x17ec2fe882f0ba2)))) (q (q (q (w 0xcc2e380970bfe 0x203c45b40a78532 0xdec10441418532 0x33432d416b8066) (w 0x826273814083d7 0x173c46a8ca518b5 0x26f40d582091132 0x50419b816b1092)) (q (w 0x17fc21885fd014e 0x1932053c0330b8e 0x25c2fd85fd017a 0x24ba019c0330b8e) (w 0xcc430409782fa 0x14c0ed4033814e 0x34aa053c3d7009a 0x31da05ec3650602))) (q (q (w 0xc9465441419a02 0x2ccc25b416b8e0a 0x11943124209874e 0x13dc33542138e4e) (w 0x1d9c3bc85168507 0xa9e20e85168533 0x15da163cc770999 0xe9c25b436f900e)) (q (w 0x309c2fa8bda86f7 0x31921f3c1b10fc2 0x14c0ec441d8632 0xc6438488108857) (w 0x1b5c35786de8863 0x12563828aa2886b 0x24f22f8c8d1118e 0x218c43286a3064a))))) (q (q (q (q (w 0x17ee42d87c710b2 0x2ef419286b90fbd 0x1adc33545fd8cba 0x2d1c62281d88bff) (w 0x17c43ef46018362 0x31140ed45f191c6 0xfd43a946b783b2 0x2f41b1402b8056)) (q (w 0xbfc14e40bd8e82 0xc14100874c8e3f 0xa723a6c21b0403 0x2a723a8c2fd0312) (w 0x1d9e16980dd062e 0x1ee630485e70ca9 0x2ef23edcb7d0b7d 0xc40ec482f8d72))) (q (q (w 0xac1e581b10ea6 0xe8c1e28bda9093 0xc64384838690c3 0x2266170866a90ff) (w 0x1be4417896f0fa9 0x5843b348a98d72 0x1f7448f87de8ecf 0x14545ed48b78ece)) (q (w 0x2d0a466c0c90a1a 0xb40ee48d5804e 0x17dc33548dd804e 0x178462f48e18bf2) (w 0xb4c0b4887e9253 0xd16359834490ff 0x1b8c23286b10845 0x18ac2e249398dca)))) (q (q (w 0x29061d08a64935b 0x614143817f0b49 0x189c2c184c48b4b 0xf141d64a658bb6) (w 0x1dd43bc873b0eae 0x5b23abc4410a2e 0xf141e587798ed2 0x2a743b485fe953b)) (q (w 0x179c2cf45ff878a 0x2dc442c4aa38c12 0xa9e20b82a695af 0x2b0a20bc2f906bd) (w 0x5b41414ac384c6 0x12ec0c2844110c2 0xa1c470892f0972 0x2b8e1e58691093a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(4,139101979811997),(5,67),(6,572010485164728352),(7,1805979735667294212),(9,37887460549781589250162963966414004372),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(21,247610980067397176060280905734),(25,235),(26,8560118009301034123397),(29,125355601207437),(34,1008923427472842921),(48,1035941177416278159),(50,85771571437601),(58,21763099804354644795244548),(70,7563957791726800871560),(72,631419243840446821342454792354),(75,11073396756),(78,69825297309718),(83,807168341448865030987638505513),(85,454899300049502253),(94,1000293939048362536085582250013),(107,6678478045741919027240),(108,51682885484566),(111,81919253839900),(114,522469789684899860),(116,72240106916522971331068040),(129,9298059839188765515870),(142,9224371956933029240979),(145,1040471),(154,1153061707440578750),(158,544758000333941088814342766726),(160,252564251418715710793019604996),(181,9335178535359395307677),(182,222108194734179),(183,224307217989731),(184,125359158239381),(185,1148557008569901229),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(210,810742502202318980),(211,1026915284316102788),(212,1026919682631049348),(220,10847144907794660253702),(225,95668787273862),(226,126455515504774),(231,995348848862035985),(241,40545916528978668292919869428718125092),(242,9445872501803636400285),(244,126457260343401),(245,119989023840511190087385094),(246,743157714217508914),(253,4685909891720273322016),(255,114905475432480),(256,32038895677780574146494492),(260,35062686146509021792321613),(263,9335115478367811158180),(264,73752887558569537844977832),(265,110621361574201334557949990),(276,5192923329947815094563755007525026),(278,9408879931166014644392),(286,382841706011574301),(287,468430989384081446),(289,3355828239),(291,9445602263833614033056),(315,8633945523490613641361),(316,1053948428160475298),(321,4280086028997496553522),(332,262472305979671133941301526556),(334,32988905898004),(338,900801844728102964),(339,1567305453124837404),(340,1144031959606591520),(343,35062686146501874832449572),(345,436884902143926289),(348,846777897163456660),(353,633901771793477300343650123924),(355,807167736690847856388574085126),(377,9445881518899099820187),(388,13429698115552707969092),(389,8633945525139679756445),(391,8633927506343123763357),(403,9335106447525364908189),(406,623990997887383082222459519124),(418,8523595835),(427,140204712976574),(436,69826371108929),(439,31435797989182994966487072),(440,69823350833181),(444,436895897461628957),(445,4280099539246220197965),(452,80273342496835),(456,99515802632276),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(469,25390246441303524251942918),(470,11953940561512800755716),(475,9408852905719624155286),(477,954875284611965060),(478,1026932878649892996),(479,1026937276696404100),(480,60480052568102),(488,463924093772251215),(490,12027664488512367419398),(491,12027736546106405347334),(492,12027736550504854511622),(499,17115859191956264768328787596886982660),(500,963883583378350214),(501,1035941177416278150),(502,1035945575462789254),(510,77380587377131808972079252),(516,463926292795433001),(517,12819161141),(518,69825498677328),(522,69823140833611887920095368),(523,292768064599228445),(524,1044961020786090148),(525,46733606690845),(526,1139514621720789020),(528,1139538264443338948),(529,15053020595190753755202),(530,252563344724350999821138575364),(531,923326993851793540),(532,454907547729051716),(533,3837242545447534395399),(534,932334193106534532),(535,53332622811168),(536,626466576952146184164456439976),(537,986377388634980484),(538,626471413061253009550160543838),(539,119860593524899),(549,1153052362061488304),(553,887303695062114436),(568,314473646127153998484904353836),(578,262470492148165809933201719312),(586,1139536614907093149),(595,314470321470415540720478142508),(599,14965989461),(607,50583239688212),(608,157908300264026684373581145366796356141092),(610,9408911461862038323398),(613,4685941425714160476201),(618,2150187984958800258232302042628102),(620,56629009989673),(636,56631627014151),(640,1751936540138848260),(666,1769950938648330244),(669,119687567288493311217205314),(670,122408425186410819356295234),(680,572004986935435337),(704,1153060608197230779),(706,15436906723),(713,1139536614907412668),(719,1062977070777794724),(722,21103644531929143125007023640412209156),(732,262468981064678267941168398340),(735,1071984270166769830),(737,125906229469331),(760,9371761210252950503452),(765,544751652403197686373931286556),(766,77380587539282837308948508),(767,11510618981498716007053737767452203848077928775730),(768,722988418814451728636589441028),(770,200118431940684),(771,200118431744044),(781,7121271967703197057160),(785,1648378493358686254),(786,1648386740299874350),(795,1144045712428351662),(803,1842008532686258180),(812,54429382639636),(813,1787965337157812228),(814,1153060608197492924),(854,35738154827793),(859,722988418703555085364703068164),(865,74357940935341590908985522),(866,139652338819167),(874,1153060608667254972),(876,9002880406064584867988),(883,38387453524891684802445374),(889,1153061708313116862),(890,1135032463845400645),(902,1823994134176776196),(903,76168082542343524180443156),(904,1819512527466643500),(905,1842030525603495980),(906,9445602263833815408807),(907,1751958533056086060),(908,1783483730447679532),(909,1769972931565568044),(910,3984965149814021595204),(911,292763115253374996),(913,55529833930793),(915,56631627399206),(916,3350811),(918,3252517),(920,3350821),(922,252559716987521837668862312452),(923,3350823),(924,21103644601263457654040081686669410348),(925,14352044320389790793794),(926,262470492037476332793191841836),(927,14499618272979467206722),(928,14905446628855839596585),(929,32038784983802034472189980),(930,1176501089039917271056484411686916),(934,32038895677780574347837468),(935,3350845),(936,454899300049461268),(937,247610980104290664207699984388),(938,2150183033198643116711202311913476),(939,144296340871766825958790567160883603275780),(940,3318085),(941,1148557009711120606),(942,1148557008569802909),(944,3252551),(945,3318087),(947,8412706195644597207197),(948,14942340130748496445506),(949,14610298737421724516418),(950,1040432680737775752),(951,1801509128435875898),(952,1837537925454839866),(953,990898033041580186),(955,140204712960220),(956,262474119626695511910847709250),(958,80273342496875),(959,756685010740740136),(960,1026900988382969956),(966,1783494729120989230),(967,900800198816596040),(970,954843394345042004),(971,864771401797632064),(972,138548264091780),(973,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(977,657604719426961424),(981,1148557009039925461),(982,42540427894171886084087061399695802528),(988,9445872502353056833712),(991,8449455565305607004329),(996,959367887847833764),(997,1008886589873487968),(1005,70126220825214540153864254),(1008,60480052568105),(1010,1108012515215138985),(1012,3984965149812410720297),(1014,1062977070777794597),(1016,810728206269186100),(1017,9408974512256620175567),(1019,8117432152836601970752),(1021,631425893227580086235621040293),(1023,382843355748802580),(1025,9408879921819226218658),(1027,468429892288651341),(1029,633901773785923822537653264552),(1031,6510272577),(1032,633901773084911518939671339176),(1034,77077654945955001257967776),(1039,69825498579009),(1047,1153061709319807196),(1052,77078356106882335416688802),(1060,141574580478012516496840492891156261257222),(1064,9002857884217955917981),(1072,144294679154210597108698960016868626284550),(1076,5839003701),(1078,633901773896631307477961785506),(1080,35062686146492527439945764),(1082,3837377668281373466665),(1083,69823350874141),(1084,1134992872366907445),(1085,125357748199465),(1087,1139534413736353968),(1088,19275956037725488262696618093675855876),(1089,4021732513529488326700),(1091,69825901010985),(1093,5838979122),(1100,4280086022948169146418),(1108,9408979009256022638620),(1115,68916889154720540321103900),(1121,1182071540700742918530658710458490007455080480),(1126,2150165700526935801809428260470790),(1130,468396903785209861),(1134,468400752277233669),(1136,63778855731250),(1138,4362567712),(1139,4362567709),(1140,463922444504809545),(1141,51682885672982),(1142,9408893426020367302818),(1143,69825297276990),(1144,1098984424098644125),(1145,468430990793293846),(1146,463922444504735766),(1147,1153061708313116883),(1148,8254898198),(1149,8523595798),(1150,51682885394454),(1151,4161183766),(1152,5838979125),(1153,9445881522748330311893),(1154,50583374045204),(1155,712771),(1156,5132068673496698013831782027903044),(1157,130304208306228),(1158,101716972797992),(1159,495453140528439366),(1160,98961684234292),(1161,9408979022452780179644),(1162,77379369779402712726274088),(1163,631425893670486598186979205282),(1164,274854729019115366590001463342),(1165,92365419872296),(1166,1148557009576755388),(1167,1148557007965921461),(1168,6443139144),(1169,15100182600),(1170,6443155528),(1171,123709420126280),(1172,1148544912062988454),(1173,9335151507164830122180),(1174,105558754000960),(1175,3557064724),(1176,572017632124526614),(1177,105559559307328),(1178,139646433230920),(1179,9445881522748867313852),(1180,1010197459362776192571587182654),(1181,69827176415297),(1182,9408979022453115945148),(1183,1026943867390058592),(1184,5192876272810820787438569567510676),(1185,9113790554088039424148),(1186,8633945523490613698722),(1187,833251697265803292),(1188,7822288786995836600404),(1189,105007722922016),(1190,85768350007324),(1191,9335178535359059820653),(1192,9335178535356911689821),(1193,4279914870218672185389),(1194,101709120962600),(1195,314468809833471633322033012780),(1196,15089819494550180372486),(1197,9408915966558156980386),(1198,9002857885867424587923),(1199,9002970478057333629075),(1200,9445602264933595545769),(1201,9445881513402212679855),(1202,77380661434352123495448751),(1203,9445872513898734166197),(1204,47834460618772),(1205,5839003698),(1206,5192923325413826708133835431026844),(1207,9445872513898734067869),(1208,9445881522749001416894),(1209,1153060606586618013),(1210,69823350833184),(1211,810736450055700532),(1212,954851638131720256),(1213,963858837386477632),(1214,8560158546095726952584),(1215,4280113056093489889316),(1216,88521222914112),(1217,1044936279962443912),(1218,1153060607593250925),(1219,69825498669118),(1220,9445872507302470000848),(1221,9335052421375286984858),(1222,522464290582978580),(1223,8523301086745796616327),(1224,9445872513899069612189),(1225,1008928926910300366),(1226,7416460413525734768776),(1227,9445872482560236716189),(1228,4362567728),(1229,69823350849574),(1230,7121289990348647751840),(1231,8560320698775009566884),(1232,522463190534496276),(1233,69825297129494),(1234,995359295028215876),(1235,4685936918815998222377),(1236,69825498456112),(1237,9445881522749001547998),(1238,9076838540037124907174),(1239,287234129485814705071826739238),(1240,9335106447525834768546),(1241,63775701377060),(1242,5192923327529963504891684208263325),(1243,572010484829143110),(1244,76473561146694288360972484),(1245,9002839869819446263869),(1246,4161183782),(1247,9445804950009323200717),(1248,4949492321115697447244426442874962),(1249,3837377660034230853670),(1250,3394583752918373408805),(1251,69823350874150),(1252,76473634987712128990462130),(1253,4280059003001081602077),(1254,436895898602479645),(1255,8523825246),(1256,3726625148993387438100),(1257,8412616123095850721344),(1258,9445602264932790042685),(1259,77380034150470326601253037),(1260,1153052362061512877),(1261,4026966036),(1262,101716705206406),(1263,1148555905367113890),(1264,454914145604223049),(1265,114905475416096),(1266,4280059002999135305748),(1267,8412616116498780954676),(1268,12876304794493026664514),(1269,8634116660276118233255),(1270,436899746289025041),(1271,495453140528119846),(1272,69825498456124),(1273,8523538485),(1274,66497856775238581375606917),(1275,9335097462319832473764),(1276,69825297104934),(1277,4280081520999218651204),(1278,436900846605959197),(1279,5839003686),(1280,9445881522749001547966),(1281,3557081110),(1282,47833453846550),(1283,9371909852130196578344),(1284,436896998315434013),(1285,936841641964216462),(1286,4280027464057848479773),(1287,4362510374),(1288,671100122327326802),(1289,53332622934045),(1290,9076870068535266394247),(1291,69827176357953),(1292,4058752127208035762198),(1293,126459138875433),(1294,9076870067985376272585),(1295,3837377677628094578708),(1296,42373889006622803336390581270682534036),(1297,869298644079460514),(1298,454910297112084500),(1299,55528894308372),(1300,262463237744553761983627837444),(1301,5192923313021008769871601545658436),(1302,3837386689776091471910),(1303,9076870068535266418854),(1304,1031448573777617060),(1305,35062243352584862363623495),(1306,139654889914463),(1307,846777897163456669),(1308,9261364506677715837076),(1309,69823350931488),(1310,463926292795432998),(1311,90713736257556),(1312,633901768398830479986183807017),(1313,126457259827241),(1314,77380587570812985120686244),(1315,1153060609606852796),(1316,463918595878494230),(1317,9076843046387410083975),(1318,77380661366797577248817318),(1319,1022420481855627428),(1320,1022418282630906004),(1321,8781690634858913120422),(1322,1067447680156934276),(1323,9408911461862038323366),(1324,77379960255393895804166304),(1325,1040457422433992870),(1326,3837283095438514528273),(1327,9445804950009054617776),(1328,109407715909714),(1329,8412679160296561352741),(1330,140203236565190),(1331,9335151509363249086587),(1332,9445872497403912102053),(1333,77078097870502242115002530),(1334,6494006103054195196039),(1335,9335106449725394895010),(1336,9076870068535266418886),(1337,77380661402821425928437922),(1338,9261364533069014925476),(1339,8449437547608159846548),(1340,15302557813),(1341,6789194545579406164113),(1342,8486403092793753395252),(1343,9445881513402213130416),(1344,9445881513402145570985),(1345,77380661434359819607212218),(1346,9371972920119111884869),(1347,123314344747336099095494722),(1348,1144039663100477545),(1349,1026937276695650388),(1350,15302295669),(1351,1026930678283706420),(1352,138553767559273),(1353,6308946005),(1354,8523538517),(1355,454896551270432809),(1356,7047444454062500708488),(1357,463926291520200745),(1358,2150183035919168982243682177048642),(1359,6087948019062310453316),(1360,465521072037195040879723323460),(1361,1139536613296603300),(1362,77380587606841781669765277),(1363,8634058124478226407589),(1364,53332421550112),(1365,56631627259945),(1366,4160929811),(1367,522470889196527684),(1368,572010485097168925),(1369,572010485097603104),(1370,9445881522747390746814),(1371,954875284611965093),(1372,5570543638),(1373,9445872510600199241915),(1374,6789194545579271716903),(1375,1026918033095172228),(1376,4362469408),(1377,292758717542432797),(1378,468430992672604201),(1379,69826371133502),(1380,8523726945),(1381,981897982156210240),(1382,8523227183),(1383,27490542338055),(1384,1144034165945630846),(1385,9408979023552426025150),(1386,995359295028215828),(1387,9335047902374241239068),(1388,8523620411),(1389,4280099517803394138117),(1390,486445941139210276),(1391,53331616145440),(1392,9445872506202152771741),(1393,549910762022876294933927353157888703086598),(1394,35062833733974056664997893),(1395,7674714826158011170952),(1396,69825296998447),(1397,9408979022453853921468),(1398,77379960255384546129690686),(1399,4021795574921199894572),(1400,4021795576570601553969),(1401,4021795574921199894577),(1402,1148557009711063262),(1403,522476387627212836),(1404,7379562373944026071057),(1405,1148557008100319422),(1406,1139542110049312935),(1407,468430990793490473),(1408,35737282281494),(1409,27491079413798),(1410,468430992672219143),(1411,3837386693622905561120),(1412,140204645933158),(1413,4280131071041889673252),(1414,3837386691975651647561),(1415,3837386691975785865248),(1416,106115557138460),(1417,4094124070),(1418,200118431785009),(1419,9445881511203122577584),(1420,4280131071041889673284),(1421,9445881522748330090677),(1422,4280113054993441464356),(1423,9408979023553500029150),(1424,77380587498732848476881044),(1425,4021809092317285990449),(1426,1135017066924613713),(1427,8523702366),(1428,69826371149918),(1429,69825297104955),(1430,69825297129531),(1431,990891432280416320),(1432,17248010304),(1434,1153061707843354814),(1435,2150158272886700134584118252052486),(1436,1148544913740849353),(1437,9408852909568585629841),(1438,572024229395554336),(1439,1144030860094988372),(1440,3837359659931050475552),(1442,1026940575633997924),(1443,468430989316923400),(1444,106115557138606),(1445,19275834343267866352692088810019897350),(1446,5192923331761572830885178405175316),(1447,1144020420103487504),(1448,522476387627212868),(1449,69826370846779),(1450,9445881522749001441487),(1451,9445881522748866920621),(1452,56628204609558),(1453,1148557007965880501),(1454,2150187984959095415146879673450502),(1455,9408947490108965724326),(1456,35062686155517870314430500),(1457,571992890025566240),(1458,981902380337037398),(1459,9335151509363249086651),(1460,77078097852481246535712930),(1461,468430988847120392),(1462,1819515279198765102),(1463,56631627472937),(1465,1153060607526084765),(1466,139654888955999),(1467,1008926177124515936),(1468,1153060606586691772),(1469,995412079304810661),(1471,4058752127208774099017),(1472,77078245480477032680317118),(1473,436900845800652817),(1475,1098981675520925859),(1476,7822068058931142991945),(1477,9261364504478491115668),(1478,8523265057948307865736),(1479,609136625549340423124380074134),(1480,56629211340841),(1481,9002880403865561489436),(1482,468430989316923428),(1483,66498484090639526938181777),(1484,1153061709319676109),(1485,604181540181999570305777287332),(1486,4058752127208975425609),(1487,2251609936497483573855380341899308),(1488,1067478469435760772),(1489,12027664488512367419431),(1490,574473697957081921931403395206),(1491,56629211316271),(1492,56628204453895),(1493,468430992672694351),(1494,9408902454111483855017),(1495,5922750837791199965689772211765252),(1496,53332488675360),(1497,436900846606229533),(1498,1144032512986611838),(1499,7674638256168252801039),(1500,626465669077027716290032435348),(1501,9335178535360133865692),(1502,1153060609606852828),(1503,9408893446911222489250),(1504,3837377677628094857224),(1505,9445777926760882086064),(1506,8744279165676485886020),(1507,8744279165676620128324),(1508,1153060607593193645),(1509,9408979023553499766974),(1510,1004356048922083357),(1511,121502545141792),(1512,6510272597),(1514,572010484694515741),(1515,9445872507302469804233),(1516,604184865318294815096062640276),(1517,262470492037476332790507159556),(1518,9334921799940239065116),(1519,7859159753297432559764),(1520,9003056068993060610221),(1521,53332153073729),(1522,9003074085041173471396),(1523,1148557007496159389),(1524,4021795574921199894565),(1525,10810269458237556883522),(1526,35062686146509021792247844),(1527,9408830375624912994344),(1528,9445872506202488479932),(1529,454914145604149268),(1530,495452590436851782),(1531,549502932790951989),(1532,51682885287958),(1533,4685909891720541642781),(1534,1153061707239112879),(1535,77380587633871626241056925),(1536,53332488675357),(1537,73752924434039987816964244),(1538,121510061416542),(1539,981901280825409620),(1540,12684107808),(1541,1144006672785416293),(1542,9335065933273747423377),(1543,9445795942808658780335),(1544,74357719601440902302261449),(1545,9408884439714182586569),(1546,9445872482560236658845),(1547,1031427680908943508),(1548,1153061709118496990),(1549,69825498636355),(1550,8449478083853298245780),(1551,9408839397120100843670),(1552,810742502202318997),(1553,2550317075),(1555,5838782483),(1556,53332622934081),(1557,292768063391268881),(1558,53330676531248),(1559,6510092336),(1560,9335151507164830122148),(1561,4949482416688578056024804088381572),(1562,8560158541697680457863),(1563,19949194611137382822494212),(1565,9445804952206936891567),(1566,9003056070092773687460),(1567,69823350931504),(1568,9408852908469007302810),(1569,1153061706366836926),(1570,10773348927599706152964),(1571,8781695141207319584934),(1572,69823350874134),(1573,14905446628855973748768),(1574,495453140527923222),(1575,5192923329947888899567644306800796),(1576,9445795942808591663279),(1577,436884902144081949),(1578,9445881511201579065520),(1579,77380661366800326631866544),(1580,4280099517803394310164),(1582,53330676531260),(1583,1148545463832068262),(1584,631425893670486598187381924002),(1585,887308094182588581),(1587,1139540462862344349),(1588,5132053815798301307210009802981533),(1589,77380661434355422500454590),(1590,5192923331761572821935160869372066),(1591,53332622778385),(1592,554661822953447983370938253457),(1593,589330189420618157237992784041),(1594,47834259144711),(1596,463918596079820822),(1597,55617081739906142700634246),(1598,69825498603582),(1599,103912372183069),(1600,53332622876701),(1601,69825498677277),(1602,69825498619933),(1603,1013406682913554568),(1604,262470492148165807733977137168),(1605,1148544913942175945),(1606,2028486098790218399601680219283477),(1607,9445881522748867059900),(1608,12684107805),(1609,121502545199169),(1610,9335097462319832539309),(1611,10773132750418941878293),(1612,1067469673342738564),(1613,631423777755100336306609701014),(1614,9445746381771073061040),(1615,495452590436589606),(1616,9076798001593970114583),(1617,1031430430090764457),(1618,8560329705974398263431),(1619,19949194611138482535448580),(1621,9261364524271848161428),(1623,9445872504003465158832),(1624,9445602264933595480221),(1625,9445881522749001416767),(1627,17614096571487847391846150224063021060),(1628,851244104804614164),(1629,1112492474403037348),(1630,56629010014249),(1631,51682885648403),(1633,9076870068535266394151),(1635,12818505781),(1636,12013199425),(1637,963883583378350217),(1639,9076870067985376362662),(1640,436895898468089885),(1641,1139540463197888669),(1642,4280113054993776877613),(1644,572013783833624617),(1645,4161232934),(1646,427877702889340951),(1647,9445881521099197178046),(1648,463926290513526825),(1649,8523538497),(1650,5838905382),(1651,604186074354943536044875022504),(1652,9408979019154983493822),(1653,468430992672546863),(1654,15089914069593136472110),(1655,56631157776457),(1659,6308945990),(1661,6308945958),(1662,572024229798355023),(1665,4279937393165282484265),(1666,122407539720160235898421252),(1667,2150098845719447346883892655210500),(1668,3837377666631099293704),(1669,35062686146509021791985669),(1670,463926292795170823),(1671,287233524912201913119432843296),(1672,69826370871355),(1674,2150098843603384418182525842767876),(1677,463922444504473622),(1679,436895898468458528),(1682,15089756444154457636868),(1683,262474118076930293647676858374),(1684,468426593351049284),(1685,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cce4de81cb0809 0x12e425d84410ea5 0x13dc17087709687 0x3340c1892e96e3) (w 0x10f41728b3296fb 0x12d427b85170ee2 0x76a27bc0cb0ef6 0x140d689bd0476)) (q (w 0xfd41ce84230d6a 0x12740bf84f7096e 0x77227bc3c5050e 0xc1425b821b07ea) (w 0x13dc14f82e116e2 0x19ac0658287093a 0x127414388e1191a 0x247c46242e18e96))) (q (q (w 0x19aa27bc8c71082 0x211a172c2c905ca 0x20bc42d46b5965e 0x2264150474b90c6) (w 0x2a74430828b0bfe 0x1ddc425428b893a 0xae2417c84d1086 0x2d2415c489985a6)) (q (w 0xf341454a9d85a6 0xbd451f8a448517 0x218251fc6090cba 0x256a597c39d079a) (w 0x19e453989ab05d2 0x2a8c2cd81750456 0x291c304869b0bce 0x25624adc0330d72)))) (q (q (q (w 0x2cbc21184d101ea 0x1534062849d073a 0x1342154aa38aa6 0x2162215c0f509a2) (w 0x319a599c7050e0e 0x3d42684b718c12 0x2f4e38488c6970b 0x309637e86fb10b1)) (q (w 0x2f4e6128bd310c9 0x1402612c06b03b5 0x1d5c3ba84d101e2 0x2ea3abc4410a2e) (w 0x16dc0b640bb81e2 0x108c0d6866b08ce 0x1694002876f15c6 0x3c3868b430c8e))) (q (q (w 0x2df417d812b0176 0xa840728c7511c2 0x12e425d8441050e 0x24bc0bf849d0d22) (w 0xa2c07884d0801f 0x150c29d87550cb6 0x110400787570a82 0x2df425c84bb01ca)) (q (w 0xa1c63a869111c2 0x6c4212400f893a 0x2a8c26882cd02db 0xa1c24e80f70aa6) (w 0x127414388e1018a 0xb840b6428b8016 0x127407b84d1059a 0x31432d8959050e))))) (q (q (q (q (w 0xa2c25b82a70aaa 0x1dec065869110d2 0x2df4549800f12b2 0x2c24e828718ea) (w 0x5b63138cde801f 0x3e5498545001d 0xb8658e84f30a2d 0x1274170828b096d)) (q (w 0x25643bd80cb030a 0x2a1c1bd428b8016 0x196c14585410a76 0x61449780c512b2) (w 0x2df44708c75001e 0x2c24e8691050e 0x189c667400f9526 0x1002145c6a70b06))) (q (q (w 0x16da170c3cd00da 0x45c05d437b8362 0x145e1e68b84822f 0x1adc1d687590e5d) (w 0x1344024804f0806 0x126000846308be 0x1b435b804f09a1 0x1da43aa872f079a)) (q (w 0x29a024c0010092 0x3d462284d107a6 0x324466842b05c2 0xa64397875f0186) (w 0x12d424e87690e7e 0x154c0248bda81eb 0x19fc2cd42e18a9a 0xf4e06188cc875b)))) (q (q (q (w 0x6c4147886109a9 0x154c4ff896b09a2 0xd8a29dc49d01ee 0xa3c08b45418262) (w 0xa2c46f411785c2 0x14ec397c8d31196 0x27fc0d581af0362 0x12e425d844101ca)) (q (w 0x1d5e2aa849d0d22 0xc1d1884907ad 0xa6439f81170ebe 0x13443ab86b50092) (w 0x39407b85550aa6 0x12e425d84410a0e 0x2c7a001c49d0d22 0x1264d886a70c6a))) (q (q (w 0x2ab208bc5db0b35 0x12442e43d781e2 0x1a7c48f893d0fd6 0x2c00140498066) (w 0x213414588448007 0x2cbc21246b59086 0x22a42f84757805e 0x1d5c25b850707a6)) (q (w 0x6bc0d886b50e5e 0xcdc4ff83d70356 0x3dc268800b0d22 0x30c59745f1893a) (w 0x1ad627687c51076 0x1cbe42386d3063e 0x1ad23acc4ed1075 0x1ad6423872f0a56)))))) (q (q (q (q (q (w 0x1b4c28a831f0f89 0x1ad425b850701ea 0x213441a869b0d72 0x127442088471086) (w 0xff235acbd30016 0x205c463886502d2 0xd042ff43fd97a6 0xb843aa80b507ae)) (q (w 0x13442a685530aaa 0xe02170c02f01ee 0xcc16981691442 0x8bc33e8b688bff) (w 0x2e1c49b82b9057a 0x2f4c499831905a6 0x1cbe01983fd0d3e 0x23b415e867d15a5))) (q (q (w 0x21640b9831905a6 0xcc34f88bd1002 0xb841ce872e8eab 0x3dc26886b50016) (w 0x15342f88691093a 0xc05f85550aa6 0xc642ff472f8a72 0x17ea3b7c80d10be)) (q (w 0x141c07a891f0a2a 0x1d543b7872f096e 0x17c45e986b507fa 0x2fc29c800b0d22) (w 0x15342a985550006 0x17c624e80f709a2 0x6ac0d8828b11ad 0x226a35ac9ff0bf7)))) (q (q (q (w 0x1a44170839d09da 0x17fa170c8db093a 0x3d428a8b111726 0x1c0c16982e1096e) (w 0x28d435186b510c6 0x236c42588cf118a 0x1a442a9854d0be2 0x2fc005849d0992)) (q (w 0x4bc1af40038006 0x3c00140f58266 0xff442640039526 0x45e2c1811685c3) (w 0x210c422890b0d36 0x17c601988ec87fb 0x1fea10ac0330429 0xcc19346b58066))) (q (q (w 0xc3e019830e864f 0x29ba185c0330615 0xcc4d8472f8066 0x5e01980168eab) (w 0x8a23b7c0330f59 0xcc13b42298066 0x76019801c84ef 0x29aa010c0330041)) (q (w 0xcc43647758066 0x1fee0198b688f5b 0x245a424c0331441 0xcc13c48618066) (w 0x2056019881484f3 0x2efa41cc0331071 0xcc4a0486d8066 0x245e0198c6c91db))))) (q (q (q (q (w 0x26d24a0c0331289 0xcc63449458066 0x26d60198aa69363 0x27aa510c03318e5) (w 0xcc63049eb8066 0xb9614682e48067 0xe54985450005 0x237c46986a715e9)) (q (w 0x205c1458808946b 0x1e9a535c177100a 0x9445114a6f9676 0xb4c0b485ff070a) (w 0x2ab63798aa78e06 0x97c0eb4ad38e06 0x5a43e94ae382fa 0x21245564af582c2))) (q (q (w 0x2cee00b87f0955b 0x1c42478c6a311e1 0x17ec4674b43866a 0x29be4bb8a6e96d3) (w 0x1cf25c2c54d09a9 0x199c4b54b938682 0x30e627688c0977f 0x13440d884631709)) (q (w 0x127400380f1184e 0x2e1c3b74b858016 0x154c2a6876a8edf 0x2e4a613c3a70016) (w 0x118c053823b0a9a 0x343426882cf0302 0x196c07c81af0856 0xea45c28c270ec2)))) (q (q (q (w 0x278425b83a70016 0x2a4c001849d0d22 0x10ae27b8858814f 0x1bd41e683d30975) (w 0x154c26884ed1136 0x22dc169843101ee 0x161c0058691093a 0x2f4421580031526)) (q (w 0x71c00780a70a0e 0x279c52e8a6e8863 0x15ec276847d1076 0x10c4425884d17a6) (w 0x161c549853902d2 0x141c5e8842b0006 0xf9a218c00f014e 0x2dbc68682091a16))) (q (q (w 0x2c348849d0afe 0x12443243e78006 0x10ac218883510c6 0x2f442838539001e) (w 0x2a4c05384f307ce 0xd72007ca930aaa 0x843cc43e78a82 0x13de5df82088863)) (q (w 0x2c348849d0532 0x13cc5e8800f0006 0xc945ad45419526 0x8400e879e916f) (w 0x14ec25d4a6f802e 0xf5c0d78515119a 0x154c19b89ff0a82 0x3c0058691093a))))))) (q (q (q (q (q (q (w 0x3e54980a709e6 0x2a4c29c87e11469 0x3c46d85f50006 0x2b4a001ca930aaa) (w 0x3e3f188271092 0x2564053c28718e9 0x5a4508800e8a77 0xc348849d104e)) (q (w 0x15064f0878e801f 0xe141c383150be1 0x288c2f883809093 0x2126424826904e6) (w 0xe141c3831b0be1 0x226a466c27d0637 0x127446284ed13c2 0x1a8c5ec4a118a8a))) (q (q (w 0x8400e8b3a946b 0xe1c13985f095a7 0x151400742738702 0x3e0018539121a) (w 0x209c59dc4ed1041 0x206400585451546 0x20cc25c84b7001e 0x3e0018691093a)) (q (w 0x5e40ba8a771009 0x1c0c0b48aac94ef 0x2a8c2a288c49547 0x14e416b80bf14ee) (w 0x25dc0658af494ef 0x2a0403c81c49547 0x1834556c1f903e2 0x1f9c2f485f10332)))) (q (q (q (w 0x9f438082d71086 0x17a45564b85869e 0x17c43ea81990c1a 0x9f438082d70616) (w 0x17a40f84aad869e 0x2ab40ba8177100a 0xe1c1c28b850196 0x1c0413e85451546)) (q (w 0x28440078a7705ae 0x17a40cc8418801f 0x284626486c48833 0x3e482800f11c5) (w 0x1bb253bca4910b9 0xc3c33e86830c5e 0x1a8c60b832d057e 0x3c4314aad833a))) (q (q (w 0x1ad41488940801f 0xc645c382b9057a 0x20e44b046b58d3e 0x5c010877e9727) (w 0x209c4f08b3a977f 0xe1259dc003093a 0xc7418685f11282 0x15025ecc6fd04e6)) (q (w 0x5400d880109da 0x1ad45518bd9003e 0x2e4a2a0c2d7017e 0x1a7c18c8b870dfa) (w 0x2f625c9c2d70d6b 0x309e16b87e712ee 0x12e2622c16917b1 0x12742a28b3b0a82))))) (q (q (q (q (w 0x244a2a0c00f0d22 0x1f0c59dc31f0a56 0x2fc55388190196 0x5cc2f886f30972) (w 0x1f8c41488270d36 0x1bf40018691093a 0x8c34d8b3a954f 0x5400d8801100a)) (q (w 0x2a8c0658bd9003e 0x2e4c25c8c2705ae 0x12742a08545154e 0x150600785390d22) (w 0xe0409d82ef1281 0x1f7c18f852b132e 0x205c05f82e10196 0x231c0b48bd305ae))) (q (q (w 0x2a8e18c824685c3 0x20cc50882e10971 0xc348849d0a82 0xa445414541801e) (w 0x31e44994a118cfa 0x2a0c353885d154f 0x3dc50882bd0622 0xaf259dc69f0a72)) (q (w 0x2cea613c69f1422 0x18f458f4b3b817e 0x1ae436986d50cda 0x1a9c53b4c5b8af6) (w 0x316c1898a8301ee 0x1f1c56b89811266 0x2cec41a89338196 0x241442c8539093a)))) (q (q (q (w 0x15140078bd310ca 0x24cc25c4a778a82 0x2f4c42c8a7712aa 0x3c2a088650a8a) (w 0x14e40018691093a 0x15063368942801f 0x28d229dc49d0a75 0x233c44d819d0bd6)) (q (w 0xf5c69284d09267 0x108c19b80f713fe 0x15362a9854d1287 0x12dc017800b001e) (w 0x28d64828691093a 0xe9c1cd80bf1265 0x1a4424e84b7073a 0x24140018a351062))) (q (q (w 0x24ce2ef8c3c920b 0xc48282d51061 0x5c00e8430920b 0x2d2c10c835c8863) (w 0x16b40dc4a35853e 0xbdc17e87108b5b 0x2414434884a94ef 0x18242cf4905801e)) (q (w 0x12742a64ad78bd2 0xafa59dc00b001e 0x2cea5a5c17902ea 0x127425b83a70752) (w 0x284415f4b3b8d22 0x291a62dc19d0d3e 0x1bec4c887c31922 0x20cc41388290d72)))))) (q (q (q (q (q (w 0x1b242d14c618006 0x67460b8c5b14a2 0x1f52364c2d50d3e 0x1bec4c88c271922) (w 0xd5435c86c9117a 0x332415f499185aa 0xb544c888d1033a 0x2fc34f853918c2)) (q (w 0x2cec25c84b70736 0x3c348849d0a8a 0x1be44ad4905920a 0x15341ce875892b7) (w 0x12e425b802f0016 0x210424e8691001e 0x1bca482c9050a8a 0x21a448249918c3a))) (q (q (w 0x1c0c476400f801e 0xc5e06e8773062e 0x23123b9cbef1035 0x23b628387d3116e) (w 0x21c0ce85eb03e9 0x2cbc1d48891117a 0x13440d580c90976 0xcdc4ff854d07ae)) (q (w 0x3dc47685150856 0x1a4424e882705aa 0x3c27985070006 0x24ca215c00b0a8a) (w 0x21222f5c6a3033a 0x5f44bf48ed8e06 0xbd447387c2920b 0x1a7c37d893d12de)))) (q (q (q (w 0xc41887730d72 0x22a23b9c00f0a0e 0xa643e387dd09ee 0x13de2838691093a) (w 0x1264318aa70091 0xc0447348a982d2 0x2cbc26a81b50e7a 0x14c14680c90976)) (q (w 0x25ac1eb854d09a2 0x22a42a6c33713fe 0x5a40b184f70a2a 0x141c29c8691093a) (w 0x3dc2a9800f09e6 0x22dc43144f78016 0x1f1a18bc2d5062e 0xc5e18b87dd123e))) (q (q (w 0xeec44d86c91125 0x82401284ed080a 0x199c61b80bf004e 0xf5c25d84d100a6) (w 0xd5419b89ff12d6 0x10e421e8441062e 0x1a4424e84b10532 0xc5e07b800b0a0e)) (q (w 0x12448f881311d9 0xc5c28a854d05aa 0x10ac07b877309ee 0x1a4424e800b0aa6) (w 0x3c27985070a72 0x151442040498a8a 0x13b453e43178092 0x127407b8c1909a2))))) (q (q (q (q (w 0x10ae1d184ba87af 0x13cc348894307a6 0xf4e28a849d0a2e 0x212c37d86b907ad) (w 0x12602483170a72 0xc5e13582750429 0x2f621ebc5ed03e6 0x21644c084f785ae)) (q (w 0x231440087d312d6 0x154c3b54517850e 0xc409580bb0cb6 0x145449782a10976) (w 0x29c14385170196 0x12740058545104e 0x3c27980030d22 0x1cac0c845178092))) (q (q (w 0x1ccc2d6866a8a9b 0x31429d85350ee2 0xd0422084bb019a 0xa6416684d1068e) (w 0xc2a980f71202 0x145c2b2800f09e6 0x2c143849d014e 0x642268c0490d22)) (q (w 0x1dc4395866b0b16 0xc0c05d86470a02 0x12ec01882fb0256 0x1344065892f0542) (w 0x12405382870016 0x13cc0018691093a 0xf4c49a4049801e 0x58c43287df0aa6)))) (q (q (q (w 0x231c444800f02d2 0x5aa05dc0490a8a 0x1a7c19288510d06 0x21945e98aa28257) (w 0xf4c276889c82d7 0x231c09587df1112 0x151405d816b001e 0x124001883311c6)) (q (w 0x32e41c0400f8aa6 0x21945e982d705c2 0xa1c480896b065e 0x151405d800f109a) (w 0x1a44024883311c6 0x11d42b1400f8006 0x2b2a024c9711402 0x3c54940bb8a46))) (q (q (w 0x5ae1288754801f 0x12345eb86d10caa 0xd5a128c69f0c1e 0x252a170c9290816) (w 0x17b432943d384be 0x745df440b8926 0x145e28887de89a3 0x259a2a9c7091545)) (q (w 0x162e34f83191472 0x16b60dd807903dd 0x210c48585e90c99 0x1b461d18cb68d93) (w 0x30f2399c21906c9 0x48c0074771833a 0x1c14244857a801f 0x21463f289168ee7)))))))) (q (q (q (q (q (q (q (w 0x17a4304869b0759 0x129c37248a9977a 0x1f343838c14916f 0xfea476c8531136) (w 0x86c4a9443d887a 0xe842f588ca9253 0x17dc2fa8b7f11a6 0xe6c001800f105a)) (q (w 0x232c05f8c029267 0x30e249acb510976 0x24d449988970a8a 0xc41688db0d3e) (w 0x17e43358285108e 0x1274348800f0bee 0x24d435188ca927b 0xb5449e493596a2))) (q (q (w 0x3c001882d108e 0x232c34f8770927b 0x10942f283a911b6 0xe6c49988d3112e) (w 0xb1426689350b66 0x3c407c866b050a 0x17e4348849d11d6 0x21f42fb85f5083e)) (q (w 0x20b4423893d05aa 0x2fda001c003001e 0x17dc348849d0bf2 0xa62001c00f0006) (w 0x6644fb400f8882 0x107e31585bc858b 0x30a23b8c15d13d9 0x6ec0fb487d8a8a)))) (q (q (q (w 0x18c4328493384d6 0x1d54366826b126b 0x250e3828bbc927b 0x252e30485e90b39) (w 0x8524a9c325146d 0x27dc10a49818c2e 0x28de0b4855293ef 0x1d543df8a4f13ed)) (q (w 0x1efe0fa81f9049a 0x27de03f80790f31 0xae251ccc990b39 0x16f2551c0dd061e) (w 0x1efa553c6e10c3a 0x32623dfc19d1306 0x2cbe2d0859d0082 0x2cee33c867d057e))) (q (q (w 0xae414881950429 0x2efe1878b7f857a 0x20d25e9c1b50b65 0xeea5f7c7c5063e) (w 0x122449e4bf7833e 0x1fc03c8398927b 0x170c2f487bf1296 0x1a9c58f47bf833a)) (q (w 0xebc2cf4c038c66 0x14e460c4c158c16 0x30a627f8532984f 0x307660e8a4f165d) (w 0x1af410a89eb083d 0x18bc3644c398cfe 0x1f9c1898327062e 0x146c2938ad28d93))))) (q (q (q (q (w 0x316e30e85be987b 0x1ffa5edc3cd17b5 0x19e42d04c618062 0x12c2da4c658cda) (w 0x9340e24c698802 0xb1e163856e98db 0xe1a639c4891995 0x7c263ac1610616)) (q (w 0x233263bc17502ee 0x6dc51448cd82c2 0x316e1e18c5a9453 0xfea63cc67f0589) (w 0xcc45a14c8d88fa 0x250c33f894a9687 0xbd409f4c998d36 0xc9c18b8c509953))) (q (q (w 0x123c4da43138626 0x25b445486bb0912 0x802454c9431932 0x1cc202496d843e) (w 0x1b9e25386e698a3 0x2ea656c0cb0fbd 0x5d44a540bb8a62 0x16960c185a4996b)) (q (w 0x77265bc24f0451 0x120c52e4cb984be 0x15fc0c2858e94bb 0x33160b985f09983) (w 0x25c2321c6430ee9 0x332635c86ef08ea 0x16fa368c38b0da1 0x18442f84ccd8c52)))) (q (q (q (w 0x335e11581a4999f 0x33c61ab8ccf126d 0x192a679c6290ca5 0xc745bc4cf58c52) (w 0x16740218c630776 0x1a6c30485db0b36 0x3741614cf98b06 0xebc6274cff82c2)) (q (w 0x16fa680c69b0b36 0x333c3264d13849a 0x345e436862706ae 0x34062c186091a01) (w 0x68c68ccb790775 0x348630e864c9a3b 0x12e416389590ec9 0x1952163c691093a))) (q (q (w 0x9e41d789b5090e 0x348e2ce859b0d76 0x34964108cf910f5 0x34b641385d51179) (w 0xe1c4cb81691a02 0x1a6c6184d018b8e 0x1f8c2ea88051863 0x34be2e3817502f6)) (q (w 0x34c64c1894103ed 0x291c2c0867f1a45 0x22fa691c6090d36 0x34ce0b487d7139a) (w 0x345c605cc0b11a1 0x171c6928d2f1a46 0x193430488d09a4b 0x1cbc419862b0baa)))))) (q (q (q (q (q (w 0x171c69782791a2e 0x18d46744d35861a 0x349669a8d2499d3 0x5a469acbd1118d) (w 0x31dc69bc3871a2e 0x34e62e382d704fa 0x34ee3fa80871305 0x1a9c69ec6350b79)) (q (w 0x6a40438583113a 0x27ac01a81f103ee 0xc74186872f1282 0x349416b8d3b1a72) (w 0x34e614b85c70962 0xc34397827912c5 0x171c50d8609148e 0x2f624b1c6b91012))) (q (q (w 0x20ac16b88cd1a66 0x34e446c880912c6 0x34ce001849d152a 0xb4c4aa85d51085) (w 0x210c2ea88189a73 0x1d5e23287569a7f 0x340b48d011121 0x20440a582790a0e)) (q (w 0x34fc34f876f0422 0x1dbe69784b11a72 0x16742cd8d1d1075 0x1a6c2c186091a46) (w 0x171c2588d2f0ede 0x19323b7cd330006 0x1cbc30482790c56 0xc3418c87e71a7e)))) (q (q (q (w 0x34cc00185c70ede 0x25dc2888c008edf 0xb5c4cb83870f8a 0x41c2c54c0184fa) (w 0x34060a5800d0a0e 0xa443e580d50579 0x1db40fc83530336 0x34044488087131e)) (q (w 0x2434123837f10fe 0xc2e38c010d3e 0x9f40e386db1a66 0xb5c63b4c018ede) (w 0x34e616b8d3a9a03 0x20ec16b80871a61 0xc74186831913d6 0xc2e3876f1802))) (q (q (w 0x348c50d476f9a66 0x32600c8090b8e 0x28dc45f8511029e 0xc643eb8c011056) (w 0x225442282d319fe 0x34cc001876f1012 0x348c2ea88d0801b 0x171c68b889d1066)) (q (w 0x349434f82d3170e 0x23644b1882a8edf 0x349418c876e92c7 0x9f469b476f92c6) (w 0x21124b1c5c705ae 0x1ad616b88d90d6a 0x27ac41d808703ed 0xc7418683191282))))) (q (q (q (q (w 0x34e416b86b512c6 0x12c4699800d0ede 0x3472006c0030b8e 0x33e42ce859b0632) (w 0x20a434d85830c12 0x166a35ac5c703d2 0x252c304819f1a32 0x345c544869b0b06)) (q (w 0x12c454a8a6b0b8e 0x112423684988edf 0x1954326816902ca 0xb5c304865d070e) (w 0x171c3b788c904fa 0xfbc2ec85d30d6a 0x30d41f4446d8962 0x18ac3298a2108d2))) (q (q (w 0x27ac13e8d010e5e 0x1dbe264830d063a 0x19343178a9511b1 0x232413e872f0c12) (w 0x1ad4236876f1012 0x341f785d90ba6 0x3600185c70962 0x2cc06480510281)) (q (w 0x12e44db88eb0ade 0x14442a18691093a 0x11b630e8ac88283 0x1ad626486c51525) (w 0x20a2006c7070019 0x1dbe41087e31a46 0x197462784490ca9 0x22f2475c69b0c12)))) (q (q (q (w 0x155447587d513fa 0x265c1c3814b02d2 0xc2e384b104fa 0x32c04b496385ae) (w 0x20e40438b8503f2 0x23ac46888930faa 0x265c1c3837f02d2 0x258c16b84b104fa)) (q (w 0xc2e3876f1a72 0xc2e885c90e0e 0x28344a3476f801a 0x1932475c2f5050e) (w 0x18244b1cd3104aa 0x1f544a080870e5e 0xc343e187c111da 0x182445e4a37863e))) (q (q (w 0x34c412a840b0c9a 0x34ec3f14b85810e 0x1dbc18f88ea9803 0x3400185d10d22) (w 0x20a44b2883291d7 0x2244622889c92cb 0x9e44b28a09170a 0xc2e485d10b8e)) (q (w 0x28dc600830d0e5e 0x171c3b78a9511d6 0x3400185c90ba2 0x1cbc4a0896291d7) (w 0x20644aa890b010e 0xc34475883b0fce 0x17442e3876f0632 0x1c1c00680030b92))))))) (q (q (q (q (q (q (w 0x141c33f89c08edf 0x1a6c304865d148e 0x1dbc2e7800291d7 0x17c4674400d801a) (w 0x348a3b7c72f063a 0x124c3dc49638bce 0x5c00e878e8f73 0x141c51f49658042)) (q (w 0x1934315872e9383 0x28de2c082789413 0x2e16168819d1839 0x193435d86291595) (w 0x8ac1128b79148e 0x160c2ce8ce70b36 0x216c42e869b0c12 0x171c0e385d50ba2))) (q (q (w 0x30761ed8ccc9803 0x1ae461ac4af1831 0x33360068a9510ca 0xc4e3f583130175) (w 0x141c18989cb0f8d 0x216c3a58609148e 0x1274666885d0b92 0x206c41a85c70d22)) (q (w 0x2a5443286b91802 0x34f2189c00d0006 0x1d2e353821513d6 0x10524dcc3af1371) (w 0x16fc322822902e2 0x1e5c1ef81bf131e 0x1db45bf80e101aa 0x1a7c3f5890d010e)))) (q (q (q (w 0x121c67941719036 0x123430786548453 0x1af418b82291596 0x5c2114c7eb0d76) (w 0x17542e4885d0b0e 0x174c42983130b8e 0x21620b8c00d0006 0x18ac135840b0282)) (q (w 0x213c0b88755083a 0x175440d83130fd6 0x172442e85d310a6 0x21920a0c00d0006) (w 0x21741148141186a 0x174c2e4881b10a6 0x3400185c70baa 0x18ac243864a8283))) (q (q (w 0x160435d82151596 0x5c630487eb148e 0x192c32684071a25 0xebc0b887550c56) (w 0x21742c18c950b36 0x1fac2ec85d110a6 0x5c6304869f0b8e 0x195457e840f07ad)) (q (w 0x173c13588530c9a 0x291c42e87550622 0x2b5c2ce867f0b06 0x18240b8881b033a) (w 0x171c3f5814110b6 0xc4c34f800d0006 0x3454a8b30801b 0x189c3148ad0801b))))) (q (q (q (q (w 0x8a630882148283 0x19cc337811f0a09 0xf5e3148c108627 0x2c2a207c24d0c99) (w 0x95420744158b9a 0x339c112859c84ab 0x1aec29186d6881f 0x14160d58c5a890f)) (q (w 0x29da486c5db17c9 0x1af44c0498f8e1a 0x185429886ce9303 0x1b3c33f8ce69397) (w 0x2c2e2d2829e95fb 0x1b525f2c2890e79 0x260619386d31302 0x44a194c2e90651))) (q (q (w 0x14ac4c04c1182be 0x27d606d89f49303 0x114a62dc06d03b5 0x157c60f403d807a) (w 0x28763558a1c88a7 0x307260ac5e71829 0x1bec5aa4c1d8bc2 0x2a963518aa48df7)) (q (w 0x252a5aac705195d 0x5ec65a494b8d36 0x1ee638287b8983f 0x272a1ebc5e107ad) (w 0xe3c2dc49cb8d36 0x220e10e88828b73 0x2b6a61bc00b186d 0xe2c3a94adb8d2e)))) (q (q (q (w 0x2d1e2e88b468ea7 0x1d25c7c6ab171d 0x2c65340758016 0x10961c68424994f) (w 0x342a015c38d0055 0xb444244caf8d2a 0x2d2e5a58bbe9093 0x1efa466c2d71199)) (q (w 0x1c0468b47bf85aa 0x2dfe5c38b7e977f 0x27924c0c69b1301 0xe3426a49e58d32) (w 0x17fe38185fe89ab 0x2cea007c38b001d 0x1a8c5c2438b8cda 0x8fe0da823e9677))) (q (q (w 0x8225c2c6950b21 0x173466042098d2a 0x1b2637c86c8996b 0x300249ec7051279) (w 0xe3449c417182e2 0x11c659384709273 0x2ab25a6c6991699 0xc944ae4aad85aa)) (q (w 0x1044499495d8d3e 0x85422883bd0826 0x8bc0d38b870522 0x131c2cc813d0022) (w 0xaf434186d70d12 0x39c15c869f0a5e 0x2a940f240e7864a 0x79634d8c1e827b)))))) (q (q (q (q (q (w 0xaa1dec5cb1739 0x1a6c3df402b809a 0x104e34b8cb48823 0x24e2228c3250d91) (w 0x10445564599964e 0x1efe1d08a248d93 0x1b4c36a86bd0451 0x1b5a49cc3271267)) (q (w 0xeb6283839b075a 0x1d52495c5e71255 0x123c5bc864b0c56 0x24342cd81a30776) (w 0x1c1434f85db0b06 0x1e243034a258c12 0x5ae0b5864a954b 0x1f82556c25f1579))) (q (q (w 0xc441084abd8c3a 0x94c1454b9d8d3e 0x93c27f86f29803 0x179c128864d0a66) (w 0x18bc3ae8bbd0c12 0x1be435c8a470eaa 0x1af4117801284a3 0x4e5b986d51642)) (q (w 0x14ce3e680cb1075 0x25ba590ccad1099 0x1c14192852b0026 0x2dce3aa8b7e8027) (w 0x20aa5bfc87b1041 0x307e50d88290b92 0x12744b483ad0971 0xeb634880030b8e)))) (q (q (q (w 0x32d641385d1117d 0x21ec5bf85d31051 0x20cc2e888d896ff 0x143c28484d49983) (w 0x12742678051058e 0x1ae437c8c34858f 0x1b9226ac003183e 0x150c4db89f90a0a)) (q (w 0x135454a8c0a983f 0x2c844b444d58006 0xf5c4dc8ad1090e 0xe6c41985d9113a) (w 0x171c673822b0b36 0x182448685830006 0x11942384b218d36 0x12742a189b7086a))) (q (q (w 0x10d636b86af001a 0x1a6c1eb89b916ed 0x1abc50b44718b06 0x1aec1eb8ad09817) (w 0x1a4448443d78cee 0xeea484c6090d36 0x193c203c407088e 0x107c2dd81c113ba)) (q (w 0x19dc35e82150c56 0xb6464a82ad1212 0x24342cd839b0086 0x171c24e84b10b06) (w 0xc697800d06aa 0x10e26a86090d36 0x192a0e0c5a906d1 0x291c24987550c5e))))) (q (q (q (q (w 0x182435c86f904a2 0x24243ab83ac93bb 0xc944c386e50d5e 0x1f5c19c893b01e2) (w 0x2c9c5fd86090d36 0x150c26789b700a2 0x7060e0849d001a 0xc24e8543136e)) (q (w 0x23aa3abc00d0016 0x1c1424987b902d6 0x27746608757196a 0x182402181e905b2) (w 0x1a4424e84b109aa 0x34bc00683550b8e 0x298426240438006 0xce460f416b8a72))) (q (q (w 0x103c53f8b208eaf 0x182434d80030b8e 0x2c8437c84d50b06 0x8ac33b8908881f) (w 0x243424e8ce7081e 0x1a6c2c1859b0736 0xc2e384d50c12 0x2ef433b841e881f)) (q (w 0x12dc3aa850704aa 0x160c2cd839b11d6 0x224212ac6090d36 0x209c1288a618bb2) (w 0xf5a128cd2f118e 0xc9444e89091372 0x1be441987df0bb2 0x94425b82550a22)))) (q (q (q (w 0x160c2cd839b081e 0x171c348849d0962 0x182434d80031a5e 0x10ec3a9425189aa) (w 0x13342b780b300a2 0xe6c4ad8539099e 0x141c25c84b7005e 0x32d466083ef0eee)) (q (w 0xc24e825103d2 0x94626a85870d22 0x1aec413847114c1 0x8ac48484350cee) (w 0x141c48685a7042e 0x160c2cd839b096e 0x171c26a86090d36 0x1a44128849d0006))) (q (q (w 0xc2e38756886b 0x11c23a9c00d093a 0x1f4c19284870a82 0x10c3a9833901ea) (w 0x25a405f8691096e 0x339c128859b0736 0x182434d8583086a 0xc2e3800d09aa)) (q (w 0x29844134043893a 0x94400180430ea6 0x16a416388448087 0x10d61c6800308ca) (w 0x26dc0f483ef06d2 0x10c65a8543164e 0x127400682510006 0x150c4db838d0382))))))))) (q (q (q (q (q (q (q (q (w 0x12741288043196a 0x10e26a800d0006 0x18b453785d109a1 0x1ddc325851b0a4e) (w 0x171c0f48cc10926 0x5020e0c7050c12 0xf5c3258bbb0a36 0x28941d7849313ba)) (q (w 0x7042c1840f0b36 0xc69785c70962 0x1c1426a86090d36 0x8ac67341418086) (w 0x30fa0e0c583121a 0x7040f487b904be 0xbd4304869b0b8e 0x124c60787b88457))) (q (q (w 0x8ac12a875503d2 0x10c382814111d6 0x1a4424e84d50c12 0xc697800d0b8e) (w 0x133422e82c68087 0x213436285d317c6 0x132446888df1112 0x5064638003093a)) (q (w 0x8ae18b89d70e95 0x1be4313816b1831 0x3424e81410d72 0x5ae2d380030b8e) (w 0xfcc017845b0849 0x12e425b85630166 0x1f9448b850709fe 0x133c26683c300a2)))) (q (q (q (w 0x1be41ab8c190a72 0x19fc338817b0282 0x1274264816b0cf2 0x169c021800d0006) (w 0x13b454441418d22 0x26f461e416b8006 0x6ac0bb8671122e 0xf0c62f84c50fca)) (q (w 0x1bec1978539099a 0xd5c3138c190d4e 0x504382816b0d72 0x10c00185c7093a) (w 0x210c2e488448283 0x94649f88be82d7 0xc0a0886902d5 0x2a020a0ca95001a))) (q (q (w 0x243437c828b03be 0x50469a86090d36 0x25120b5ca950086 0x1c140f286090a56) (w 0x26d42498cf484ab 0x22a428d85270776 0x67c0b5870504aa 0x12c42c1890d0b36)) (q (w 0x341aa80030b8e 0x504304869b0086 0xf4429d8a8682d7 0x141c3bb88df11b2) (w 0x50424e8969096e 0x956348800b02d6 0x314163c0cd131d 0x24bc0538ba7053e))))) (q (q (q (q (w 0x127446f88d9050e 0x26ca1c6c00b0d22 0x1be449b83d185ea 0xe6c56b817d071a) (w 0x1a6c021869104aa 0x340b581410c12 0x7b60f6894a84ab 0x25c21c6c50710f9)) (q (w 0x14e433c8a8305d2 0xa1c54982f503da 0x95446386f9126e 0x10c00683550d22) (w 0x9560a086090d36 0xd9412f89e30ca9 0xbd43e2815b07af 0x1be449b84510a0e))) (q (q (w 0x954426882f1082 0x161c00185c7001a 0x10c0a086090d36 0x1b941fb843484ab) (w 0x26dc593833f17c6 0x34001849d0a86 0xa740be8ad687e7 0xeb425d82f50736)) (q (w 0x1a6c0218691093a 0x16a426643ad8c12 0x22fc19f85550dca 0x34001849d07e6) (w 0x2d3212ac25502d6 0x19e437d43f38d72 0x149c17a81ed14de 0x1ddc49b82870a36)))) (q (q (q (w 0x1c14304869b11b2 0x260420d87de83db 0x79444e87b904d6 0x340f685cf0e0a) (w 0x10c0a0816b04aa 0xfca1fbc0030d22 0xfce38286090d36 0x14ac1f980cb1299)) (q (w 0x7b42e783f70eee 0x10c0018691093a 0x9542b2816b0282 0xa1c0538a3483db) (w 0x31447582f50672 0x12740f6800b075a 0xc2e3800d0d22 0x5042c38043038e))) (q (q (w 0x1d62053c2550e0a 0x95405388450b9e 0x2d2a053c00302d6 0x21c3ef876d01ba) (w 0x2a2425c851105aa 0x1a44001849d118e 0x141c1e188508283 0x1a4424e84b9099a)) (q (w 0xd5c053869f0086 0x1be460c85390d4e 0x5ec2de416b8d72 0x1a9c0b581ed82ee) (w 0x1a7c2e381410c4e 0x5060018043014e 0xb54043876d16e5 0x29c34f88171512)))))) (q (q (q (q (q (w 0x50405f80030086 0x95634f8b7282d7 0x1f94043846f1995 0x132416a82550eda) (w 0x306405f80a70086 0x7b435386b90df2 0x5040b586270d4e 0x9420a0c0030b8e)) (q (w 0x340018141101e 0x29c0218411152a 0x1d5455d8214801b 0x172440441418d3e) (w 0x172444a416b900a 0x173c46441ed8ba6 0x295a0f6c1ed1126 0x5dc0bd88170c4e))) (q (q (w 0xeb63488ad484a3 0x18ac3b68ccb1441 0x174c69d43f3841a 0x31ca1fbc5c7100a) (w 0x1db451086530816 0x504106826b0c56 0x127426483ad1792 0xfdc00687050b8e)) (q (w 0xc02180a705aa 0x18ac52f83f2841b 0x2fc12a820304d6 0xfdc27681ed041a) (w 0xc2e384c905aa 0x3438280a70086 0x8400b8398841b 0x19fc523893d003a)))) (q (q (q (w 0x32644a5851b0a4e 0x1c14106819d03ca 0x3602180a7001a 0x10e33f86710da5) (w 0x1d4414e818d1101 0x14bc57040a78d2e 0x9563b78912841b 0x231a1d6c26116c5)) (q (w 0x149c60343f38df2 0x32dc1c343f78a36 0x8bc0d4440b8702 0x85201ac1f1006a) (w 0x5ec48b422f849e 0x29dc053440f8cfe 0xbe41808710814f 0xbec1818710884b))) (q (q (w 0x11462828930886b 0x11c617e87330539 0x307a26ac69718b1 0x134a282c54311de) (w 0x14ee07c82cd00a6 0x2a9a2d4c3c30801 0x1a5e33b867f0d5e 0x10dc00e80210725)) (q (w 0x2f6a1dac3b9076a 0xe7e2028403073e 0xa1c0c2817f0009 0x47401040058016) (w 0x147c2968ad2823b 0x140439280d08773 0x128c65f40d18016 0x1cce334829e8947))))) (q (q (q (q (w 0x1d2e1a481ad1379 0x1a23a8c5130e79 0xf8e1f185c508f2 0x1c3223cc0f9159d) (w 0x231a3a9c0c1018e 0x1d66274875793e6 0x1d663ac84e91081 0x24323a9c7530869)) (q (w 0x27cc45647e58d36 0x1d660068759107a 0x2a5a428c287152d 0x94c397487d85ea) (w 0x24d2454c385070e 0x23ae39786cd06ee 0x2b6a484c1a70581 0x1dbc6784931818e))) (q (q (w 0x11ae23586508edf 0x28249ec28716b1 0x5f437984770b5a 0x1cbc14f862f04ba) (w 0x6ac197837f05ea 0x3dc1438bf91202 0xb5c5ec816504fa 0x2bac667837e8143)) (q (w 0x28634980a084bb 0x7c42f688f50fe9 0x5dc0ba82d704fa 0x34e43f144779012) (w 0x1b3462b8562927f 0xfa2366c6f30a3e 0x9442e285e108de 0x251600d817702f6)))) (q (q (q (w 0x26524a5ccc706ad 0xdfa4a6c2d7010e 0x7024adc27d05ae 0xe7a4b4c6090bb6) (w 0x15c41d283c50a16 0x1c42418a5d0806 0x331c4ad439f8bae 0x260607b8d1a878b)) (q (w 0x26d63de848b0ca1 0x18bc37985390141 0x28618e85f10e5e 0x2842a280f708ed) (w 0x4a40a340a1878a 0x276c0a780f70ae2 0x276c29d84a301a2 0x2a40128095050e))) (q (q (w 0x42c263803d1742 0x12640b283850222 0x17bc329847d1886 0x31ac33d85390eee) (w 0x18bc01986f30d9a 0xc3439785f104f2 0x3426482f5063a 0x2e642758be70aca)) (q (w 0x43c1c1403d8d3a 0x2bac30885f104ba 0x26041e588208153 0x2252087c0f709a6) (w 0x43c094c7b70906 0x19437985390ae2 0x17c405482810c7e 0x244c57585070c22))))))) (q (q (q (q (q (q (w 0x13ac5f3869d007a 0x20242a2810e807b 0xf605084eb007a 0x1dbc31389451831) (w 0x28635386b90db6 0xf634e84c9007a 0x1b142758cef1139 0x19940f140a98992)) (q (w 0x33bc42e410f8936 0x1514006892d1296 0x15146778910828f 0x2840068319108a) (w 0x1f9a0f1c4c90d3a 0x82e0ba820b153a 0x21141e2c2d30a81 0x82c2f88cef0092))) (q (q (w 0x2bac30884c90142 0xf161e289108417 0x2bac3088b931211 0x11de0bc80150fce) (w 0x124006820b0789 0x1ae452384770be2 0x13242b28aeb0c22 0x244c28f84c30a8a)) (q (w 0xdfa024c69d03c6 0x26b20f1c27d05a2 0x2f2402181410cee 0x20ca021c31912ce) (w 0xe0a105c981008a 0xe7c5a787bd02ca 0x14b45688c1d113a 0xb2c021832f0a3e)))) (q (q (q (w 0x23f425181ab0786 0x237c40b8bf909a6 0x4f43ef83191112 0x15940224043909a) (w 0x32543158214873f 0x176c51b85810c9a 0x10c46886090b06 0x82c46c839f1066)) (q (w 0xc6440b856501ee 0x213409e87df029e 0x34677892c8087 0xe7e19780d88417) (w 0xd5a105c5450415 0x1514105885d073e 0x65415d420b81ee 0x2e6c2d1439f85a2))) (q (q (w 0x80c1038352878b 0xc742f8803288ef 0x80c10383508067 0x1a742978bfe840f) (w 0x2ddc31686cc86a3 0x1eac28f836706ea 0x1a745cc877715d6 0x13a446343678c12)) (q (w 0x29621b3c4c906ce 0x8546628c4311d6 0x147c186880116ee 0x5cc3bb8aeb0f56) (w 0xdd6304869d1732 0x28fa24cc9f31081 0x130e34e84c7017e 0x12243b984750ca1))))) (q (q (q (q (w 0x168c61084c688eb 0x1cbc13c89348a83 0x156460c430d861a 0x36607b80d88ae3) (w 0xd5c60c8539065e 0x1b3635c8409117e 0x22f4366800d1241 0x3dc04e46cd904e)) (q (w 0x1a0c07186d8813b 0x1b6634e8319148e 0xe960c383a50b21 0x14e467747738bae) (w 0x17c445f86f31242 0x3426480a10c5e 0x1eae10188010d3a 0x1eae3d58499118d))) (q (q (w 0x1d5a3dbc72f1265 0x9f434e880104ba 0x20043d5872f05ae 0x14b45bb425d9082) (w 0x6c467247578a3e 0x23ae03887b28f57 0x300a484c25f1849 0x19a452449118aba)) (q (w 0x502489c0f712d6 0x1854603492d9792 0xb5c62249338d9e 0x25160d889ae926b) (w 0x209a4a5c26f0e5d 0xf445f4981807a 0x26b6264869d0142 0x23a41228b0d0f19)))) (q (q (q (w 0xeac32d83bd147a 0xa7433480b5005e 0x180c57582f5152e 0x343454d858f0886) (w 0x34391857f030a 0x22f205ac6930db6 0x26044d680b5007a 0x132434e80a103d2)) (q (w 0x2d402486cc816b 0x1b3440786cd0416 0xeae4f98832816b 0x1d4c087852f0fbd) (w 0x240407b8347099e 0x2bdc483869d13e6 0x289c54b80bf0d26 0x14ec1d585d5030a))) (q (q (w 0x43e14384c90d8a 0xeae068874d11b9 0x2d414b810f0eb1 0x43c4f988d0821f) (w 0x261c461410f816a 0xcfc0aa8be31352 0x150c5968543164e 0x13243628042877b)) (q (w 0x48c221c8650087 0x231a267c10f016a 0x133e26780b50246 0x15da29dc4251895) (w 0xd8a366c4810a26 0x14ec391c33504c2 0x2ac43b480bc8e9b 0x20dc1de884c817b)))))) (q (q (q (q (q (w 0x19944db478d9032 0x8642ca858f07e2 0x1cf421283651106 0x1da45e48141046e) (w 0x15d42b9847f0a0e 0x2cb40ad8ab10d9a 0x20b44198a070f86 0x1a3c264881d0fc6)) (q (w 0x8dc29d44258ba6 0x142c3b48bc90282 0x15d42b9847f0a0e 0x1b3440b88df0016) (w 0x13243ef86c502b6 0x2c1de813d084a 0x133c3c6813d084a 0x2f21dec0b5021e))) (q (q (w 0x56c217857503f6 0x4f42a18b2d0f9a 0x225c410883b113a 0x43c05a83bd10ce) (w 0x1bc68440bd899e 0x188c3c585350e36 0x1b944fc8551048a 0xce425180f911de)) (q (w 0x21cc59684091346 0x43e69688271182 0x43a0fdc333082d 0x2f444888c70aaa) (w 0x234205ec0b5099e 0x2d605a80bd0246 0x2f622180491069 0x110c14b80490415)))) (q (q (q (w 0x13ac05a410f852e 0xcce2a1809c816b 0x1a3c20a81c90781 0x20cc4c08048877b) (w 0xf2c64644179036 0x171c4108425861a 0x20ac1cd83b1076a 0xc644b4854115fa)) (q (w 0x19fc34086bb063a 0x182434e8bbd0cba 0x141c50944438fc6 0x1f0c20b85430886) (w 0x2d4304881b041a 0xed4212889c841b 0x2364660839b0762 0xc7418c89690a82))) (q (q (w 0x205c33f86810d76 0x1fdc3bb8bbd0cba 0x18242c3869d001a 0x51a212cbcf082f) (w 0x53c3ef4147807a 0x105c29781470887 0x2f608780bd084a 0x11e425183431615)) (q (w 0x306c349810f850e 0x1b8c32e82f5164e 0x2f42a18bbd0d5e 0x20ec53e8c8c828f) (w 0x9e42f3839b0ca2 0x25a43f38afd0a82 0x182434e8319063a 0x1af4340867f0cba))))) (q (q (q (q (w 0x122c1da4417977a 0x38c13884c70ca2 0x1ea2212c1590f52 0x192c13885e715f2) (w 0x10942ba847d0ca2 0x1fac41a892d083a 0x1b7c30e8147082e 0x197434086af0d76)) (q (w 0x150c304869d177a 0x2cac2d24147817a 0x128c087829f08f2 0x150c17a8b27050e) (w 0x5643d1410f9836 0x7c00a801b0f82 0x18743288281146e 0x43c52386af0dbe))) (q (q (w 0x43e29785430c12 0x43c0acc14f0f8d 0x2b4a087c52f0d26 0xc3618c87e7061a) (w 0x28dc0ba83c50fcd 0x1abc36f861d0ca2 0xc34523867f0d06 0x14b428f86090d3a)) (q (w 0x15bc23e810f02b2 0x51c283852f0ae6 0x339a0a3c0bd0a86 0x197433f831d0632) (w 0x43a186c609177a 0x150c2b9856f08fa 0x704422410f8a0e 0x19320e0c6090632)))) (q (q (q (w 0x28dc0f489650c52 0x14b408781c112c6 0x5c4697830d0a3e 0x51c2e385d10bb2) (w 0x182434e820d017a 0x281c49d40bd816a 0x43e35784c9122a 0x28b447481cb0e65)) (q (w 0x22741e584010d8a 0x27c434984c911b2 0xe6c1d881e9021e 0x3414b89690986) (w 0x1a043bb85870d3a 0x43e32e82f5177a 0x1a7452282b5098d 0x97c13289b4828f))) (q (q (w 0x51c1da863106ca 0x205c49685fd02b6 0x18242c38915109a 0x2ef435d86810eee) (w 0x2ef20a3c65d05ea 0x3408781471816 0x2f605a80bd071a 0x1264463836706e9)) (q (w 0x43e05e80b50db2 0x24dc2978c910fa5 0x2d4304869d0eee 0x51e05e810f10b2) (w 0x21620b8c2710429 0x51c463810f142e 0x2d45de86af017a 0x1f4c63f88588383)))))))) (q (q (q (q (q (q (w 0x231c08781c10a5e 0x291a0e0c0bd028e 0x51c46381c11816 0x2d405e810f10b2) (w 0x2f60a787c4816b 0x1f9a087c41d17dd 0x1c1c40d4147970e 0x2d41998b308383)) (q (w 0x27a428c420d8aca 0x836407820c856b 0x188a199cb2711bd 0x2d21b3c6df0492) (w 0xf446c43758e0e 0x18ac3db438d8e0e 0x15cc23e85070ca6 0xf21d8c7070aea))) (q (q (w 0x10a01ec0a90e0e 0xe32021c7070092 0x53c1d8403d807a 0x178c05082510fbe) (w 0x1a742648043007a 0xb5c383827d132e 0x276a01ec09d041a 0x1cba021c131025e)) (q (w 0x2bc1c3838504ae 0x203c10588648093 0x194a01ec09d007a 0x29ec3d1409d8df2) (w 0x5400d817502ee 0xf5a050c27d003e 0x2a6523850705ea 0x182435c87770df2)))) (q (q (q (w 0x19fc2e2412f8bd2 0xf62a2803c8263 0x1ae430480a90eed 0x82e33c8cc88153) (w 0x83642d85d310a5 0x214a1c6c5d30fa9 0x22721d8c85d0b9e 0x20ea1e2c8d90b9e)) (q (w 0x9721ebc8450b9e 0xf442c80451666 0x105e55c8a4884bb 0x1bcc20ec53919ed) (w 0x2162212c61d0b5e 0x97612e803d06ea 0x16ec2de806707d1 0xf41f980b486eb))) (q (q (w 0x97205ac25d19c6 0xfce01e884110d2 0x25ac47382851375 0x97434e80e305aa) (w 0x39a12ec3f3016a 0xfcc12e87d305aa 0xf627480b5007a 0x2d63aa8a690281)) (q (w 0x50640285d30fe9 0x2b0212ec0b301a1 0x5745c143f3829a 0x130e1d08b848933) (w 0x131e2fb85f5193d 0x133e34783a116a1 0x2fd228cc62914e1 0x12e2296c5f70bea))))) (q (q (q (q (w 0x6b468a453b9342 0x46608c82e68a83 0x16f42dd80670385 0x215401e885685cf) (w 0x240465988ac8aa3 0x20f4272889f13e6 0x1448d45f789d2 0x24044568341126a)) (q (w 0x1fe4453856513e6 0x30427284e9113e 0xa7c3e78237018e 0xbd418f872f13b6) (w 0xa1c2fb866d0da6 0x21544b3883d0d26 0x13a435d851b0ff2 0x105c60c88a48183))) (q (q (w 0x338c07b8337115a 0x227c35d85651242 0x30606084e509d2 0x31e0bc817b0d15) (w 0x105e308831d0da9 0x17de41e800d107d 0x17f601e800d0f29 0x7c00a801b0ffa)) (q (w 0x18a61d08b188c47 0x18c641285d51161 0x1b665b2800d180d 0xfaa399c6a9163d) (w 0x26f23c6c469003a 0x32c4ed47f78696 0x1a44349883c9187 0x276313809c91bb)))) (q (q (q (w 0x241e31983e10989 0x7ca0c5c18b0b1d 0x24560cf85a1006e 0x24b653280670515) (w 0x1e6a49bc5e31871 0x259e30e86270dc2 0x31724c0c8e70f2d 0x268e17a89a1866e)) (q (w 0x15444d6c00310ad 0x26d617f89f0935f 0x26de006803d1141 0x17024dcc2d10c35) (w 0x1aac1ee817702f6 0x157c56949bb8ffa 0xf42fb49d78ac2 0x9f463b45f7907e))) (q (q (w 0xb96172871a93d3 0xf561ea85b90ebe 0x60420a821d03ad 0xb34146871a843b) (w 0xf543128b050f16 0x294a1eac0030d22 0x1f9220ac17b02ee 0x197c1d247e58c12)) (q (w 0x259c5a980b30a82 0x271c624892f0156 0x1a4c0c282870672 0x1fbc00d8015003e) (w 0x1aac2de861d101a 0x2f021d2c17702f6 0x266c3fc8bed0396 0x31c331865f094a)))))) (q (q (q (q (q (w 0x7c19c869712ce 0xf0c2de801b002a 0x5ec0bb86ab0b82 0xe943f3869f0d1e) (w 0x1e0440b877f1a5e 0x5d42fe879d0fca 0xe9600d8015003e 0x2f04503c4e10f29)) (q (w 0x17f43ce898300d6 0x260e00f801b002a 0x31e252869d018d 0x10a469485670531) (w 0x8f41d089e10412 0xb543f880c70ff2 0x198c32f86611306 0x1b9434b896709f6))) (q (q (w 0x1e041d281410672 0x1fbc0ba88170fca 0x17041e1878f101a 0x1e7435585bd0c3a) (w 0x7c00a88130bfa 0x189c0bb817b0036 0x17f43ce86ab0b7a 0x540bd81771026)) (q (w 0x1e5c404801f0036 0x31e00f801b002a 0x204a0a0c4410879 0xe963fe82098bfa) (w 0x10f600f801b002a 0x6c00f8015140d 0x5419b87968883 0x1ce2252c01f0036)))) (q (q (q (w 0xd7c1b183ad0436 0xc244f0856d0ace 0x1da42f187870efe 0xe841fd847f100e) (w 0x7c4c385db0f02 0x20343f7801b002a 0x139440044fb8b8e 0xf0c3cb84fb12cf)) (q (w 0x10f440484150882 0x6c00a878f018e 0x1cca063c4a5003e 0x157c21b44fb8ab6) (w 0xbd437c8c1912e6 0x1ae427d880118ba 0x1cce409841507c2 0x204c27d89fd1001))) (q (q (w 0x7c3998023029a 0x1d6a27dc01b002a 0x13ec29c88130d56 0x110425280c70f36) (w 0x544048797087a 0x2002063c01f0036 0x187440b84e5158e 0x1e5c40b8339018e)) (q (w 0x189c00f801b002a 0x7c1d28809018e 0x26ea063c01b002a 0x204c2fe83a58bc2) (w 0x202400d8015003e 0x7c10440c7818e 0xfea104c01b002a 0x1e7221ecbab078e))))) (q (q (q (q (w 0x6c00f8015140e 0x129612f89988883 0x1fd227dc4e10f39 0x5d42e385cf133e) (w 0x2604011473382f6 0xbd400a801f0036 0x260e19b82c89303 0x204a4cfc4e50f39)) (q (w 0x5e41608981064a 0x51a4ddc7e702ea 0x1f9c06e89810216 0x260634f88128217) (w 0x1fd2085c7e70216 0x26044dd4a1789ce 0x10da085c7e70216 0x291a4c0c55f0ac2))) (q (q (w 0x168a4ddc6b90df2 0x5ec0ba869b0c12 0x31c5c8877e9443 0x7c00d80150f2e) (w 0x5ac60a87f4944b 0x28b62d381750b9e 0x14f42cc89870dcd 0x1c1440b88010672)) (q (w 0x20343f789730df2 0x1f0453b87130872 0xbfc17b82fd1026 0x2e9c40689db05ea) (w 0x283a2ccc287145a 0x1fbc53b870d036e 0x13e416646e7901a 0x1cb432d8191036e)))) (q (q (w 0x13e640687ef0e32 0x196c0a8874904cd 0xcc44de835f036e 0x71c3f7821909f2) (w 0x33437389b3144a 0xa1c5d38599018a 0x11043488797018e 0x6c00a82090216)) (q (w 0x3343738999003e 0x31c5d38599018a 0x82414384410f2e 0x42c00f801b002a) (w 0x9f3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,2150150837085292667578302660231172),(4,139101979811997),(5,67),(6,16979255381),(7,32040076413534073967386652),(9,76472970819332340091953300),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,3689691127350883926025),(25,9408979023550479835298),(26,586853704731351957705168593062),(29,125355601207437),(30,16980287575),(33,51130847731741),(34,1008923427472842921),(36,42540427829788425608248226529974296712),(48,1035941177416278159),(50,85771571437601),(58,2656412220204165152772),(70,7563957791726800871560),(72,631419243840446821342454792354),(75,11073396756),(78,9408979015856448733360),(80,869295894494994448),(83,8194355953691415560143200380420102),(84,633902378470212595669413666848),(85,454899300049502253),(90,77380587498728999716429986),(93,9335047910077265846336),(94,810733701343641633),(96,9445872500154973249620),(99,12886237286),(104,3099179116718851145732),(107,6678478045741919027240),(108,6308945982),(111,81919253839900),(114,522469789684899860),(115,1139527816062607517),(116,72240106916522971331068040),(122,418870503634346005),(129,9298059839188765515870),(133,12886237236),(135,1139514613868953628),(139,1099008066954502340),(140,4501284810151336230941),(142,75566055071188231870718099),(145,1040471),(148,8486403073003550941265),(149,1139534412930949277),(151,77078356084351136831119392),(152,9261373541367915528358),(154,1153061707440578750),(158,1153060607123431581),(160,468425493705203782),(163,1098981675520778292),(172,864776896872185889),(181,126459139350633),(182,1153061709118496958),(183,224307217989731),(184,837766849014022289),(185,1148557008569901229),(197,35062833733974060490399749),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(210,810742502202318980),(211,1026915284316102788),(212,1026919682631049348),(220,10847144907794660253702),(224,1157564203729944616),(225,95668787273862),(226,126455515504774),(231,995348848862035985),(241,9445602264933595521193),(242,139103590228131),(244,126457260343401),(245,119989023840511190087385094),(246,126459139653737),(253,571992890763640861),(255,114905475432480),(256,32038895677780574146494492),(259,12886466733),(260,1335383),(261,9445881522747726225598),(262,1026930679089012800),(263,9335115478367811158180),(264,73752887558569537844977832),(265,110621361574201334557949990),(266,102266259734690),(270,35062686155517867629813798),(276,1139541010336301218),(277,348491517697194590451075377167460298203298),(278,9408879931166014644392),(279,860289795288826018),(286,382841706011574301),(287,57181517258799),(289,3355828239),(291,9445602263833614033056),(296,127558852305022),(298,77078356151939224357576866),(302,3099179117818564100100),(313,633902376256405123706484179104),(315,869296994543485073),(316,106115355779234),(321,4280086028997496553522),(325,140203236565158),(332,262472305979671133941301526556),(334,32988905898004),(338,900801844728102964),(339,1567305453124837404),(340,1144031959606591520),(343,35062686146501874832449572),(345,436884902143926289),(346,262471399174598936929398964252),(348,846777897163456660),(353,633901771793477300343650123924),(354,9335097462319832473769),(355,17613995112394178188941906138840055814),(368,9408979015304679571509),(370,973055933638228861789749477414),(371,74357719601440902301991080),(377,9445881518899099820187),(388,13429698115552707969092),(389,869298643609600157),(390,633901773675261395036309823656),(391,851279847053607069),(393,9039904516195933970589),(395,102266461036706),(397,633902376256387104909458407581),(403,1139514621251829917),(404,7084410015749225414812),(406,623990997887383082222459519124),(409,17046528094),(418,8523595835),(424,9445872513898264404125),(427,140204712976574),(435,110621398517228527652814911),(436,69826371108929),(439,31435797989182994966487072),(440,69823350833181),(442,609138438975003871660595593416),(444,436895897461628957),(445,495453140528185385),(452,80273342496835),(453,611612505554079163135789801636),(454,1026906483994468380),(456,99515802632276),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,73751596286481079238762665),(466,127007083225174),(469,1182081066944954317904660119170084953718407174),(470,571992889958408224),(472,1035937878343753792),(474,1031444175731146949),(475,9408852905719624155286),(476,9335047913926496256052),(477,954875284611965060),(478,4058770141607484596265),(479,1026937276696404100),(480,60480052568102),(482,1144040762612105321),(488,103911633887268),(489,105015239254048),(490,772460822341068900767429617575910729557109185769000714244),(491,1035937877538447412),(492,12027736550504854511622),(497,609136323133350497794323972231),(499,418870503634501661),(500,963883583378350214),(501,1035941177416278150),(502,1035945575462789254),(505,4362469405),(507,9335065932723455115348),(510,9334935305786890158132),(515,954878033323925636),(516,463926292795433001),(517,5192923329947298464132501670740128),(518,69825498677328),(519,77380587606840682627981486),(520,139103590326441),(521,486445391383273513),(522,1071983719337214115),(523,1153060607593291949),(524,125907236135081),(525,46733606690845),(526,14965989446),(527,9076843046387410395302),(528,1139538264443338948),(529,15053020595190753755202),(530,77380661150558818061180967),(531,923326993851793540),(532,454907547729051716),(533,4280027476153818316805),(534,932334193106534532),(535,53332622811168),(536,138553096519884),(537,986377388634980484),(538,14905446626656480772125),(539,119860593524899),(542,3837386691974577856580),(544,10939449428),(545,1144000075715584033),(549,1153052362061488304),(552,574473998380395573308752715798),(553,1148538315932745878),(565,9445804952207943655600),(566,16040058977),(568,292763115857379348),(570,633901773380081959710890524832),(571,17047216301),(572,47832111587335),(578,262470492148165809933201719312),(579,9335151509363181977757),(586,1139536614907093149),(588,436900845800923153),(593,6308945939),(594,11878801468),(595,314470321470415540720478142508),(599,14965989461),(607,50583239688212),(608,157908300264026684373581145366796356141092),(609,3837377684775725768740),(610,9408911461862038323398),(611,58830784634918),(613,4685941425714160476201),(615,481942341511979081),(616,981897982156013608),(618,454892702778335252),(620,56629009989673),(635,9408978994411810865312),(636,13758890147),(637,959346993972412502),(640,1751936540138848260),(642,8560329651540653170750),(651,9371648620262064889941),(652,9076843046387611984070),(662,58830784897094),(665,7379508363184359145493),(666,1769950938648330244),(669,4280059002999605207060),(670,122408425186410819356295234),(672,262463237744544753136515039236),(678,14315123785353289572356),(680,1139528366354497600),(681,9335065917328211648672),(696,9445881521098727366875),(704,1153060608197230779),(706,15436906723),(709,77380587498735597457416340),(713,1139536614907412668),(719,1062977070777794724),(722,2576128482901506729126833940480006),(724,896273505350877192),(726,6789194548878142374023),(732,32039670540121858879045636),(735,1071984270166769830),(737,125906229469331),(757,1040457421158785193),(760,1148524020670759074),(763,139102583685172),(765,1148556458812842023),(766,1139490979067232343),(767,77077322904563873509294228),(768,722988418814451728636589441028),(770,200118431940684),(771,200118431744044),(781,7121271967703197057160),(785,16980295843),(786,1648386740299874350),(788,35062833733975160203681865),(792,1026938374059794518),(795,1144045712428351662),(801,9408947491206262562978),(803,1842008532686258180),(812,54429382639636),(813,1787965337157812228),(814,1153060608197492924),(843,9261310487120478986302),(854,35738154827793),(858,139644487000149),(859,722988418703555085364703068164),(865,74357940935341590908985522),(866,139652338819167),(868,5192928277174057564567587775594644),(870,436891499951816733),(872,262470492295739760873408970758),(874,1153060608667254972),(876,9335034403677772824780),(889,1153061708313116862),(890,1135032463845400645),(893,1148557009711014095),(902,1823994134176776196),(903,76168082542343524180443156),(904,1819512527466643500),(905,1842030525603495980),(906,9445602263833815408807),(907,1751958533056086060),(908,1783483730447679532),(909,1769972931565568044),(910,3984965149814021595204),(911,292763115253374996),(913,35737282355232),(915,56631627399206),(916,3350811),(918,3252517),(919,1139516821281816738),(920,3350821),(921,1031441423595806823),(922,252559716987521837668862312452),(923,3350823),(924,21103644601263457654040081686669410348),(925,14352044320389790793794),(926,262470492037476332793191841836),(927,14499618272979467206722),(928,14905446628855839596585),(929,32038784983802034472189980),(930,1176501089039917271056484411686916),(933,69822545518633),(934,14905446628854698606621),(935,3350845),(936,17614238568165740544017971682778382365),(937,262463237855265752723526688774),(938,1139514621721690274),(939,9335061429123894853728),(940,1144053405653401687),(941,1148557009711120606),(942,1148557008569802909),(944,3252551),(945,3318087),(947,8412706195644597207197),(948,14942340130748496445506),(949,14610298737421724516418),(950,1040432680737775752),(951,77380661434358720699572386),(952,436899746289295377),(953,4280099542543949438981),(954,9408947493955041632418),(955,140204712960220),(956,262474119626695511910847709250),(958,80273342496875),(959,756685010740740136),(960,1026900988382969956),(966,8486484173537817460935),(967,900800198816596040),(970,954843394345042004),(971,864771401797632064),(972,138548264091780),(973,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(977,657604719426961424),(981,56630687735849),(982,77380587633839737786450082),(987,77380587606836832525205666),(988,1139536614907257008),(991,454910297112125460),(996,959367887847833764),(997,1008886589873487968),(1005,70126220825214540153864254),(1008,60480052568105),(1010,139103724937380),(1012,3984965149812410720297),(1014,1062977070777794597),(1016,810728206269186100),(1017,9408974512256620175567),(1019,8523259942),(1021,9408947485158948569250),(1023,382843355748802580),(1025,9408879921819226218658),(1027,468429892288651341),(1029,633901773785923822537653264552),(1031,6510272577),(1032,633901773084911518939671339176),(1034,9408708773487171616928),(1039,69825498579009),(1047,990890882524545076),(1052,9408978994413287415970),(1060,77380661164108104280064160),(1064,55529364168745),(1072,77078356160925530475372706),(1076,5839003701),(1078,1148544911525945506),(1080,35062686146492527439945764),(1082,3837377668281373466665),(1083,69823350874141),(1084,1134992872366907445),(1085,125357748199465),(1086,851235858467405865),(1087,1139534413736353968),(1088,19275956037725488262696618093675855876),(1089,490934144717955118),(1091,69825901010985),(1093,5838979122),(1100,869298094323564692),(1108,633901771793477297595206615200),(1115,2576121063724932449364843182899244),(1121,46733271146525),(1126,9445881489758484709533),(1130,468396903785209861),(1134,14228553845),(1136,63778855731250),(1138,4362567712),(1139,4362567709),(1140,463922444504809545),(1141,8264789916149677891593),(1142,7379526384728821727260),(1143,69825297276990),(1144,1031430429688086685),(1145,468430990793293846),(1146,463922444504735766),(1147,1153061708313116883),(1148,8254898198),(1149,8523595798),(1150,51682885394454),(1151,4161183766),(1152,5838979125),(1153,9445881522748330311893),(1154,6087948019062444695620),(1155,9408884439714182652111),(1156,797212457570738214),(1157,130304208306228),(1158,1099008066954502308),(1159,495453140528439366),(1160,1148557008704381135),(1161,56630687899713),(1162,604184865318429918686031954053),(1163,633901773896676362166604251298),(1164,274854729019115366590001463342),(1165,92365419872296),(1166,1148557009576755388),(1167,1148557007965921461),(1168,6443139144),(1169,15100182600),(1170,6443155528),(1171,123709420126280),(1172,522446697188958253),(1173,9335151505515361149124),(1174,140203236565127),(1175,3557064724),(1176,454892702778236933),(1177,42540427933790804372825411950757920852),(1178,9408979012005607579810),(1179,76473819464162810965336226),(1180,77380587606836831250038941),(1181,69827176415297),(1182,56628405936150),(1183,1044941227361370152),(1184,869296994543542434),(1185,1139548160047980764),(1186,35062759946998865365213225),(1187,833251697265803292),(1188,7822288786995836600404),(1189,1139516821281841314),(1190,110513871986854),(1191,9335178535359059820653),(1192,9335178535356911689821),(1193,1139511872942538909),(1194,101709120962600),(1195,314468809833471633322033012780),(1196,15089819494550180372486),(1197,1153027620231151785),(1198,1139511872942481555),(1199,9002970478057333629075),(1200,9445602264933595545769),(1201,77380587539272392754299042),(1202,981897982156275784),(1203,14429741152),(1204,76473561142190686250369192),(1205,5839003698),(1206,32038895677780574146437148),(1207,9445872513898734067869),(1208,9445881522749001416894),(1209,1153060606586618013),(1210,69823350833184),(1211,810736450055700532),(1212,954851638131720256),(1213,963858837386477632),(1214,8560158546095726952584),(1215,4280113056093489889316),(1216,1148540514956050595),(1217,4362485798),(1218,1153060607593250925),(1219,69825498669118),(1220,9445872507302470000848),(1221,9335052421375286984858),(1222,522464290582978580),(1223,2150098845719558045365482201071620),(1224,1153061707239112815),(1225,1008928926910300366),(1226,7416460413525734768776),(1227,9445872482560236716189),(1229,69823350849574),(1230,7121289990348647751840),(1231,1013390189500858454),(1232,6510092348),(1233,12684369985),(1234,995359295028215876),(1235,4685936918815998222377),(1236,69825498456112),(1237,9445881522749001547998),(1238,963875880353570880),(1239,1139528366354661440),(1240,626471413061253001856599474333),(1241,63775701377060),(1242,572010483352510493),(1243,139103254085719),(1244,7121258456904314945672),(1245,140204712960188),(1246,4161183782),(1247,9445804950009323200717),(1248,77380587539269637263237140),(1249,3837377660034230853670),(1250,3394583752918373408805),(1251,69823350874150),(1252,76473634987712128990462130),(1253,9445872513899338244253),(1254,436895898602479645),(1255,8523825246),(1256,3726625148993387438100),(1257,8412616123095850721344),(1258,9445602264932790042685),(1259,9408843898519966613556),(1260,1153052362061512877),(1261,4026966036),(1262,631425893153955256571476222114),(1263,1148555905367113890),(1264,454914145604223049),(1265,114905475416096),(1266,414377898519330836),(1267,8412616116498780954676),(1268,1044941228771451043),(1269,1040433780048076967),(1270,436899746289025041),(1271,495453140528119846),(1272,69825498456124),(1273,8523538485),(1274,8117414157133615865989),(1275,138549807693961),(1276,69825297104934),(1277,4280081520999218651204),(1278,436900846605959197),(1279,5839003686),(1280,9445881522749001547966),(1281,3557081110),(1282,47833453846550),(1283,968354193227153492),(1284,5192923327529889717900547305373858),(1285,936841641964216462),(1286,4280027464057848479773),(1287,4362510374),(1288,77380661434346623454322867),(1289,53332622934045),(1290,9076870068535266394247),(1291,14429741128),(1292,4058752127208035762198),(1293,126459138875433),(1294,1071983720276877513),(1295,3837377677628094578708),(1296,139103590449315),(1297,869298644079460514),(1299,55528894308372),(1300,2150190453584585906418744278794244),(1301,5192923313021008769871601545658436),(1303,9076870068535266418854),(1304,1031448573777617060),(1305,35062243352584862363623495),(1307,77380587539267994372153506),(1308,4949482416688578056022604863799428),(1309,69823350931488),(1312,633901768398830479986183807017),(1313,126457259827241),(1315,1153060609606852796),(1317,9076843046387410083975),(1318,77380661366797577248817318),(1319,1022420481855627428),(1320,1022418282630906004),(1322,1067447680156934276),(1325,1040457422433992870),(1326,3837359656632179826705),(1329,8412679160296561352741),(1330,140203236565190),(1331,9335151509363249086587),(1333,89618654216292),(1334,6494006103054195196039),(1335,1035947774888738918),(1337,77380661402821425928437922),(1338,9261364533069014925476),(1339,14905446628856040955950),(1340,15302557813),(1345,77380661434359819607212218),(1346,9371972920119111884869),(1347,123314344747336099095494722),(1348,1144039663100477545),(1349,1026937276695650388),(1350,15302295669),(1351,1026930678283706420),(1352,138553767559273),(1354,8523538517),(1356,7047444454062500708488),(1359,6087948019062310453316),(1360,465521072037195040879723323460),(1361,6789217066326187851933),(1362,224307687555116),(1364,53332421550112),(1365,56631627259945),(1366,6789163017631221293095),(1367,522470889196527684),(1368,572010485097168925),(1369,572010485097603104),(1370,9445881522747390746814),(1371,954875284611965093),(1374,131398552559657),(1375,1026918033095172228),(1376,4362469408),(1377,292758717542432797),(1378,468430992672604201),(1380,8523726945),(1381,981897982156210240),(1382,8523227183),(1384,1144034165945630846),(1385,981897982156111924),(1386,995359295028215828),(1388,8523620411),(1389,454892702778163205),(1390,486445941139210276),(1391,53331616145440),(1393,797227850733527078),(1394,35062833733974056664997893),(1395,7674714826158011170952),(1396,69825296998447),(1397,9408979022453853921468),(1398,77379960255384546129690686),(1399,4021795574921199894572),(1400,4021795576570601553969),(1401,4021795574921199894577),(1402,106113677393948),(1403,522476387627212836),(1405,1148557008100319422),(1407,468430990793490473),(1408,35737282281494),(1409,27491079413798),(1410,468430992672219143),(1411,3837386693622905561120),(1412,140204645933158),(1415,3837386691975785865248),(1416,106115557138460),(1417,4094124070),(1418,200118431785009),(1419,9445881511203122577584),(1420,4280131071041889673284),(1421,9445881522748330090677),(1422,4280113054993441464356),(1425,4021809092317285990449),(1426,1135017066924613713),(1428,69826371149918),(1430,69825297129531),(1431,604184865318429938479321612437),(1432,17248010304),(1433,141304223498304),(1434,1153061707843354814),(1435,2150158272886700134584118252052486),(1436,1148544913740849353),(1437,574473397053909698367259582633),(1438,572024229395554336),(1439,1144030860094988372),(1440,3837359659931050475552),(1441,1819512527936544812),(1442,1026940575633997924),(1443,56628070391816),(1444,106115557138606),(1450,1139538264174731440),(1451,9445881522748866920621),(1452,56628204609558),(1453,1148557007965880501),(1454,2150187984959095415146879673450502),(1455,9408947490108965724326),(1456,35062686155517870314430500),(1458,981902380337037398),(1459,9335151509363249086651),(1460,1148556450155798567),(1461,468430988847120392),(1462,1819515279198765102),(1463,56631627472937),(1464,1139536614571647133),(1466,139654888955999),(1467,1008926177124515936),(1468,1153060606586691772),(1469,995412079304810661),(1470,46732801286149),(1471,125357748715625),(1472,77078245480477032680317118),(1476,7822068058931142991945),(1477,9261364504478491115668),(1478,8523265057948307865736),(1479,70126220933327874010955926),(1480,56629211340841),(1481,1148557006153883817),(1482,468430989316923428),(1483,66498484090639526938181777),(1484,1153061709319676109),(1486,9335079424828760301736),(1487,2251609936497483573855380341899308),(1489,12027664488512367419431),(1490,574473697957081921931403395206),(1491,56629211316271),(1492,56628204453895),(1494,9408902454111483855017),(1495,5922750837791199965689772211765252),(1496,53332488675360),(1497,436900846606229533),(1498,1144032512986611838),(1499,7674638256168252801039),(1500,626465669077027716290032435348),(1502,1153060609606852828),(1503,9408979015856448610466),(1504,3837377677628094857224),(1505,9445777926760882086064),(1506,8744279165676485886020),(1507,8744279165676620128324),(1509,9408979023553499766974),(1510,1004356048922083357),(1512,6510272597),(1513,495453140528414767),(1514,572010484694515741),(1515,9445872507302469804233),(1516,77078355922229801415622816),(1518,9334921799940239065116),(1519,7859159753297432559764),(1520,9003056068993060610221),(1522,2150158270771006118239079124811820),(1523,1148557007496159389),(1524,4021795574921199894565),(1525,10810269458237556883522),(1526,35062686146509021792247844),(1528,9445872506202488479932),(1529,454914145604149268),(1531,69218825511269061470003365),(1532,51682885287958),(1534,1153061707239112879),(1536,1148544913941979311),(1538,121510061416542),(1539,981901280825409620),(1540,12684107808),(1542,9335065933273747423377),(1544,6789108966739917545608),(1545,9408884439714182586569),(1546,125907840344228),(1547,1031427680908943508),(1548,1153061709118496990),(1553,2550317075),(1555,1153061709118496863),(1556,8265145769249046364316),(1557,292768063391268881),(1558,53330676531248),(1559,6510092336),(1560,1139538264443338916),(1561,4949482416688578056024804088381572),(1563,1918587496001439842308),(1565,9445804952206936891567),(1567,69823350931504),(1568,9408852908469007302810),(1571,8781695141207319584934),(1572,69823350874134),(1574,495453140527923222),(1575,5192923329947888899567644306800796),(1576,5354813651073422274213364413546500),(1577,436884902144081949),(1578,9445881511201579065520),(1581,3837251556495415623687),(1582,53330676531260),(1583,1148545463832068262),(1584,3136216737647807332357),(1585,887308094182588581),(1586,1112516666678870180),(1587,1139540462862344349),(1588,31435871780652443064893447),(1590,126455716831366),(1591,53332622778385),(1592,554661822953447983370938253457),(1594,77378373727307819205804189),(1596,9335183032362221281449),(1597,55617081739906142700634246),(1598,69825498603582),(1600,53332622876701),(1601,69825498677277),(1602,69825498619933),(1603,1013406682913554568),(1604,262470492148165807733977137168),(1605,1148544913942175945),(1607,9445881522748867059900),(1609,121502545199169),(1611,10773132750418941878293),(1613,631423777755100336306609701014),(1614,9445746381771073061040),(1616,9076798001593970114583),(1617,1031430430090764457),(1618,8560329705974398263431),(1619,1918587497101152796676),(1620,8117288054694178029629),(1621,9261364524271848161428),(1622,9371648620261259255829),(1623,3837377684775725506565),(1624,9445602264933595480221),(1628,797194311400980488),(1629,1112492474403037348),(1630,56629010014249),(1633,9076870068535266394151),(1634,9408979014204631015586),(1635,12818505781),(1636,9445881522749001294014),(1640,436895898468089885),(1641,1139540463197888669),(1642,4280113054993776877613),(1643,851279296895164548),(1644,572013783833624617),(1645,4161232934),(1646,427877702889340951),(1647,9445881521099197178046),(1648,463926290513526825),(1649,8523538497),(1653,468430992672546863),(1654,15089914069593136472110),(1659,6308945990),(1661,6308945958),(1662,572024229798355023),(1665,4279937393165282484265),(1666,122407539720160235898421252),(1667,2150098845719447346883892655210500),(1671,287233524912201913119432843296),(1672,69826370871355),(1679,436895898468458528),(1680,1153051262549622895),(1683,262474118076930293647676858374),(1685,14905541226988472623148),(1686,1026943871617933408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc22984e707d5 0x5544b344378036 0x1e5c3ce833706be 0x7c00d80150412) (w 0x5ac403881e8b33 0x1cf43f181e50f02 0x1fbc19c8987197a 0x2e9c17b82fd0b4e)) (q (w 0x110440984e51002 0x16644068287018e 0x7c3cb82090f3a 0x796085801b002a) (w 0x2b220f5c0c503d5 0x10dc40b81e50c3e 0x169c19b88ff01da 0x31c08584e51002))) (q (q (w 0x1e5c104879d09f2 0x79600d8015003e 0x2aa42bb84810e79 0x1c4c3f78a8702aa) (w 0x116c273878f101a 0x13944008ba703ca 0xa1c2cc82f705fa 0x8243ce84410216)) (q (w 0x5400f8797018e 0xf3c2db40c78036 0x128425c410b836e 0x127c675873c83cb) (w 0x110640687ef0cca 0x12e4543874f0609 0xb7410f8441139a 0x20343f789db0546)))) (q (q (q (w 0x100a220c699050e 0x1ccc0b544f98b9e 0x5d4518416b8b4e 0x174449f459982f6) (w 0x31c00185c70b9e 0xf2c27587f48dcf 0xb3419784251432 0x48c07b89010f36)) (q (w 0x1e540b582870ffa 0x5ae00d801f002a 0x10960bb81750c35 0x13944008c6f0141) (w 0x5aa050c0c705ae 0x7c00a879509c2 0x1c04063416b8036 0x1c2c400461b82d6))) (q (q (w 0x32f43f180a10a96 0x285c30d88170696 0x1e6a050c16b018e 0x2843fe81230e02) (w 0x7c00a80c702d6 0x5142bb40a18036 0x139c3ce41458ade 0x5405086e702d7)) (q (w 0x136a30dc01b003e 0x1bcc340862d07d6 0x204a1f5c6a90de2 0x110406587c10012) (w 0x156c4c088010872 0x169c1aa80ed07d6 0x1c04197878f0b9e 0x6c00f834b0f36))))) (q (q (q (q (w 0x32c01143eb802a 0xe1417a816113b6 0x1f8c16b827d12b6 0x1c041f582cd0362) (w 0x31c197834b0f36 0x284373879d050e 0x6c00f80150c36 0x1c343c3860687d7)) (q (w 0x101421f8189031a 0x15fc1d0862917da 0x17a40f7878100d6 0x3cc16b89e904fa) (w 0x32f416587e301de 0x1fbc0bb817507d6 0x173c0508287018e 0x54349861b0f1e))) (q (q (w 0x51a050c01b003e 0x51e3f383190d3e 0x1f9c16983eb9026 0x5aa050c0c70142) (w 0x1fd4409816b8bfa 0x10fe00a801b003e 0x59438082810709 0x1c465e87a3065e)) (q (w 0x13e403584250efe 0x11fc00d8015003e 0x31c050843f078e 0x110637387fc884b) (w 0xfae063842507d5 0x173c2d8865f19f9 0x205c30f843f078e 0x2ca21f5c0a107d6)))) (q (q (q (w 0x6c41bd85b308c6 0x8244cf44258c3e 0x5400f83eb1002 0x109405042098036) (w 0x82416b877f0ba2 0x6c00f8015018e 0x10dc22087f887d7 0x3b44028c150b32)) (q (w 0x169c0ba82cd16de 0x1dfc0d880a108b6 0xb4c3f8828705ae 0xfac3cd80c70412) (w 0x1fd400a801b003e 0x12443058650884b 0x1e743d184370502 0x100c266870100e2))) (q (q (w 0x187423084670cca 0x16dc2da80ed100a 0x10941e382cd16de 0x174414383eb0f36) (w 0xb4c3bf87f10362 0x28422d820905ae 0x6c00a801f0b4e 0x8263cf80a1818e)) (q (w 0xfae2d98ba30b61 0x51e3f382d3028d 0x6c00f80150411 0x5e416987c88413) (w 0x26142c6417982ea 0x1312212c6650a0e 0x19fc35f86c10456 0x1bfc60c86270bc6)))))) (q (q (q (q (q (w 0xa8406681908457 0xa2617b8289053e 0x10de06a80e10f39 0x227a21fc0e317bd) (w 0x159427489250742 0x1f403b879c8883 0x1e403f879c88c7 0x131613286ac88cf)) (q (w 0x1a7c34186c70579 0x1a5415784b6899b 0x13e61f08518855f 0x22b228cc4470ca1) (w 0xcbc47f459989c2 0x49628181248b6b 0x22b230dc80f1175 0xf4471468189d2))) (q (q (w 0x1ab645685991176 0x1a6c3f28bf7022d 0x12e41cd89c08d8f 0x7c2373c6990976) (w 0x30aa385c2d104fa 0x1bfc58b473382a2 0x182c2f486548e93 0x3f407d87f08eff)) (q (w 0x1f2612c82148f83 0x243a3f7c3090f7d 0x8cc3e448058786 0x1f2617486550ca6) (w 0x20363d38071168d 0x29240bcbc50c99 0x2b4058862d00aa 0xd3c11982310ca2)))) (q (q (q (w 0x5941c383850be2 0xa342a040558502 0x8c60b0831a815b 0x212a119c6031a41) (w 0x1394420431b801a 0xc6c273883e903f 0xa044068844927f 0x20363f3825f10da)) (q (w 0x1e9c52e83a1105d 0x20be2ec84490922 0xb8c27e80b301c9 0x1c5c39d8501150e) (w 0x1cac398823f0432 0xfd435b8b4703b2 0x176442388370746 0xb8e1e381b10d22))) (q (q (w 0x1dac46a80b30cb5 0xb241718aaf0976 0x199c32f8665078e 0x16cc62685b70216) (w 0x187431388450362 0x20dc421860b0ca2 0x10e434885d9108e 0x195431385ee8217)) (q (w 0x44405884590ca2 0x29743d3816500aa 0x20bc08585870742 0x20fc0e387e7103e) (w 0x20ec2ec880d0636 0x18a202ac84d127e 0x21142f787e10466 0x42e2c3883b038e))))) (q (q (q (q (w 0x42c31389ab1095 0x42e41d85d90d22 0x8ce31385db0c99 0x1afc3c68ca1059d) (w 0x1bb447b8651065e 0x114a171c6a90de6 0x16dc56980ed0786 0xb8c30e862d189a)) (q (w 0x183411988450362 0x8ce4eb883b0bb2 0x1fec119810b1085 0x20ec406805513ae) (w 0x213435487e7127e 0x2f0a02ac31b107e 0x1cbc51b410b891a 0x1aac27c423384de))) (q (q (w 0xc6e305811685c7 0x13a441f80031079 0x1b1c40c43f589ca 0xf5c54785d90c12) (w 0x24b41f444599076 0x150416644f994ca 0x306227ec6690942 0x1544aa46b78e02)) (q (w 0x152c42687010462 0x2b4c3f38521107a 0xa041aa84490916 0x1b1e0aa88348a43) (w 0x15dc2b780bd0a42 0x1e9a290c50708fa 0x11f42bb852102a6 0x15e442045218a0e)))) (q (q (q (w 0xce437045218a42 0x203627385f68f1b 0x1b4a40fcb051751 0xda231dc6d70c76) (w 0x1c1c11943698a96 0x1b4e64087c48467 0x2f629880bd0ae5 0x8a23adc6a90eb5)) (q (w 0x148c49c86d50626 0x1f9c193897315a6 0x20be18484ba8453 0x143c49cc8070819) (w 0x18b42b0875a927f 0xe8c01684ba92cf 0x2cb445b41938326 0x26061ce89fa916f))) (q (q (w 0x1c4a171c5db05c5 0x319c3598835067a 0x11943e286e50dbe 0x15bc1fd85070a22) (w 0x181c2a3847f0f12 0x20ec423883715de 0x88449f8603101a 0x174c5578bed0b1a)) (q (w 0x1b8a19ec80d1076 0xfec2b3836786ce 0x1e2c067800707b2 0x1dac39f87250ec2) (w 0x11941fd40078e76 0x151c23f86df0e27 0x9c1ec8400927f 0x1dac00387610002))))))) (q (q (q (q (q (q (w 0x27843df8511127e 0x197c332857f1302 0x20dc4f38aaf067a 0x174c2fb84c9108e) (w 0x203441d8a8d1086 0x4270883c8003 0xfd442040078bee 0x203441d85d3000e)) (q (w 0x268441a40079086 0x183c36a82f50066 0x11fc577871c867b 0x20d40ad85770902) (w 0x85c30886d50066 0x13c44c582f3042a 0x20ec35485d3106e 0x2bec48b8673101a))) (q (q (w 0x17dc3ad862f0fce 0xbce28886f90d72 0x1c741b08aaf15e1 0x20d40ad857708fe) (w 0x183c36a82f50066 0x1f1428882f315a6 0x2bec317832f0452 0x174c3f388370eb6)) (q (w 0x20ec37c85f70d52 0xcf44eb42f3901a 0x138441e89e705e6 0x17dc3548a8d0fce) (w 0x21341fa88410df2 0x203441d85d3000e 0x2f44eb42f39086 0x141c42685f70a72)))) (q (q (q (w 0x40608084da817b 0x2d5c1398673100a 0xcc3fd881912aa 0x174c3f3883500aa) (w 0x1874406883b0d52 0x306442285f70eb6 0x9ce42686f90d72 0x1c741578aaf17d1)) (q (w 0x15cc2bb845f0902 0x1f14139815b067b 0x2f43ad862f0452 0x141c1dc883d13ce) (w 0x1be41fa884105e6 0x174c41b8007109a 0x17dc421880d1076 0x1341ec4007951a))) (q (q (w 0x15ba05ec3fb080a 0x31d2114c54708fe 0x9ce16b87e704fa 0x1384179c5f71095) (w 0xee6406884a86c3 0x212a1fac7071095 0xb5c1398269132e 0x3aa134c7c507ea)) (q (w 0x6407e811309c2 0x1e416b82f30022 0xbca075c269024e 0x14444f642738992) (w 0x1384273883d1076 0x5943d38273107e 0x9a4075814b12ee 0x1aa43fd40eb86aa))))) (q (q (q (q (w 0xfd629f873c84d3 0x117e0b282810161 0x1652278c9ed0f4d 0x2ba41b14805843e) (w 0x86c1b149779a56 0x26663808b34930b 0x26aa4cfc6f91731 0x1ae4378891704b2)) (q (w 0x2706177822e922f 0xb162c185df0589 0x194c37686c1062d 0xba4113822e862f) (w 0x19c43368b5e844f 0xfa42378b80845f 0x12b625686c287d3 0x1b0640981750fc9))) (q (q (w 0x2722361c6a317c1 0x3441249c98952 0x21e443149d79046 0x1eca43cc693053e) (w 0xed42cd49e782a2 0xe8438e43b58d42 0x27b609188ac8d43 0x182408b8b7b0fc9)) (q (w 0x7ec366873c93f7 0x285e331899a83f7 0xcb42de81bd061d 0x674597838b182e) (w 0x178c16a85830d46 0x1e8c1408ae6861f 0xfec035807108fa 0x1f8c05283a11782)))) (q (q (q (w 0x178c1e183e10fea 0x189c20a8b390b8e 0x2844048a6b04a2 0x6c00a801f0db6) (w 0x13ea052c34f02f6 0x25240bc87e71202 0x5400f832f0db6 0x8220bcc5f10036)) (q (w 0x1ff400185c704a2 0x17c436d8179014a 0x18242f3820e814b 0x29aa0bcc17b02ea) (w 0x1fc20bdc5d30b9e 0x14941fb420f8956 0xcb629287568503 0x27d21fbc6a512bd))) (q (q (w 0x19c4207441582be 0xc5618a839e881f 0x42a05ac1750169 0x1394220410b8bce) (w 0x110637e876e873f 0x25a2255c70712c5 0x1c1c3db45258d36 0x5de0bb88a88d4b)) (q (w 0x18a23abc5d31781 0x19dc49b46298d2a 0x1dbe11387c88cef 0x11d23d1c5e713b9) (w 0x1c1c18644758e0a 0x1ede2e8837a861b 0xaba10ec5cd0439 0x17344a242af8742)))))) (q (q (q (q (q (w 0x10ae066842a8b9b 0x13f2144c6990511 0x173c46b438f871e 0x124c3a444fd9136) (w 0x328c4f5870a8f93 0x1c2e2c186c3033a 0x299218dc3af0635 0x8400e8017072a)) (q (w 0x93417347f195a2 0x15c2327c64f0b7a 0xd8a2b8c6ff0d7e 0x20c2404c32f02a2) (w 0x1d22454c8cf0baa 0x9342de493790da 0x936353867f13be 0x25943f885d31689))) (q (q (w 0x15c44ec8489091e 0x1bfc36d85c70c4e 0xdc5d24205840a 0x195424783bb0022) (w 0x9d430684190332 0x80c10281e903da 0x1fd2102c6ff0b8e 0x30044ef417b82f6)) (q (w 0x8ac60c86f316fe 0x1bfc36d817b0c4e 0x1066244847a8457 0x194c30581df1865) (w 0x15e462041df8c96 0x10640ef848f003a 0xbbc376866d0cf2 0x277c008806700be)))) (q (q (q (w 0x12c412981c5042a 0x77e37f86f311ee 0xa1c006851d10f1 0x2fc0b1813e8833) (w 0xbbc1958121125e 0x6741eb84191882 0x1afc3768c6502fa 0x125c00e83bb011e)) (q (w 0x171c0068489091e 0x23dc11581ed03d2 0x12bc37f86f3014a 0x12c400184ed040a) (w 0x3102090c0110032 0x58c09c432b8832 0x12c429b892f017e 0x15ec0b188788a6f))) (q (q (w 0xf5c143832b0a6e 0x23c2d0817d033a 0x270433686790776 0xc5c3b7860b04fe) (w 0x44090864b0ca6 0x7b40f485c7001a 0x1bcc05288f70456 0x1b6c0bd84af0dfe)) (q (w 0x12c400184ed040a 0x29bc2e78964811f 0x95c13f809e8243 0x27e244847b0ca6) (w 0x58e143800d10f1 0x10cc0b184190239 0x5f40ce819f07ae 0x13b409081ed03d2))))) (q (q (q (q (w 0x2694620411d8006 0xe6c1dd89151382 0x19b433c811d0b42 0x27c09086bf0dda) (w 0x77c04783ed137e 0x132437988f7014a 0x5ec2e3849d0d22 0x7b40f486ff0db6)) (q (w 0x12c410284af0456 0x1f5a047c00309da 0x218a04fc7cd0b9e 0x310208ec00d10d2) (w 0x2fc597868515aa 0x4741eb86a30582 0x7b42e3849d0d22 0x12bc115862d0242))) (q (q (w 0xbb417482ef014a 0x814047862f042a 0x13b436d817b0962 0x4741eb41638006) (w 0x2940b1819d03bf 0x12bc11581ed03d2 0xc27684b1040a 0x15ec0b4811c82c7)) (q (w 0x32c04f411d8a06 0x474620851d125e 0xf5c1dd859b0c7a 0x171c0be819d033e) (w 0x18b409081ed03d2 0x19e4336822b011e 0x8140b18a730cf6 0x1b6c0bd84af0962)))) (q (q (q (w 0x47637f800309da 0xdc31f80111749 0x474632859d0776 0x58c539866d0cf2) (w 0x1bfc36d817b0b8e 0x12bc11581ed03d2 0x13b400184b1040a 0x77a047c08f0c5e)) (q (w 0x5ec2bd81070d92 0x123c3bf827d0db6 0x7a404781ed0dfe 0x12c410284af0456) (w 0x24ba08ec4ed0006 0x5f40ce83d70196 0x14a4227809f0b3e 0x7b4047860b023a))) (q (q (w 0x814257822b03d2 0x13b400185c70962 0x23843bc866a811f 0x17ac0ce8a38823b) (w 0x20c2090c5830d46 0x7e20b1c89b0bb2 0xc3c2ce80370c7e 0x1a8c2f5819d0242)) (q (w 0xde16a870b0b06 0x340478a9511c5 0x48600688a2811f 0x120468f417b9162) (w 0x21540478856833f 0x81658181d683bf 0x8ae2ee83b30b41 0xb7e16f82dd0595)))))))) (q (q (q (q (q (q (q (w 0x1c1c3048a75148d 0x1c145f842ed8d36 0x674203864e85df 0x160c35585bb0346) (w 0x1a8c2ed8117121a 0x55e0ab8c2a861f 0xc5e006803d1149 0xeee272832b9166)) (q (w 0xf5e418803d1045 0x22e21f6c5071951 0x101e27288ab011e 0x1bd4202441989d2) (w 0x11ee34989b2889f 0x238a048c3e90121 0x3543cc43e98246 0x203c431449d81c2))) (q (q (w 0x23c5e888c4895f 0x2fc06e870e8a07 0x22ac27581028a3b 0x106446285450a06) (w 0x204c40a83e88207 0x1d4c49741038206 0x1e621f4c6931366 0x2c5a294c07d00ee)) (q (w 0x13ac45545378e02 0x28722bcc1630a06 0x2ce447185a188da 0x22e427188c50b06) (w 0x174446b88a90af2 0x1e620b1c1631062 0x231207dc0fd01f6 0x2c942bb457989d2)))) (q (q (q (w 0x15e416984ae8bbb 0x22e2257c4e11172 0x15e62bc84e1101e 0x12bc27081031171) (w 0x1362081c57910c6 0x8b425b88d70cd2 0x14e42a484850876 0x55455485770ae6)) (q (w 0x140c45c888511b6 0x1a4441882b31136 0x1216273889a845b 0x40c45585031172) (w 0x2a4401b84fc895f 0xde08188130b8e 0x5f4079897f0371 0xae40fe82df1626))) (q (q (w 0x1cdc3a780dd060e 0x2d042888a870fba 0x236c46786f51542 0x22ac3488297110a) (w 0xfbc01b81c70206 0x152436841b985ea 0x14445d98047097e 0x14743ee87990942)) (q (w 0x305c05f80dd01c2 0x86c17a81b90b86 0xcdc554836306be 0x22ac34888db02aa) (w 0x2d0459141b98206 0x233c37a82af0b2a 0x7f61f78691110a 0x1e640d8892d11ad))))) (q (q (q (q (w 0xaf414282930592 0x5f40fe86a30346 0x26841b182f50572 0x20c40aa83371552) (w 0x22ac25781b902c6 0x1da20fec8630206 0x1d345d986cd0a92 0x14743ee849f02aa)) (q (w 0x6e441881fd01ba 0x1a4444288db095e 0x7f643181031156 0x26845968bb30e85) (w 0x25d4418826304c2 0x22ac14b88db0372 0x152c43181550206 0x4ea0dcc1fd11c6))) (q (q (w 0x141c59280dd02be 0x2ecc2b985750fba 0x1d0a09dc1031156 0xd7c16f83078436) (w 0xcdc0aa83631602 0x13665ba8bb2895f 0x22ac28184e71171 0xb540dc45798206)) (q (w 0x2e2a2f5c5791136 0xd54598463d8cde 0x1bdc2ad88c50bd6 0x22e435486db0dde) (w 0x18fe08188ab0a06 0x193e5ba89fd1621 0x7f41aa8b311091 0x19ae16a881311c6)))) (q (q (q (w 0x27dc59285c3089d 0x226c01b806b0106 0xde08188ab0af2 0x2dd42f58c811621) (w 0x40c455866b0db6 0x40c32788aa889f 0x33443ee464f8296 0x3a431f466b964a)) (q (w 0x2d241b583770c9e 0xae4227863d0bd6 0x2314227810d05aa 0x140c45c82b909ca) (w 0x3a608188ab05aa 0x52c0b281610cd5 0x15e444d82d50372 0x44a0dcc1031156))) (q (q (w 0x3ec16a81b9006e 0x40c45585031172 0x231201bc0e90336 0x22e401b80e989ca) (w 0xde08188ab0a06 0x20540fe41b9820e 0x139446281fd9026 0x140c45c82d50372)) (q (w 0x1b420dcc1031156 0x8a41b5c49f0942 0x6e4471851d097e 0x139446285110d22) (w 0x3543ee8799008e 0xdc05f80dd01c2 0x22e446d85791136 0xde08188ab0a06)))))) (q (q (q (q (q (w 0x6e625f836b0971 0x14a45928b750add 0x8a40dc80bf0226 0x64471869111b6) (w 0x140c45c80fd008e 0x3a408188ab1136 0x40c45585031172 0x1f7428888c486d7)) (q (w 0x22e408980dd09ca 0xdde08188ab0a06 0x113e1e38a5b11ad 0x1cc43b0860107b1) (w 0xe8c2278a870ed6 0x297420186f50742 0x236c284850f164a 0x226c28188b9110a))) (q (q (w 0x16c02c80e90f76 0xdac1bb806b0a52 0x58c418829709ce 0x3f40238019006e) (w 0x40c45585031172 0x140c27288b88033 0xdae081840680b7 0xfec1f28a5b0de9)) (q (w 0x6ac0d8846511ae 0x151c23f89f90dca 0x140c45c836b118a 0xdc0b183391062) (w 0xdde08188ab1136 0x260439e82631351 0x2cb44fc88ef035a 0x261c348888511b6)))) (q (q (q (w 0x226c462854b0672 0x40c45580371062 0x64169886306ee 0x140c45c84e511c6) (w 0x22e427381031156 0x6608188ab0a06 0x1ac3ab85db119d 0x16f42c188ce86ef)) (q (w 0x1aac30e83770eae 0xdde03585031172 0x151c1d68ac303f5 0x26a20fdcbb302b6) (w 0x6b4183c9a1060e 0x7ec5ba8b2d13f2 0x236c27288c5130e 0x140c45c8297110a))) (q (q (w 0x40c45580371062 0x238c2bc889b0672 0x22e45ba80e88807 0x101e08188ab0a06) (w 0x2d72227c0ed11f5 0x260446b837708ca 0x23bc0d581b1035e 0xd2c564898713f2)) (q (w 0x1a44281888511b6 0x44c46284e71136 0xb4c203844f0832 0x140c45c840310c6) (w 0x127447181031156 0x6601b88310032 0x15040ec41fd83fa 0x64c06180c907f2))))) (q (q (q (q (w 0x1cb424f80e5155e 0x220c38c87690d42 0x1d3417c847f04c2 0x15dc0cf83631586) (w 0x2ecc288815b18a6 0x396348888511b6 0xb7c589804f194d 0x98413183a30e86)) (q (w 0xd7c1b184b70972 0x64e348856b0ace 0x1b4432d806f0809 0x152407780f30ed6) (w 0x236c0c984af0a7e 0xb4c43180e5110a 0x260414b883103fa 0x22ac348803702c6))) (q (q (w 0x2edc0a441938206 0x15d412f811508fa 0x55417a83630276 0x20c415987bb1342) (w 0x16a426d4115806e 0x16e424d86d100de 0x3cc29c81930a92 0x2aa408a819f01de)) (q (w 0x1aa446d8155095e 0x3941f785031172 0x640fe82d310c6 0x22ac01b883102c6) (w 0x7f408882970206 0x64e16988148277 0x1f408a81fd90c6 0xfbc4098c6f0f76)))) (q (q (q (w 0x4ec28188b901f6 0x1f608188ab0032 0x1f429f85490ed5 0x19a4147865b1302) (w 0xb3c1658025035e 0x236c09d80ed01f6 0x20c428188b9110a 0x40c4558691006e)) (q (w 0x204c19b81fc804b 0x121446280250032 0x40c45585031172 0xcdc399401986d6) (w 0x231426c87dc804b 0x9943dd816702be 0x1f60a588e312ea 0x1f7428880e50459))) (q (q (w 0xcdc15987bb02be 0x64418829700fa 0x218c0b181031156 0x16c4624037806e) (w 0xde08188ab006e 0x140c45c84e70bb9 0x1f7428881650296 0x231408188ab02c2)) (q (w 0x6600c803702d2 0xde34785c91631 0x16e202dc14b0551 0xe8425f87bf088a) (w 0x39650282ca80fb 0x1cf2081c27b02e1 0x11fc2ba41158a92 0x58e688873c8277))))))) (q (q (q (q (q (q (w 0x5c60fd815b1561 0x2d0410b891902c5 0xff43f2839b18c6 0x211c1d6819f1566) (w 0x20f40e385a7106e 0x58e2c3880d1076 0x15636d870100a9 0x26a44f8821b116d)) (q (w 0x1ddc00341fb867e 0x7ec42681fd92ce 0x212c0cf8aa9106e 0x7ee0aa85730a0e) (w 0x120c425880d1075 0x1b5a116c15d0aea 0x152c66c427b8cea 0x197429288450696))) (q (q (w 0x20f402a884d0002 0x1942154c7071032 0x1484304823308da 0x1f9c38382a90002) (w 0x206441e8055109a 0x140a02ac8411096 0xaa641e883f0bee 0x28ba159c3350e2d)) (q (w 0x187442286ab0bb6 0x266c3c681ab0362 0x266a16fc6690cc2 0xff406781b1051e) (w 0x1cec1cd83a30e4a 0xb7c4c084b9096e 0x20f40b880010b0e 0xce44c38847106e)))) (q (q (q (w 0x2374406883b0452 0x1d0c0d88b12819f 0xd7c0b18263108a 0x5c419c83ad06c6) (w 0x212c406883b0bb2 0x58e4238837107a 0x1abc42285250dad 0x58c2b4893b19b2)) (q (w 0x33c34d86090a0e 0xaa441e83390002 0x1a067c8191096 0x1be44d082f5148e) (w 0x33c42686b912ce 0x15441a82a91096 0x212a02ac3611082 0x31f442040cf8002))) (q (q (w 0x1cec3c1860482c7 0x33c2c381631302 0x8a441e8837108e 0x23744c383b91076) (w 0x1b42067c84109c2 0x1b420b1c0b3160a 0xb3c16581b7051e 0x166c2e7857d02c6)) (q (w 0xe6c2f4869b07fa 0x12e425b88431216 0x20f402a884713c2 0x16e20b1c84b11ba) (w 0xfec2008481004e 0x16bc52d884482e3 0x2462154c1ab0786 0x211c22c85cf0872))))) (q (q (q (q (w 0x210a16fc83b106e 0xb7c35081710552 0x91402786d10372 0x128416482cb0dc2) (w 0x211c0b186690cc2 0xee441d8229107a 0x210427088dd130e 0x33e1a580cf1096)) (q (w 0x211c2a58345060d 0x1f146338835046e 0x20f4420884b0a22 0x58e067850709c2) (w 0xc9c4d88c790dad 0x1543f3869b02c6 0x14443e2884b0a0e 0x2104270883d019e))) (q (q (w 0x210441e884b0002 0x182400040cf89c2 0x17a400041639096 0x20f44258163019e) (w 0xbcc270884100aa 0x33e38088cc8003 0x212c0fe85210139 0x210411687a704fe)) (q (w 0x44268273107e 0x1b4a04ec0550bc6 0x1f9c04e8835019e 0x20f4000884d00aa) (w 0x9cc41f84e11082 0x20f40fd8840813b 0x20ec139883f09c2 0x27604e88450772)))) (q (q (q (w 0x58e0a780cf0f89 0x1e9c0b284f71095 0x213402a87e718de 0x21041dc883b0002) (w 0x1a04ec09d106a 0x213402a8967025e 0x2104139883f0002 0x1543f380ce800f)) (q (w 0x136a067c001109a 0x1aa42398099041e 0x27429c8001109a 0x4be139883f0f82) (w 0x20d4003c0071095 0x33e3e280cf02e3 0x114a0fdc23514a9 0x213456984e700c2))) (q (q (w 0x186139883f0002 0x18422b81fd1095 0x213409781fb175a 0x20fc06781270002) (w 0x9fc0588a0b04e6 0x2552030c0550106 0x4be02a81c7000e 0x2c403080390225)) (q (w 0x15413f8083025e 0xe40b281708073 0x20f4067851109e2 0x2104139883f09c2) (w 0x14444f183b91076 0x20fc270883d019e 0x31ea01cc84104e6 0xe43e0807f032e)))))) (q (q (q (q (q (w 0x3ac13e82690406 0x1f9c0978007106a 0x20fc000884d00aa 0x1e04e853904e6) (w 0x15442087e702c5 0x1b1c0038001109a 0x20fa000c841000e 0xd8441e808f09ca)) (q (w 0x1640e240018002 0x664003c1f103f2 0x255a01cc2750bd2 0x23bc36f830308c2) (w 0x198424f843b13b6 0x15bc06589cd097e 0x32043e840558a22 0x11340494061915e))) (q (q (w 0x80c1368a99015e 0x8cc10882788127 0xc6443f8553013b 0x33e0b482d30d3e) (w 0x9f418c869f0139 0x22bc02d8386813b 0x2741bf8839019e 0x1ff416987070632)) (q (w 0x3ae32e881080b7 0x1c1c075850700b5 0x227a02dc2d30632 0x1b1402d804513fa) (w 0xe1c3e888390296 0x274457899706fe 0x1ff418c8707019e 0x262202dc01905a6)))) (q (q (q (w 0x86c5cf412f8e0a 0x261c1a2842f0aea 0xd8c51d836915d2 0x8120b1c33f02aa) (w 0x8cc3dc4171835a 0x1bcc1138650832f 0x2d942ae862d0912 0x1824523851b0a4e)) (q (w 0x71635c87fd1286 0x42a0fec1930001 0xb9a102cc1515c6 0x1a9c31385830bb6) (w 0x8465118000841f 0x32c116c4e9113d 0xc7c4ed82358fa2 0x32f4459423785ea))) (q (q (w 0xbbc1c189fb065e 0x182411981970b26 0x65e11b87fd0d36 0x9b634e8cab06a1) (w 0x9b444f83a1124d 0x334c30187e90736 0x135405f82350a56 0x20940cb88b10c62)) (q (w 0xb5c1c34197850e 0x65e0cb823704fa 0x264a11ac3571165 0x21b435b86cb08d6) (w 0x8de35c84410c4e 0x9b624985e1126d 0x2d92139cca30001 0x302154c51b0a4e))))) (q (q (q (q (w 0xc6400040c18ab2 0x6c450b86e085bf 0x176c36142e78672 0x6c462642ef8b06) (w 0xc0e28888aa85e7 0x2b2090c03d0241 0x140c45540ad851e 0x2741c343079172)) (q (w 0x8fc12543518632 0xd241218621036a 0xb341208a28847f 0x22b2120c28711fe) (w 0x1fb2121c8bb011e 0x23c3e7424b8736 0x23c60343618fa2 0x23c452436996ca))) (q (q (w 0x182c2f7436b9166 0x22721bbc6530ca2 0x1eb400043ad97aa 0xfe64db88ae8773) (w 0x22c20ffc1ff0ca1 0x27ec5de41218242 0x82162c2c50cee 0x14ac36a43fd895a)) (q (w 0x1f3c00687d08807 0x4960928138880f 0x4e62918531180d 0x3e607c83cd09a5) (w 0xa7c15180f3058d 0x1a64143800b1892 0x3b40d58b8e858f 0xb3a1e6cc49138e)))) (q (q (q (w 0x2b600582cb015a 0xffa20cc0ef0a81 0x2a8400043ff8786 0x10ee11c835c885f) (w 0x113e41083a11045 0x215a22bc52f0fa1 0x2a7a22cc855001a 0x6fc65281f50afa)) (q (w 0x18cc2b089aa88cb 0x2b4333877288d7 0x8e4693446d8596 0x121617b8d2688e7) (w 0xaca14ac29507f9 0x157c26842b38662 0x14445ee86d487fb 0x14e4640449d8a0e))) (q (q (w 0x20944eb8502895b 0x2fcc41444af8962 0x441880cb02e6 0x120c3d281650326) (w 0x9a428887e30aee 0x12b425787e3029e 0x5cc273882082e7 0xf5c4124173895e)) (q (w 0x5cc41184e102e6 0x259c26841739066 0x275c0c9c5310a46 0xff43fd44ad97ce) (w 0x1b544b386110c1e 0xc7c37e87e3095a 0x20c45f389d70d52 0x50c47f43fd8f86))))))))) (q (q (q (q (q (q (q (q (w 0xff20a2c577028a 0x246c0b9c83302e6 0x139441243fd8962 0xff4256c823011e) (w 0x32220b9c173104e 0x15cc2b784b702a6 0x180c0c5882887fb 0x13ac411418b8c8e)) (q (w 0x16ac623882a89b3 0x13c60d5861d0b8e 0x129a28dc5e1188d 0x2a1c24e8bbd0316) (w 0x187c1fe85070a1e 0x3bc278851b1056 0x197c47c81ab009e 0x23bc4fc861d0d5e))) (q (q (w 0xd2c56486e3130e 0xd1425788310382 0x20742a584d90d22 0x209c1f78355105a) (w 0xe020c5c17309da 0x2dfa1fec3851296 0xc320f4c1e905c6 0x1e2c1b3430d93f6)) (q (w 0x129e23f85670e7e 0xf5a0b1c54b02c5 0x17843e444d98006 0x18bc61d86ee89e3) (w 0x37606e80008a3b 0xa82149c2930001 0xd9411d847117ca 0xf4453452186be)))) (q (q (q (w 0xa04614452591b6 0x33244b886150272 0x247c37e8aeb0d4e 0xc6409188ad198a) (w 0x1fe434688dd14f2 0x11b209cc003007a 0x331410b88a301ee 0xd5c3fc832f0be2)) (q (w 0x4e4001803d0a4a 0x4e6001803d13da 0xfe409189351159 0xc6601e87f90992) (w 0x5943d7854518dd 0xc6401e87f909ee 0x27b4001813909b2 0x105a09cc003007a))) (q (q (w 0x53c3e743198e0e 0x4e4276888c882f 0x132427683f888db 0xb4e169800089b3) (w 0x7da293c5df1675 0x20f9c1f30562 0x65400042b18642 0xaee15d8000832b)) (q (w 0x215fc2bf0001 0x38c00042bd857a 0xb06160800081c7 0x215cc2b90001) (w 0x38400040d581aa 0xc8634f800081c3 0x2294c6a30001 0xb4400042b7856e))))) (q (q (q (q (w 0xb5616a800085a3 0x20cdc19b0001 0xa4400042ab8556 0xc4618880008523) (w 0x20cec19d0001 0x68c00041a18342 0xb6614b82d88347 0x6a20d2c2970349)) (q (w 0xab400041a9852e 0xc961928000855b 0x2191c3230001 0x28ac000452f92de) (w 0x154e3aa80008a8f 0x22acca4f0001 0xb0c000455d94a2 0x15ae5ad80008587))) (q (q (w 0x22bcc8610001 0x205400045a99016 0x177641c80008b57 0x206bc0d70001) (w 0x91c00045eb982e 0xe461c88000848f 0x22f7c75d0001 0x125400045c38b86)) (q (w 0x1160228000892b 0x209ec13d0001 0x17fc00045f19976 0x17fe3b380008bef) (w 0x2300ca110001 0x2ee4000460591e2 0x4ae09580008c23 0x22c5c58b0001)))) (q (q (q (w 0x2a8c00046159726 0xe2e1c580008c67 0x231fc9530001 0x39c00044118822) (w 0x4e009800081cf 0x2327c95d0001 0xa5c299466b973a 0x19d63d180008a67)) (q (w 0x2194c2970651 0xc5400041e383c6 0x19de14b8758862b 0x201ac2970069) (w 0x26e400040b5816a 0x19ee44c80008cf3 0x335a21fc43f0001 0x13340004297852e))) (q (q (w 0xfde1fb8000899b 0x2342c70b0001 0x64000430f861e 0x18f631e80008033) (w 0x21a8c3510001 0x10dc00040cf819e 0x16e02d8000886f 0x204ec09d0001)) (q (w 0x3ac000468d9636 0xbbe177800081d7 0x2293c5270001 0x263456d400183e6) (w 0xa1c50641f38752 0x1a7e10788b28753 0x2fc06582d30585 0xb0c02384368d47)))))) (q (q (q (q (q (w 0x1a8c49282d30372 0x8aa351c7fd116a 0x1594351422b8b06 0x141c44f86910e12) (w 0xaa422d852b06c2 0xe8417688b088b7 0x249c25f839b02fa 0x32c4f283a905ea)) (q (w 0x141c295836108b6 0x65a1b0c89f0d22 0xb4c20541978e12 0x65c384832105be) (w 0xc1c0b487fd06c2 0xe144848112832f 0xd041a3871086c3 0x318414e43a98e1a))) (q (q (w 0xd0c2d2429d819a 0x1954223859e8817 0x316c38644478c16 0x1144269445b8a82) (w 0x199c562445197f2 0x174444683cb0592 0xd2c45644d38362 0x1362351c32f06ae)) (q (w 0xb1441144d98aca 0x223454585d90d36 0x1c2445287f909b2 0xb16452889f08da) (w 0x22b44a486fd06fd 0x227c30a89ec88db 0x152c0d589f88d87 0xcbc1aa8979129a)))) (q (q (q (w 0x18540f18247115a 0x15ca0f1c70705be 0x52c2bc8507167e 0xd442d480eb1142) (w 0x12ac0f182d3019e 0x33e16f87f90e0e 0x104c11d82db1105 0x228c6708215197a)) (q (w 0x291c452862f0d1a 0xd5c0198a010c1e 0x1c043fc88ab0d72 0x157c2b08c070872) (w 0x1aa43fc82691292 0x157c37641e3915a 0x140a11dc6a90d7e 0x19f415f4247801a))) (q (q (w 0x207c1d442db8cda 0x104e33484a10592 0x2bfc197899106f5 0x16a62eb82ae8a07) (w 0xb3229dc6990a75 0x166a336c1af01e6 0xebe1d7860b0bce 0x22e21fec70707f9)) (q (w 0x271a22bc2ff08ae 0x13a4457468d8362 0x1b2602d88568d8f 0x15cc240853f0ed1) (w 0x120c3d846cb8aee 0x1b460a581650aee 0xbfc3e884031171 0xacc2a6440385ea))))) (q (q (q (q (w 0xace0668c5d1366 0x19322a6c17d0985 0x2d62113ca01044e 0xafa369c825050a) (w 0x37415e46ed82fa 0x9e41c346f7864a 0xd343fe88b90dfa 0x1ff45ec88b8869b)) (q (w 0x174434f86308dfb 0x1cbc45c4631904a 0xd363fe834f069a 0x92612282491379) (w 0xd8234fc6fd1175 0x6c405f8a0301da 0xbd431888b313b6 0xe141c0826f10da))) (q (q (w 0x20941a687fd0e02 0x1ff42d5869f1176 0x3174457426f9176 0xbd4364833709d2) (w 0x58c4dd88ba869b 0xd3445c84e9115e 0xd3643788b50d92 0x1dc089816709dd)) (q (w 0x9416587b101da 0xa14149879d066e 0xae415e88250346 0xd341f785290bd6) (w 0x321c04c82a886c3 0x1ec412f87050cba 0x26619b802506c6 0xcdc1648aad06c5)))) (q (q (q (w 0x67403c82bb050a 0x1f440a684370a52 0x1821c2c36101ba 0x2644dd88af0d8a) (w 0x53401287b100ee 0x22e41c288250fa2 0x227c1b080dd086e 0x22ba012c2f5069a)) (q (w 0x19d43dc88bb02c6 0x22e443787fd116a 0x94447834d04be 0x26614982bc80ef) (w 0x9456081551249 0x3743e8402580ee 0x23940a5814d0226 0x1de2e18467004a))) (q (q (w 0x3fc03184a503dd 0x6742e1846700ee 0x321c4574077804a 0xd7c3d8825f02aa) (w 0x15c19b84c506ba 0xc8c45c405780ba 0xcbc19c88bb0122 0x1b4c45982910ffa)) (q (w 0xb2c14282cd0356 0x1e7436988b30456 0xb6c31e82b901da 0x10dc15f82850aba) (w 0x9403b882500ae 0x10dc15f82930a52 0x2094012852900ae 0xc9445c405d80ee))))))) (q (q (q (q (q (q (w 0xa4c15e88e70fa2 0x14a402e81a30f3a 0x20940128057086e 0xa4c376405780ee) (w 0x44c035846303b2 0x9601288e480bb 0x1a5c45c89fb1285 0xd642ed828b1176)) (q (w 0x6ac0d881dd1166 0x176415f805d02fa 0x214231888f0526 0x14a40898c7100d6) (w 0x15c0a58077104a 0x5343e84057869a 0x9402b80dd00bb 0x1de0a887b080af))) (q (q (w 0x96364802500ae 0x15e17a89bb1171 0xa7c46a817f0751 0x15c143869313b6) (w 0x19b455580ef1162 0x6c42e88cbd1406 0x216143886f116a 0x22cc048c3571171)) (q (w 0x223a042c825010a 0x178423e85c507fe 0x164432686510afa 0x9c572802f0c06) (w 0xc640cb823681ff 0x1ff406888b90962 0x1a9c07f40d18e02 0x298c26a83e901a2)))) (q (q (q (w 0x6b4313820f1162 0xb2445980ef0356 0x18c465e866d0596 0xcbc052836d069e) (w 0xa1c16b8825010a 0x22d40fe826f0d26 0x1c0436d886f0ffa 0x6b453183e8810b)) (q (w 0xcbc1a782c9041e 0xa1c412886f116a 0x2094143866d0122 0x2140b087d100b6) (w 0x60c1d4409190ae 0xd1c07783e902fe 0xa1c65e8a030cda 0x24445981b100b6))) (q (q (w 0x5843e8886f116a 0x2464128857010a 0x1ff42f18bbf1171 0x280c07783a881a3) (w 0x163c0d58189137a 0x1a4c3268603006a 0xc6405286f2806b 0x15d445c85070a72)) (q (w 0x17b444784830da2 0x15fc498881f006a 0x21bc45a88b10b92 0xb5c0b287b10e02) (w 0x22cc02d828704fa 0x25ec0b087d101a2 0x22e201ac8570296 0xd42f4864d0c12))))) (q (q (q (q (w 0xd642b827d0e02 0x2940be83d112b5 0x1c042f48039000e 0x16c349827d05ae) (w 0x240c44f403981a2 0x22e428385110c72 0x223c0be86d1000e 0x6ac0da894d07d2)) (q (w 0x17242bf83c1103e 0x187431780391162 0xa1c06888b3006a 0x24416b805b04fa) (w 0x2144bd81610fa2 0x215c380886f116a 0xd62858750800f 0x258201cc14b1761))) (q (q (w 0x58a042c701014a 0x91c1eb4091916a 0x3fe37f813481a3 0xb0209ac04d0c8d) (w 0x1384412420f8342 0x20b40b1423781a2 0x209a16dc833103a 0x320c3e1432389ca)) (q (w 0x704633849d069b 0x208c40d88310c12 0x1ddc4184359846e 0x1c142bd43619066) (w 0xe1611b84ac86db 0xe14413816306b1 0xd661b0881d105a 0xb221b0c2191365)))) (q (q (q (w 0x1d7c05e43d78696 0xe7424083fa87ff 0x118e4c2835e886f 0x1b9a233c0cb0a75) (w 0x8f6065823d0cd2 0x12762a785570845 0x2fc06b80470371 0x35e11b8823105a)) (q (w 0x64424f839d17d5 0x13c47f439d8062 0x17bc418404f937a 0x182428e8552894b) (w 0x15dc23e86f9148e 0x1f8c25287c302b6 0xe1441383590a0e 0x209435488310d72))) (q (q (w 0x206c11b8823048e 0x14ea252c6db02e6 0x8dc41180cb05fe 0xbfe36d81731036) (w 0x129417f81930f85 0x209441883590a0e 0x64e11b8823048e 0xbfe34c81eb0371)) (q (w 0x209c206c5070819 0xd640c98833070a 0x7041198650894b 0x129423e81631036) (w 0x20743f1882d0c3a 0xe1441388310c12 0x16c2252c1931066 0x1b7c32f86611466)))))) (q (q (q (q (q (w 0x8dc41186990a96 0x141c0f484a5081a 0x20ac4108385104e 0x148c29884d105c6) (w 0x91c412883106b2 0x64c41982371046 0x12fc114839c83d3 0x279429d821f139a)) (q (w 0x20b40f487c30196 0xd642838587103a 0x208c4108385104e 0x7a60c98833046e) (w 0x209c1ac85070699 0xd360c98833070a 0x25540b081c10585 0x35c3f182db1036))) (q (q (w 0x209c348822903d2 0x20cc11b8823070a 0xd3428388210326 0x275a06bc83106b2) (w 0x20c406b823709ce 0x64e31283ea81af 0x7ca0e0c73f07fd 0x148c26841e9819a)) (q (w 0x206c4d1891d12e6 0x259c37c86db02e6 0x5cc4d1881a83e7 0x47c54142db8db6) (w 0x1344291855f1316 0x7cc33982db12e6 0x5cc35486f912ce 0x140208fc8310db6)))) (q (q (q (w 0x10dc3958405009a 0x2bbc0c7804d900e 0x2784111802d0942 0x2abc38e8229055e) (w 0x325c2ca418f8d2a 0x1a545438aef0e62 0x2f1436b41f38a1e 0x201216dc6af0cbe)) (q (w 0x1e0c41742238446 0xb6c49f873b03e6 0xbd455785070a1e 0x7ce19086950446) (w 0x63e0f9818f097d 0x24fa0f9c9c5055d 0x16542c88aef0cbe 0x24fc577858c869b))) (q (q (w 0xa6c25d86610cca 0x63c0f9850f069a 0x63e34a8aaf0446 0x1d7c32f84a70179) (w 0x2bbc39f86290b1a 0x1e1205ec50f0d2a 0xf241a6c60703d6 0x11fc32f83fb0b1a)) (q (w 0x143c34a80bd127e 0x8a449c8aee86b3 0x21c40c483590e3a 0x132440e882d0ffe) (w 0x35c4148695155e 0x2eba1acc2371046 0x2bbc01684a1009a 0x8a425f89e10b12))))) (q (q (q (q (w 0x13634a8aaf0e3a 0x141c05e82db127d 0xc8434a8aaf009a 0x24fc25381c0817b) (w 0x1a8432f850f0383 0x1a5455786290b1a 0x2f611080bc873b 0xabc58e865f0381)) (q (w 0xe7405e859112fe 0x2abc0c78359064a 0x1a5440e882d16fe 0x35c414844f0992) (w 0x20c411b88231042 0xc8c273811f1066 0x47e06b8b7e817b 0x63e202845d0ead))) (q (q (w 0x8dc41180bd095d 0x113c08f833c817b 0x20a434a881d1042 0x8dc411851101ae) (w 0x70605e87c302b6 0x70406884e71049 0x1320e0c385104e 0xabc5f982210196)) (q (w 0x2084227811f073a 0x70440d818b02e6 0x20b41c288270a22 0x20a411b8823103a) (w 0x34405e87c301ae 0x12c40068196809b 0x22ec0068680817b 0x136444f40d189ca)))) (q (q (q (w 0x35e27280bd09d2 0x13208fc47706fd 0x48c121417385ae 0x2f43fc8197126a) (w 0x1b74474418b89ca 0x2b1428186650486 0x62c02684d30f6e 0xb141e585cf083a)) (q (w 0x139405e8197111a 0x2f627480d70e12 0x35e44b84cf1195 0x62e168819b0571) (w 0x1c420e0c17d05d9 0xd4a11bc00b08b6 0x66c2fe42c584b2 0xe4415e82b90526))) (q (q (w 0xb4600682d50642 0x2c0418082f91a4d 0x239c0a6891313fe 0xb46168804701ee) (w 0xe8421784250a8d 0xcf667188ac8647 0xc8c44f88a705a1 0x174c16a812b080e)) (q (w 0x71c22c817b0d1e 0x4ae38284e9017a 0xf42a888e7080d 0x3419282f5017a) (w 0x239c3e842d18256 0xbd405e82d110ae 0x8b2095c12b064a 0x314203ec8b500fa)))))))) (q (q (q (q (q (q (w 0xd7c1ae8151162a 0x1c6429a83310e42 0x25640f580c50f12 0x1f414d84e9113e) (w 0xdc4bf843d031a 0x15fc5d3881f073e 0x1a4c05581c70016 0x174c4d7812b050e)) (q (w 0x1f645a8121017a 0x12e02580530ead 0x12c39a83350875 0x1cc3ab40538016) (w 0xa9c1b183d902a2 0x1dec19a82390e42 0x1cd429a81f30eca 0x283c025805312b2))) (q (q (w 0x2c20d81e9018a 0x26bc349839f0aca 0x71c11680bd0ba6 0x180c38284028097) (w 0x227c3df86650b1a 0xe7c02582a109d2 0x26bc09582870d26 0x1f409080bd0ba6)) (q (w 0x4842e989af12d6 0x12e05e812b050e 0x3414089110679 0x4e06e801280a7) (w 0x59c606853901b1 0x4c20381570f5e 0x1a8c05e89af00a6 0x176409084090656)))) (q (q (q (w 0x21a4006804b009a 0x1342ec80bd135e 0x220c11b40538096 0x5c406282f7163a) (w 0x21440f981e90fd2 0xa1c53189d10156 0x1ce1d088b5009a 0x74c1c780510ead)) (q (w 0xabc4f0845b0e1a 0x4b417c81330e9a 0x30c2ec800b0602 0x48445a88e70192) (w 0x12c02685d9135e 0xcc411b407d817a 0x63a061c3e7066a 0x6040618b2303a6))) (q (q (w 0x127c65784c30b1a 0x1efc25f86650942 0x1cc00987d100fa 0x14c45a889f0742) (w 0x26bc090868f0016 0x2f4025804d0bb2 0x244c195401389d2 0x244414089328097)) (q (w 0xcf434d86b90182 0x2f40068551007a 0x342a880130096 0x2402025c705017a) (w 0x41426d40538682 0x1f656f86ca80e7 0x4d2060c5cb0c51 0x9e20283fb004e))))) (q (q (q (q (w 0x1f72061c2d712f9 0x3445d40d98606 0x17540bd4105915a 0x2ef4357893a8257) (w 0x215c38281c51176 0x14ac02e412d817a 0x2f442b812d00bb 0x97c4ba412d8a72)) (q (w 0x2f451d8856826b 0xbd438281c51176 0x123c096836c82af 0x40c03b412d82ae) (w 0x1af40968b6508ea 0x1c143fe8bbd0d76 0x55c30480bd10ae 0x2f442b815700ba))) (q (q (w 0x1740a5815680bb 0xcfc09a8aec80bb 0x1abc3e88489029a 0x164c523852b0552) (w 0x71430488bb00ba 0x17605e88570e0a 0x13b402e8013111d 0x40e00388ba80ef)) (q (w 0x132096c4e100b5 0x25442ca413583f2 0x22f469683a1085e 0x62c341817d0346) (w 0xc8416f82bd0cf6 0x6434880e105a6 0x139409688a1124a 0x1a143c0415780b6)))) (q (q (q (w 0x17642e9879f009a 0xb0a0b3c5c70b9e 0xb7c15e41818e0e 0xa4c00c818b8642) (w 0x139416987cb01aa 0x2bfa0abc05b02ae 0x1c45b5418d8b9e 0x1c40ec41c5809a)) (q (w 0x74e0d581bf009a 0x22fc02685271179 0x7e62e785d90ba6 0x5f42e7869116c1) (w 0x712116c2d30572 0x5f411688bd033a 0x7162e782d30572 0x714116c2df0031))) (q (q (w 0x7160b287b3117e 0x8de33886870579 0xf8c2e2825b0145 0x5f411b81d300d2) (w 0x1ecc169822d0572 0x1db410840a382ca 0x28c2ec81f9009a 0x4340e286ab07ca)) (q (w 0xb4c2738925020e 0x4b445080fd0036 0x32e2051c05b02ae 0x8b415c837d02fa) (w 0x1ac03c804d0bb2 0x71644882d30226 0xf9435586490b81 0xc8400c41d38ab2)))))) (q (q (q (q (w 0x76c13b88ea8423 0x74c15d81ab0522 0x13412f88910036 0x75c0d58a5a83a7) (w 0x1340e9817d157e 0x74e12f83e50022 0xe8415d81e708c9 0x149c4a088bd0522)) (q (w 0xdf4084821103a6 0x1a4400d81f90702 0xb4c27381c51122 0x71611680fd1142) (w 0x9dc14882110575 0x75c038817d0f66 0x97c16981b1168e 0x9f402641d38b9e))) (q (q (w 0x8b41be81d303b7 0x224400d81c5117e 0x24120e2c2d309ce 0xa4445e82bb0742) (w 0x1ba423b41d384e6 0x19e4344806709b6 0x8540ca83150be2 0x9f41c3821103a6)) (q (w 0x1a4407e801b00f2 0x19e16984e71122 0x12ec0ec85150055 0x2fc0be81b90f7e) (w 0x230410882bd0576 0x153445e402b8d22 0xac3e986050c66 0x2e414286670cd2)))) (q (q (q (w 0x6341e382cf0592 0x6c033804d0362 0xb4c2738891008e 0x190463a402b865e) (w 0x292c0ee85c504be 0x8dc0be806b00b2 0xb4c06e86330226 0xf9435580fd0036)) (q (w 0x97c320838680cf 0x16452581dd0b8a 0xb4c089823700d6 0x2e61f286ab01fa) (w 0x97c1c387070031 0x74e169817d03ba 0x165c1b98a6d0b81 0x6436b80b503f6))) (q (w 0x1ecc24d84b90a0e 0x74c17880710d16 0x22f42c181a1042a 0x2fc15b82ab143e) (w 0x4400d817d0172 0x19c1f286ab0d22 0x8c4e71122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70124191552762044386181172),(1,6980034645),(2,2150150837085292667578302660231172),(3,140202094542912),(4,139101979811997),(5,67),(6,16979255381),(7,32040076413534073967386652),(8,1416193516100944045269630480833924606569179605539070836777),(9,1139536065151549513),(11,119860593524869),(12,2064436),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,1031441974760751156),(19,1012666387158558897180176982034),(21,20463420515471209291727018390132273258743443660852),(25,9408979023550479835298),(26,2150175606465101724096830399414301),(27,59380540940356),(28,88517196349527),(29,125355601207437),(30,16980287575),(33,51130847731741),(34,1008923427472744500),(36,42540427829788425608248226529974296712),(37,1139534415144869961),(38,1376296),(39,4161183751),(41,5838954549),(42,314468810091798112895806906397),(43,1148543813422858301),(45,117660696887348),(46,1139536614907363414),(48,8265105201110352314453),(50,85771571437601),(51,314456633952304431407962940366202098581545),(57,9076798001593970114745),(58,2656412220204165152772),(59,139103322161238),(62,122407650382624576653246496),(66,9408708775686396281001),(70,7563957791726800871560),(71,15100207189),(72,7895778474032449994817),(73,3914977999496187675971710406951044),(75,11073396756),(76,9002857885865209913396),(78,9334921797192064974900),(79,1035937875927834652),(80,1335399),(81,8265010628267090821172),(82,140200686117036),(83,8194355953691415560143200380420102),(84,633902378470212595669413666848),(85,454899300049502253),(86,3910988990995329368068),(93,9335047910077265846336),(94,16980385985),(96,486445391383535689),(97,1044941227764777096),(99,1573027),(103,9335007374931906953268),(104,139654957113470),(106,10000425012),(107,1026930673384751189),(108,1135023664799686749),(110,10537312308),(111,81919253839900),(112,10000310324),(113,14295408692),(114,47833453936662),(115,1139527816062410804),(116,16913195104),(117,77380587498732848678240308),(122,418870503634346005),(124,51682885574663),(125,138552894742660),(127,140202833731774),(128,9076798001593970114721),(129,117656200593472),(130,1144053407936053374),(133,1153047412447191216),(135,1139514613868953628),(138,2150175607070007400802309141545004),(139,1099008066954502340),(140,4501284810151336230941),(142,20273079947803985136043448682431397938),(143,77380624270623806158405805),(144,139103523487844),(145,1040471),(146,547226323740569426758552666252),(148,8486403073003550941265),(149,9335079439674045702185),(150,117110941073460),(151,9335124485567065891024),(152,9261373541367915528358),(154,8560118009300698333224),(156,9335092938920807817289),(157,436900846203641888),(158,1153060607123234868),(160,468425493705203782),(162,436901396831928373),(163,139101174259764),(171,869268401804722228),(172,864776896872185889),(177,572015433302425665),(179,58336057849230305750753332),(181,1139521216442318980),(182,1153061709118496958),(183,224307217989731),(184,468401852191678500),(185,12953526312),(187,77380587377133459179102368),(188,139103590490275),(189,1139536064413335652),(192,76471679362589149803741236),(197,9334921797192131969076),(198,463910898491703337),(199,31435797935132651807080456),(200,10773348923201055662084),(201,60818793184683017401603868676751687726),(202,95119098552372),(203,1013427578131193942),(205,92919806599220),(206,125905424130100),(207,436895898267099168),(208,125905692565556),(209,125905155432500),(210,774711505958502453),(211,1026915284316102788),(212,1026915284114505781),(220,287234129043011769866463117318),(224,9335083933376794034213),(225,95668787273862),(226,4543792129515056627042088248934452),(231,995348848862035985),(237,12953460776),(239,1013427578131185728),(241,64987585093062865529241641),(242,522468140014272531),(244,522473087816867845),(245,14647097636781151133702),(246,126459139653737),(249,257522056942888122233301475381),(252,4543784698248043446879112888131636),(254,1148524018724503604),(255,77380034168461628520775712),(256,32038895677780574146494492),(258,77379701987470457665036326),(259,12886466733),(260,1884323),(261,9445881522747726225598),(262,1026930679089012800),(263,73752924452052736723288116),(264,2007092),(265,110621361574201334557949990),(266,102266259734690),(270,4280108551390592573478),(273,4280113054991763611693),(275,5192928284428498133166724539195554),(276,572010485164662857),(277,9003051565391755378821),(278,12953559092),(279,1148552610657673382),(280,77380661164109754017267869),(281,1139536612759576738),(282,9408979005958091751510),(283,1022420481855356980),(285,1153061708313092311),(286,77380587539208612488847389),(287,572014334193319983),(288,2150190453584585937943940529537028),(289,1144038014773264510),(291,712789),(292,7449518127),(293,1062977070776754213),(294,631425288912419899384035377314),(296,127558852305022),(298,77078356151939224357576866),(302,3099179117818564100100),(308,9408839394919600980130),(310,9408879932814342496418),(311,7896075759441578803286),(316,106115355779234),(317,9335178530961013309619),(321,4280086028997496553522),(324,722987209224391705216009207848),(325,140203236565158),(328,12550823988),(329,12013690932),(330,74357940935334443680751763),(331,851272699623800885),(332,262472305979671133941301526556),(334,46733271146501),(338,900801844728102964),(339,1567305453124837404),(342,103916265316404),(343,3837377681477190885412),(344,103915459944500),(345,157908632550740743607182213245514581082133),(346,262471399174598936929398964252),(348,846777896022474804),(349,9002857885867223318580),(350,9002857885867223187508),(351,9002839868169239298100),(352,9002857882567748780084),(354,139654017310906),(355,314468809648945633144055562258),(361,12953526324),(362,12416524340),(364,105565532782645),(365,5132053810960900491415657569361988),(367,139101174472756),(368,9408979015304679571509),(369,127008962699471),(370,973055933638228861789749477414),(371,572017632728326185),(374,9335083933376794034340),(375,127008962355252),(377,495453140527947798),(383,8052379083746471807875246555832326),(387,16913187028),(388,13429698115552707969092),(389,869298643609600157),(390,5132053814589264847684227617530024),(391,71939794170730649237487668),(392,139100906020916),(393,9039904516195933970589),(395,139103656788055),(396,139102986444973),(397,1099005318041018569),(400,16980549684),(402,139100905775156),(403,1139514621251829917),(404,7084410015748688412725),(405,139103657705574),(406,1139532216055480416),(409,17046528094),(418,8523595835),(422,269896621042082076717240983558),(424,77380587377133458239520820),(427,140204712976574),(432,522450545680982061),(435,13503588686185123004494),(436,8302016735550037934284),(437,1035951623716372582),(439,31435797989182994966487072),(440,69823350833181),(442,609138438975003871660595593416),(443,633897239686820906526498488488),(444,436895897461628957),(445,495453140528185385),(452,80273342496835),(453,611612505554079163135789662260),(454,1026906483994468380),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(466,127007083225174),(468,32038969473756369778688004),(469,1182081066944954317904660119170084953718407174),(470,76774168680054334345707549),(471,1099004218328064201),(472,1035937878343753792),(474,71335183677961896652873934),(475,9408852905719624155286),(476,77380587633839737316589620),(477,139103657795686),(478,4058770141607484596265),(479,1026937276696404100),(480,60480052568102),(482,1144040762612105321),(486,574474001885821943895133003829),(488,103911633887268),(489,105015239254048),(490,772460822341068900767429617575910729557109185769000714244),(491,8523235366),(500,32038969428721474224758790),(502,5903665250101810143293),(505,4362469405),(506,2150175607069564678944540112306220),(507,959370087072161844),(508,139103255052384),(510,9334921800491069620384),(515,1139528367697264668),(517,2576128482901691196567571035996166),(519,9445872501254350430382),(520,139103590228020),(521,17614380569794185001388756693380546564),(522,990895282651799685),(523,954848889419759649),(524,262463237744544753136515080196),(525,46733606690845),(527,9076843046387410395302),(528,1139538264443338948),(529,15053020595190753755202),(531,923326993851793540),(532,454907547729051716),(533,4280027476153818587141),(534,932334193106534532),(535,465521069196382937781298036788),(536,138553096519884),(537,986377388634980484),(538,14905446626656480772125),(539,3837359663229853835334),(542,3837386691974577856580),(543,959370087072415796),(544,9408979022453518377122),(545,1144000075715584033),(547,9445777926760680521892),(549,1153052362061488304),(552,8560329651540451844118),(553,1148538315932745878),(555,66801047699485813583093813),(556,1139528367697559616),(559,936854835097075848),(561,35738289020960),(563,414377898989232157),(565,77380661434359820211380431),(566,5131974574638137219431884278186068),(568,292763115857379348),(569,262474118076943804446558969862),(572,47832111587335),(573,4026966052),(578,17614339910880350967769306588158156806),(579,9335151509363181977757),(586,1139536614906896436),(588,436900845800923153),(590,15053115179580162408514),(593,6308945939),(597,9335083936125573103778),(607,50583239688212),(608,157908300264026684373581145366796356141092),(611,58830784634918),(613,4685941425714160476201),(614,9482766002593492795444),(632,1148544913673625776),(635,9408978994411810865312),(636,9408879935014238273736),(637,959346993972412502),(638,138553901777001),(641,77380661294670157846200361),(642,8560329651540653170750),(651,9371648620262064889941),(652,9445804952206735614128),(653,1071983719337238694),(654,77380661420849021664755887),(656,157908632347869603129126486432674708979732),(658,7181361236),(660,16443547700),(662,58830784897094),(663,9445872513898733871156),(665,7379400237759766896661),(667,9408884439712974512304),(669,414377898989232148),(670,122408425186410819356295234),(672,262463237744544753136515039236),(680,1139528366354497600),(681,1139514621251829812),(684,1022420481855488052),(686,1022418281489924148),(693,1148557007965880372),(696,140203236532443),(700,77078356160925530475216948),(704,1153060608197230779),(706,15436906723),(709,77380587498735597457145908),(716,139652406165588),(719,1062977070777794724),(720,8523427204579470598241),(722,2576128482901506729126833940480006),(724,3726656680789190975524),(726,6789194548878142374023),(730,12818227222),(732,32039670540121858879045636),(735,1071984270166769830),(742,4280122063292744507433),(750,9408978994413287260212),(759,1148557008569606196),(763,77077322904563872234111028),(765,1148556458812842023),(766,1139490979067232343),(767,8412706195643724701748),(768,77380661434346623454306356),(771,200118431744044),(776,626465669077027705844537655348),(778,1148557006153785396),(781,1144031961552789569),(785,16980295843),(786,1648386740299874350),(795,1144045712428351662),(797,9335178535360335151292),(799,1139511871801630772),(801,9408947491206262562978),(803,1842008532686258180),(807,1139511871331786804),(812,54429382639636),(813,1787965337157812228),(814,1153060608197492924),(821,9335079424828760195124),(822,3355779079),(826,77078356084374783311233076),(827,1144053400016183349),(829,869298093182582836),(838,572013781887393833),(848,3984965149814021595209),(850,9335151500565344010402),(854,17046683732),(858,139644487000149),(859,1148555359436914881),(864,15504023715),(865,76472454251958078204969012),(866,139652338819167),(867,117662039146582),(868,117653516058676),(870,436891499951816733),(872,64684652517727985229021257),(874,1153060608667254972),(876,9335034403677772824780),(889,1153061708313116862),(890,1135032463845400645),(891,9335151480773127938100),(893,1148557009711014095),(902,1823994134176776196),(904,1819512527466643500),(905,4095645602710534299716),(906,9445602263833815408807),(907,1751958533056086060),(908,1783483730447679532),(909,1769972931565568044),(911,292763115253374996),(913,35737282355232),(915,56631627399206),(916,3350811),(918,3252517),(919,1139516821281816738),(920,3350821),(921,35738288988177),(922,252559716987521837668862312452),(924,21103644601263457654040081686669410348),(926,262470492037476332793191841836),(928,14905446628855839596585),(929,32038784983802034472189980),(930,1176501089039917271056484411686916),(932,9408884439714115485872),(933,69822545518633),(934,14905446628854698606621),(935,3350845),(937,262463237855265752723526688774),(941,1148557009174118615),(945,3318087),(948,14942340130748496445506),(949,14610298737421724516418),(952,436899746289295377),(954,9408947493955041632418),(955,140204712960220),(958,80273342496875),(960,1026900988382969956),(966,69827176546369),(967,900800198816596040),(970,954843394345042004),(971,864771401797632064),(972,138548264091780),(973,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(981,56630687735849),(991,454910297112125460),(997,1008886589873487968),(1005,70126220825214540153864254),(1008,60480052568105),(1010,139103724937380),(1012,3984965149812410720297),(1015,901251784397691971129102073876),(1017,9408974512256620175567),(1019,8523259942),(1025,9408879921819226218658),(1027,468429892288651341),(1028,105007722922001),(1031,6510272577),(1035,5192886188117718783578524365897796),(1039,468430992672440327),(1064,55529364168745),(1076,5839003701),(1078,1148544911525945506),(1082,3837377668281373466665),(1083,69823350874141),(1085,125357748199465),(1086,851235858467405865),(1088,19275956037725488262696618093675855876),(1089,490934144717955118),(1091,69825901010985),(1093,5838979122),(1121,46733271146525),(1126,9445881489758484709533),(1130,468396903785209861),(1139,4362567709),(1142,7379526384728821727260),(1143,69825297276990),(1145,468430990793293846),(1146,463922444504735766),(1147,1153061708313116883),(1149,8523595798),(1150,51682885394454),(1151,4161183766),(1152,5838979125),(1155,9408884439714182652111),(1158,1099008066954502308),(1159,495453140528439366),(1161,56630687899713),(1163,633902378470275654318923940002),(1164,274854729019115366590001463342),(1166,1148557009576755388),(1168,6443139144),(1169,15100182600),(1170,6443155528),(1172,522446697188958253),(1173,9335151505515361149124),(1174,140203236565127),(1175,3557064724),(1181,69827176415297),(1182,56628405936150),(1187,833251697265803292),(1191,9335178535359059820653),(1194,101709120962600),(1195,314468809833471633322033012780),(1196,15089819494550180372486),(1202,981897982156275784),(1203,140204712845519),(1205,5839003698),(1206,32038895677780574146437148),(1208,9445881522749001416894),(1209,1153060606586618013),(1211,1000293939048493144323469443104),(1212,954851638131720256),(1215,4280113056093489889316),(1217,4362485798),(1219,69825498669118),(1223,2150098845719558045365482201071620),(1226,7416460413525734768776),(1227,9445872482560236716189),(1228,1148544913472233662),(1229,69823350849574),(1230,7121289990348647751840),(1231,140204712829133),(1232,6510092348),(1235,4685936918815998222377),(1237,9445881522749001547998),(1238,963875880353570880),(1240,626471413061253001856599474333),(1241,63775701377060),(1242,572010483352510493),(1245,140204712960188),(1246,4161183782),(1247,9445804950009323200717),(1249,3837377660034230853670),(1251,69823350874150),(1252,76473634987712128990503090),(1253,9445872513899338244253),(1254,436895898602479645),(1255,8523825246),(1256,3726625148993387438100),(1257,8412616123095850721344),(1258,9445602264932790042685),(1260,1153052362061512877),(1261,4026966036),(1264,454914145604223049),(1266,414377898519330836),(1267,1008885487811174433),(1268,1044941228771451043),(1271,495453140528119846),(1273,8523538485),(1276,69825297104934),(1277,76473561142190688398115016),(1278,436900846605959197),(1279,5839003686),(1283,968354193227153492),(1284,5192923327529889717900547305373858),(1287,4362510374),(1289,53332622934045),(1290,9076870068535266394247),(1293,126459138875433),(1295,3837377677628094578708),(1296,139103590449315),(1299,55528894308372),(1309,69823350931488),(1312,633901768398830479986183807017),(1313,126457259827241),(1318,77380661366797577248817318),(1326,3837359656632179826705),(1330,140203236565190),(1331,9335151509363249086587),(1337,77380661402821425928437922),(1339,14905446628856040955950),(1345,77380661434359819607212218),(1346,9371972920119111884869),(1347,123314344747336099095494722),(1348,1144039663100477545),(1349,1026937276695650388),(1352,138553767559273),(1362,224307687555116),(1364,53332421550112),(1367,522470889196527684),(1368,572010485097168925),(1369,572010485097603104),(1370,9445881522747390746814),(1371,954875284611965093),(1374,131398552559657),(1380,8523726945),(1381,981897982156210240),(1382,8523227183),(1388,8523620411),(1389,454892702778163205),(1390,486445941139210276),(1391,53331616145440),(1399,4021795574921199894572),(1401,4021795574921199894577),(1402,106113677393948),(1403,522476387627212836),(1405,1148557008100319422),(1407,468430990793490473),(1411,3837386693622905561120),(1412,140204645933158),(1415,3837386691975785865248),(1417,4094124070),(1420,4280131071041889673284),(1431,604184865318429938479321612437),(1432,17248010304),(1433,141304223498304),(1435,2150158272886700134584118252052486),(1436,1148544913740849353),(1438,572024229395554336),(1439,1144030860094988372),(1440,3837359659931050475552),(1441,1819512527936544812),(1450,1139538264174731440),(1458,981902380337037398),(1459,9335151509363249086651),(1460,1148556450155798567),(1461,468430988847120392),(1462,1819515279198765102),(1463,56631627472937),(1464,1139536614571647133),(1467,1008926177124515936),(1468,1153060606586691772),(1470,46732801286149),(1476,7822068058931142991945),(1478,8523265057948307865736),(1480,56629211340841),(1482,468430989316923428),(1483,66498484090639526938181777),(1491,56629211316271),(1498,1144032512986611838),(1502,1153060609606852828),(1503,9408979015856448610466),(1507,8744279165676620128324),(1509,9408979023553499766974),(1510,1004356048922083357),(1512,6510272597),(1513,495453140528414767),(1514,572010484694515741),(1515,9445872507302469804233),(1524,4021795574921199894565),(1529,454914145604149268),(1534,1153061707239112879),(1538,121510061416542),(1540,12684107808),(1544,6789108966739917545608),(1545,9408884439714182586569),(1548,1153061709118496990),(1553,2550317075),(1555,1153061709118496863),(1558,53330676531248),(1559,6510092336),(1560,1139538264443338916),(1563,1918587496001439842308),(1567,69823350931504),(1572,69823350874134),(1575,5192923329947888899567644306800796),(1577,436884902144081949),(1578,9445881511201579065520),(1582,53330676531260),(1583,1148545463832068262),(1587,1139540462862344349),(1588,31435871780652443064893447),(1590,126455716831366),(1591,53332622778385),(1592,554661822953447983370938253457),(1600,53332622876701),(1601,69825498677277),(1602,69825498619933),(1605,1148544913942175945),(1607,9445881522748867059900),(1609,121502545199169),(1613,631423777755100336306609701014),(1614,9445746381771073061040),(1619,1918587497101152796676),(1622,9371648620261259255829),(1623,3837377684775725506565),(1624,9445602264933595480221),(1630,56629010014249),(1633,9076870068535266394151),(1635,12818505781),(1640,436895898468089885),(1642,4280113054993776877613),(1645,4161232934),(1646,427877702889340951),(1647,9445881521099197178046),(1649,8523538497),(1654,15089914069593136472110),(1659,6308945990),(1661,6308945958),(1665,4279937393165282484265),(1666,122407539720160235898421252),(1667,2150098845719447346883892655210500),(1671,287233524912201913119432843296),(1683,262474118076930293647676858374),(1686,1026943871617933408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156429485db165d 0x16e40e5818e816b 0x19a40c385150592 0xe843df8a1f085e) (w 0x19ec05f80b5117a 0x11c03387d30022 0xac45f832f1182 0xb4c273889103f2)) (q (w 0x2e32008c8a1038a 0x440268079037e 0x7e40e2802b117e 0x228416984e71122) (w 0x1a408482368023 0x3f435583e50b8a 0x1e45b5804c8057 0x674026406780d6))) (q (q (w 0x287c0c688bd016b 0x44c03480bf0786 0xaea033c17d00ce 0x6c410882c9050a) (w 0x22fc03385ad009a 0x96412b824f0056 0xcbc07e8011133a 0x139c44881f9038a)) (q (w 0x55c05188a105a6 0x1394116805b025a 0x5840fe401180b6 0x35414982be8057) (w 0x1a65c4857680cf 0x10bc52e85110f41 0x32143ea40a38742 0xeb43e640b991a2)))) (q (q (q (w 0x19405c80a30213 0x6416f804d05a6 0xec09240a38022 0x584327863f0bfe) (w 0xb4c33580a301ba 0x60201dc01905be 0x51c16980dd02c2 0x112416283768147)) (q (w 0x3ac627837f13f6 0x1c1c04e86090b02 0x1594169803b0146 0x51c16f83210022) (w 0xd4201dc4b10032 0xec0b280a38e0e 0xee00c814705a6 0x5940a580691119))) (q (q (w 0x1c1c05180eb0a0e 0x13840a3801105a6 0x1a602d801905be 0x9640d8851b1149) (w 0x19ac1a989f90e2a 0x1c1c04e84ab06fe 0x134169854b0696 0xb7c27088ad028e)) (q (w 0x64008805b00d2 0x21ec1868a4280d3 0x1a4273803b0b8e 0x642708321009a) (w 0x1aa42bc403b80b6 0xb4c00c81470076 0x185400c403b80b6 0xe343e640698076))))) (q (q (q (q (w 0x120c15787ae813b 0x234205cc5d30aee 0x3ae45187d517aa 0x223444e8bd511d9) (w 0x139c1aa80eb0172 0x1044383827d132e 0x5940a58565008a 0xb4c00c81470146)) (q (w 0x41c2c5404582fa 0xa441dc40b985a6 0x7bc15d82530d06 0xdfc05c8507008a) (w 0xb7c0a387070146 0x16c16980190642 0xec13e80690022 0x640a380a28023))) (q (q (w 0x4600882d3021a 0xee44685110f99 0xaf2022c0d50131 0xaa02dc66f0d06) (w 0x212015c67b02ea 0xe40fe4069832a 0xe606c801102ea 0x228400180691a59)) (q (w 0xac00882d30072 0x10fc33d81750bee 0xb4c15e85290316 0xcbc142888a8057) (w 0xa44380827906fe 0x19ec0ba802b05a6 0x1514450402b8022 0x5d430880188073)))) (q (q (q (w 0x1a60b482d30cf6 0x13bc25881230d59 0xae008802b0992 0x6412384eb019d) (w 0x8b403480110056 0x155447a89208057 0x44047856501ee 0x1a40fe824280d3)) (q (w 0x28401580e30992 0xa034c1690022 0x21602680110ba2 0x21404cc0cf0031) (w 0x284a042c02b01c6 0x2284361803901b2 0x37400884c901be 0x214015806901c6))) (q (q (w 0x13ba042c011048e 0x38c00880690992 0x2322034c02b010a 0x30c000819d037e) (w 0x1e4034802b04fa 0x174c2ec8167009a 0x171c01580d501c2 0x1e612380108003)) (q (w 0xa9400081390031 0x38c03488a50022 0x1e404c80790056 0x22f2000c02b01c6) (w 0x1834328401190a2 0x1a60fa804c8057 0x1e60d589950099 0x13e443684690ca5)))))) (q (q (q (q (q (w 0x176c3808a650c4e 0xc642248650810b 0x259c0528b770c32 0x200443686a91796) (w 0x26631387010476 0x1584483867f0d6d 0x26604c88c48143 0x22bc19789010001)) (q (w 0x6ac67d40a38132 0x14e42378a4d0173 0x1c0431380a31332 0x26642b18099115e) (w 0x1a9c05186ef0d7e 0x28e04c87010c4e 0x2242061c4490c95 0x112a067c8bd0ba6))) (q (q (w 0x21d206cc6ef07a6 0xe844e884b303e6 0x1342ea80df9482 0x13fc22a8b6481d7) (w 0x436016825c820f 0x1eba092c15513cd 0x1f2a096c7b1011e 0x179c097413982aa)) (q (w 0x1cc4144412f8926 0x14242878a870e7a 0x55e2f48420828f 0x59e3be838902c5) (w 0x139c075c0eb0f1d 0x281c3c085fd0f3a 0x24aa0b4c5fd0f3a 0xe9410441758d36)))) (q (q (q (w 0x23c3ca41818726 0x62e272879d09d2 0x1e520c0c181077d 0x27a20c0c181048e) (w 0x82406385e305ae 0x67627d8180831f 0x6740c0803d0f31 0x6760c7804c8303)) (q (w 0x6041c986c10411 0x1fe427086228303 0xe9407541c58f32 0x1e040008209031e) (w 0x91c38381811442 0x31e3cc80c7038a 0x3ae3cc803d09f5 0x1320b5c16b0f31))) (q (q (w 0x5ac4b2418f8bda 0x31c21684270866 0x1340ab8780838b 0x6041cc85d90ba6) (w 0x1a94602802a8397 0x58c2a587970e0e 0x89406383890efa 0x1a6c0c083990b46)) (q (w 0x18dc10187990c12 0x6944dd82030f36 0x18242d18117052e 0x6041cc81570d36) (w 0xae063842d0f32 0x1be43cb81670f35 0xac3cc81690e0e 0x265c642802282af))))) (q (q (q (q (w 0x1e5c38382d704fa 0x1e64075879502ce 0x2f34011416782ae 0x13dc466814b0202) (w 0x1be43ca8397072a 0x10cc07586d90d52 0x31c21684270f32 0xd7c14d84ba8047)) (q (w 0x1e1c5a185950612 0x67c5a0876915de 0x2ac34c83a1155e 0x1e5c09c8101850e) (w 0x55c0b3879b0046 0xe243be802b0f02 0x7140e580eb0f2a 0x1b62011c5650f32))) (q (q (w 0x10b4213843309ca 0x8c3e580eb018e 0x141c2b540238f32 0x1e6c57782f50d42) (w 0x2b7c4d08463033e 0x1df409c8163066e 0x1e0401187990712 0xae3e580eb0f2a)) (q (w 0x31a09cc2470a49 0x5e4255401f803e 0x55e353846a818f 0x19d20b3c3210ded) (w 0x1a6c4fd416989d6 0x7162e986a082f3 0x24a0e9c5f51231 0x1a640f4409384ae)))) (q (q (q (w 0x7a60668ada83cf 0x89a0f9c6990855 0x195c16d41f58df2 0x160c1800483f3) (w 0x1320fdc00b0751 0x65402641fd84ea 0x8262f4804c832b 0x132108c5df0099)) (q (w 0x179402642258bc6 0x8b613f804c844f 0x132127c26b0099 0x20c02641e183c2) (w 0x21e043804c8107 0x13203fc07f0099 0x66c026407b80f6 0x6ee0dd804c8337))) (q (q (w 0x1320dec1bd0099 0x66402641bf837e 0x206040804c8333 0x13212bc2d50099) (w 0x7bc02641f183e2 0x1360fb804c83df 0x69a0e1c1c70385 0x71c0d241a7838e)) (q (w 0x71e0e382d8834b 0x1e5c34a8aaf0055 0x1e541d080230002 0x1e3c0e5878101d6) (w 0x62c5bb879902d6 0x7c213842d0866 0x3ae01180008057 0xb24077828d1a0d))))))) (q (q (q (q (q (q (w 0x1b40b5c337059e 0x6c40eb81d900de 0x5d43c783890efa 0x3ac3cb85a302fa) (w 0x171c08b879f0412 0xe640c086090b36 0xac01187990642 0xae0b982308047)) (q (w 0x70a075c24917a5 0xe542dd411784a6 0x1e6c1cc862704a2 0x6063cd86a7044a) (w 0x62e264804b07f1 0x8920e5c69103c9 0x19fc2dd85c50386 0x8520f2cc190c4e))) (q (q (w 0x21d20fbc1fd049e 0x6141d085a907da 0xf444641fd8bae 0x94e066873484a3) (w 0x16fa12cc4490da9 0x63a0dfc3df037e 0x96e32a8651157a 0x263a092c22d0249)) (q (w 0x66c15c425d81de 0x31b403440e181c2 0x20c0894069826a 0xc4017892e84d7) (w 0xc63d58000805f 0x1324139c3f91189 0x1d045a18cda84eb 0x26445f427784c6)))) (q (q (q (w 0x96204cc8c710b2 0x2ddc307864b03ea 0x200460c86270abe 0x55e0ab86b90d4e) (w 0x2dda0bac58302e9 0x2de40e042598abe 0x228462780cb13ca 0x1974283869b0c12)) (q (w 0x5cc4cb41c18fa6 0x1aa4019427983b6 0x60c46a892e84fb 0x1384450418383f6) (w 0x154c224851c84ff 0x1ae43078c8f0d9e 0x16042c242818642 0x2a0c4e48ab505d2))) (q (q (w 0x2ddc2af8c190c02 0x1ae440083210502 0x23141fc86a912ce 0xcbc65e88be8513) (w 0xfe42af8ab51832 0x8f445e42938d72 0x2284065871f030a 0x259c1498b77133e)) (q (w 0xbd4008429787f2 0xa5c3e989731396 0x2164144829316ee 0x23141fc89670d72) (w 0x55e11281568023 0x148c5418313122d 0x2242144c6a90abe 0x1e1424686070182))))) (q (q (q (q (w 0xc9c4ed851d03d6 0x183c4b988a105ea 0xa245bb8439133e 0x1f4c143881f0156) (w 0x259c35c880110e6 0x22fc2bf88590d52 0x23141fc801102ae 0xfe420d827e82af)) (q (w 0xcb412c891684ff 0x259c400869d133e 0x9fc0ab42598d52 0x55e42c88c5117a) (w 0x7d43e9862f064d 0x18244dd823d0412 0x1aa442c880102ae 0xfe412c88a10022))) (q (q (w 0x26ec2c24157918a 0x2b2c317823a847b 0x259c35482810aa6 0x119c42a425984fa) (w 0xbd4283851f04ff 0x259c3bb80bb0f8e 0xa4e4dd825904fa 0xa4c565899f04fd)) (q (w 0x2ec3e382f50a0e 0x96413e89670eee 0x6c00f42599376 0x7d436a4015802a) (w 0x89411d8acb0c1e 0x6e4b386a90c4e 0x614065851113c9 0x3b42da8ab4803f)))) (q (q (q (w 0x3bc0fd41f589ae 0xbcc0eb805102fe 0x195430e825f06f6 0x14665e81b10c96) (w 0x3044bf843d17d1 0x89406141fb8afe 0x1f1c194801f0daa 0x21f400d40c38c1e)) (q (w 0xa1c061853112e6 0xd5c42d8855040e 0x1aa4140899f0c4e 0x30e65e88c88037) (w 0xbec32d80eb0e31 0x7a40c4853b0396 0x32c2bf8287125e 0x182c28c85a281d7))) (q (q (w 0x63c31381be8313 0x8540ca8134837f 0x33da02cc1bb00b2 0xd320ddc3cb0a8a) (w 0x165443a82230cda 0x233c37a818513a2 0x10e422585d90bb6 0x158459c84311136)) (q (w 0x221466f89990cfe 0x5443682870d22 0x12c418386270476 0x16542228aa483d3) (w 0x3140d785a90c8e 0x6144e889bd019a 0x233c37a8a911136 0x85c0e1828b0a36)))))) (q (q (q (q (q (w 0x7a419780a5069e 0x434888850c4e 0x1eea066c4b1060e 0x5f424881d900e2) (w 0x182c0c4889b0ca2 0x19fc2b084310216 0x8ec37786f30cde 0x42e35480150eea)) (q (w 0x190c32281f300a1 0x81430583831136 0x1f7421881610616 0x19941e189cd08a6) (w 0x18bc31685b30b6e 0x24f4076810b0c3a 0x17344de88cf065e 0x33446b85d10362))) (q (q (w 0x1a4446d80150002 0x14625883070d52 0x47a066c09703dd 0x1fc0d4411f863a) (w 0x26f40d5804d03e2 0x197406381788313 0x70e3048a090353 0xbd4468839b05d9)) (q (w 0x5f429d8bf3097e 0x4d20f9c89d125e 0x7cc0c78087012e 0x76c0008cad0a22) (w 0x166413c87df02e6 0xc7c46187de812f 0x32c4656420585ea 0x141c65e81f3065e)))) (q (q (q (w 0x6a4063865d11b2 0x410284b10466 0x8cc2ed81c28353 0x313c5bc82ec8387) (w 0x14ec4f282f502fa 0x32c46886090d36 0x7ce258801f0a22 0x6f611281bd083d)) (q (w 0x8a103c1b113dd 0x5e00b801d0042 0x166c6188b55156d 0x2ef4175867f03ee) (w 0x1a6c30480150cba 0x15f440b401d8412 0x89431581bd049e 0x7de05e88548043))) (q (q (w 0x167a119c609061d 0x26fa13fc209016a 0x276412642938bb6 0xa5e3138749049b) (w 0xeda152c1731939 0xf0c30e80ed11ee 0x6c42818207059e 0x1640f842a98ab6)) (q (w 0x112c244801680b3 0x15c411281db0a6e 0x18c1db41f18c4e 0x23dc35381e50b8a) (w 0x156c60c867f0c4e 0x123c309865080c7 0x18e03183e1002e 0x1a6c30b81990b39))))) (q (q (q (q (w 0x79605f826a8333 0x9a135c9ad10a9 0x802013c0c5096a 0x8f2155c341068e) (w 0x1804541868b0622 0xa0400b855f0952 0x1ae44b383210df2 0x7ea11ec6a9033a)) (q (w 0x2b7c39e42b7955e 0x118c1b1823905ee 0xcbc06b89bd06be 0x13cc28389710eee) (w 0x2c24c87710a72 0x5a15dc19f0df2 0x20c0af808d811a 0x1f543da8289045a))) (q (q (w 0x2c0ce80d70202 0x2a215ec9670df2 0xaf2054c6f90412 0x1aa420d80a90576) (w 0x5c60489728577 0x259c15d87cd0512 0xaee20d86f9033a 0xaec44781011161)) (q (w 0x2a406b80030016 0x67c1d082b68577 0x8f4459888f1162 0x1a4400580a90576) (w 0x86415942b78006 0x1a444d989db06ca 0x12d40c886588577 0x51c5a08b0f0746)))) (q (q (q (w 0x8b4041808c828f 0x1cb40a3807c811b 0xbf417b8a770e32 0x235c0808ba70576) (w 0x2c14388db1136 0x23203ec2b70032 0x55403e408d8512 0xcbc105801680fb)) (q (w 0x31744e585231862 0x106c4d9809f02fa 0x1be435c85c70d22 0x7b44dd82f50eee) (w 0x95c11e80248203 0x13f40f6800d0202 0xa0400b407d80fa 0x51e27a82828203))) (q (q (w 0xad419880f5014d 0x2ac0a3873d0ed2 0x220c58c40a7850e 0xd7c1b183f105ee) (w 0x25c430e832f121e 0x15dc2b985390eb6 0x2c3c687881f014e 0x229c05488a30afe)) (q (w 0x1a4c37c86a910d6 0x29e2e78287174e 0x56c3d7808d0f9d 0x259c053814b02ba) (w 0x1fe444686f9047a 0x1f4455807d114a 0x29e407889e811b 0x8f203ec07d011a)))))))) (q (q (q (q (q (q (q (w 0x2b2c1e1845303ea 0x2abc0fd8439086e 0x259c12c89d310b6 0x1a443f5884f0df2) (w 0x215442e85cf04d6 0x15ba046c07d10a6 0x23443140a9828a 0x1be40ab407d80fa)) (q (w 0x3414120408d918a 0x2362e7808c8157 0x22bc046823d0031 0x224445f85cf0006) (w 0x9203ec07d1142 0x139403e402584ae 0x51603b8306811b 0x57603e808f011a))) (q (q (w 0x3152009c05d0025 0x2d422380170912 0x227a0c8c6ff0412 0x2234452808d1226) (w 0x13940ef408d82ba 0x23ca03ec08d00fa 0x2361e780f3036e 0x1f520aecc810fad)) (q (w 0x14b20dbc7dd04b2 0x12fc2bb81b907e2 0x3040db80cb0a22 0x2aa40cf8adf15de) (w 0xe1c052814b042e 0x1c04348835506fe 0x9f446187dc8183 0x13c06041f585ea)))) (q (q (q (w 0x1c040fa837f065e 0x1f5c0948cd08183 0x224c1d381148253 0x276c25f89fd05f6) (w 0x1f3401d82591552 0x30444b889b0a66 0x52c1aa8129036a 0x85c19789bd070e)) (q (w 0x1c040fa837f014a 0x22f428380ea8183 0x23140e085cf0632 0x2bd446088bf1122) (w 0x2940b2804f0182 0x7d41bf8387065e 0x5cc118800b0002 0x1f438081db033a))) (q (q (w 0x73c3d740c189ca 0xe1c23681650632 0x1c043fc86db04fa 0xac3e7814f1156) (w 0x1c040ed87f902e6 0x304450888d00fa 0x91c003402b89ca 0x306015807d06aa)) (q (w 0x22341e5803919ed 0xac06088a5113e 0x1c0c66382a48183 0x1f4060819703b6) (w 0xae03e80010056 0x2ac159407d89ce 0x31400586931686 0x64a055cc5d0662))))) (q (q (q (q (w 0x29dc67687630f26 0x5542bf8b07161e 0xbd418389bb1162 0xac1f786db1342) (w 0xc45788b51166 0x86445a80aa8183 0xd9412389db1366 0x2ae0aa829d0d26)) (q (w 0x91c18389bb1161 0x2ae2e480ab05ea 0x2ac075c32b11ad 0x2ae03e80c104e6) (w 0x2ae05584ed0055 0x2ac060c459060d 0x21a444f40ab80fa 0x2ac03e8855022b))) (q (q (w 0x4a630089c88157 0x5f40d58b130981 0x97c1af8135009a 0x21bc61783371552) (w 0x2c1c58786910006 0x22c42bf8257115e 0xc4598003004a 0x22bc055808702aa)) (q (w 0xc03e818f04d6 0x4d601584ed0056 0xcac0b485c91161 0xac1838015001a) (w 0x3603e81350156 0x3445080a710a9 0x3601584ed00fa 0x65a055c55f002d)))) (q (q (q (w 0x2f441394135811e 0x3403e8355000e 0x5a4271813482d3 0x2e209ac00d0056) (w 0x21c0b9804d0072 0xac0c7807d113e 0x13b409a800d03b6 0x118c242400d8056)) (q (w 0x30bc4d08239009e 0xae5078155066e 0x36201cc1790eed 0x8ec00b844b024a) (w 0x1f635c89670df2 0x1f446288db0055 0x89431386a70b4e 0xe443140b9801a))) (q (q (w 0x8ec56540d9801a 0x218c59889670036 0x36400dc6270db6 0x3400a80b910b2) (w 0x103c1ba40b989ce 0x194c326848b020e 0x8424c87b1045a 0x14e445883a10ba6)) (q (w 0x1be41ab89ab0072 0x91c18388af111e 0x89431386910d4e 0x3172010c0b9001a) (w 0x5c291891d05ea 0x6ac1ed8407045e 0xcbc4de82e10836 0x22bc37c835717ae)))))) (q (q (q (q (q (w 0x8943138247060e 0x30405c8021001a 0x123c00b40218172 0x306433f8297120e) (w 0x2e62b886ff0ab6 0x23c44780131171 0x1ec2060c0150172 0x97c11686ef1012)) (q (w 0x30424984f1052e 0x23c37f86270d4e 0x3411280210172 0x8405c81df002a) (w 0x860068015044a 0x1c0411d80a1002d 0x2efc18380a18c4e 0x1c0431382250896))) (q (q (w 0x84006801503b6 0x85431a8a148043 0x8dc14881950302 0x59c327863f01c2) (w 0x1a9c36d832501ba 0x8ec00b40c184ae 0x3664b386f90502 0x2cbc10a8291057d)) (q (w 0xbbc05a8529037a 0x41e11280150b06 0x189c092c0d90031 0x8400a86a7026b) (w 0x3040304169801a 0x1ae437c8c190a72 0x8400a8247060e 0x306006822502d2)))) (q (q (q (w 0x304c10a82950301 0x14a418d822b037a 0x1b6c2c182ef016a 0x5a60df82250d4e) (w 0x189c112844b0141 0x4020c0c1db0e02 0x41a080c6ff0df6 0xa2c0c8816903c2)) (q (w 0x5a62b886a7002a 0x15c405c8101060d 0x343538015044a 0x1cd2010c0c10042) (w 0x33ec1a380f90946 0x22aa060c9010a8a 0x1a9c112862700fa 0x340c0802110aa))) (q (q (w 0x1f44b5889e80fb 0x22aa03ec021050e 0x5403e8855177e 0x1f6010800d044a) (w 0x215411280b90229 0x3403e86ff03e2 0x215203ec021002a 0x36445540f98002)) (q (w 0x1a9c03e8627022b 0x6060108015001a 0x64601088a1014e 0xb2c14b8c2711f9) (w 0xda407b8337091e 0x1bfc0b481010fe6 0x89435381910ae2 0x3403e8181113e))))) (q (q (q (q (w 0x1f407c8021002a 0x92c25f40218042 0x3140e5407d8546 0x4060af8b9681f3) (w 0x27420b4c1eb1101 0x340a0c0c1fd017e 0xcdc0d688ff04ba 0x646143866d141e)) (q (w 0x64e61b8ca71845 0x65629482b1041d 0x5c6143817107d1 0x24f40d880ef0305) (w 0x60e143866d197a 0x2aa40cf8adf0ed1 0x23141ab88be832f 0x6b611a8306833b))) (q (q (w 0x176452183571135 0xd5c46741b58042 0x6fe01085d51436 0x6fc645825911ad) (w 0x8400a85d1036a 0x5a0e0c6db1662 0x3142a041cf875e 0x259c14080aa83bf)) (q (w 0x2ae35486f915f6 0x1c9c10e8caf07a9 0x6c43f08b6f0afe 0x5a438c41e18d22) (w 0x2c1a383410cda 0x9644654169850e 0x1b6c598801511b6 0x2df4348816883e3)))) (q (q (q (w 0x91c00381f10042 0x14440e5870c82d3 0x19b415587110196 0xa1c5be800b068e) (w 0x840f8816905ba 0x77a0b4c247000e 0x289c4e182dd15ee 0x2c0b48851030a)) (q (w 0x91c00381c10d22 0x845be832f066e 0x6dc4b98b6883bf 0x1b6c5988021002a) (w 0x15cc0a98074836f 0x6dc11184b50742 0x32c17a81af002e 0x14e42b0855f018a))) (q (q (w 0x24bc23d81d703ba 0x77c10b817f14e6 0x1a44010801516fa 0x70435486db1662) (w 0xcbc19b8247000e 0x316055801880eb 0x54123800700ea 0xb3203ac337065e)) (q (w 0x1a059c28f0166 0xcc4dd417f97a2 0x17343548157117a 0x22bc37c80ab0ba2) (w 0x5412388c5033a 0xce46086910042 0x224445e8c8b04e5 0x17642ea88bf02af))))))) (q (q (q (q (q (q (w 0xca0cec0210ba2 0x93203ac32f00ea 0x189c0b684f10bc2 0x1a0b6c4930dfe) (w 0xcdc04781b789ca 0x1afc0e7407580ea 0x286c521866f0cfe 0x1aa42ad80b90de2)) (q (w 0x3fc37f8021002a 0x5b444740ff8b8e 0x17442ec80ff06d6 0xca07fc021002a) (w 0x3b464d416d985e 0x2bfc167861d0786 0x70635481b1040e 0x2bec0e08b090de5))) (q (q (w 0x2174004815c8383 0x7a4431400991ae 0x8465e800906ae 0x5c29c86db1662) (w 0x704062855f0ac2 0x5436d80331662 0x1d40b6815d8042 0xa2c496811682db)) (q (w 0x4437c88c4822f 0x841aa8c2f0023 0x37c27388948383 0x5446b82590186) (w 0x8465e86db1662 0x136c1f280508187 0x45c4d588f70036 0x23fc07680c30c4e)))) (q (q (q (w 0x2cc43548021002a 0x187410340518db6 0x400c885d0eb6 0x5402881350042) (w 0x60444d40518d52 0x19418c814b119e 0x124422684490aea 0x1dd4309865108fa)) (q (w 0x45c28d801b014a 0x32f44de81ab0012 0x2cc401086a9002a 0x1bac00b81250db6) (w 0x14429c85610abe 0x1d4004c6a9002a 0x177200dc1c102da 0x2644628051997a))) (q (q (w 0x5b40e0801b10b2 0x1d401080150db6 0x1c61688ae8037 0x6e00180750036) (w 0xd541b181550021 0x572032c0750042 0x2600180070012 0x6c0a284e50035)) (q (w 0x322c0df401b8006 0xe444d4099836a 0x31c46b40399916 0x26f40e689b305ea) (w 0x17445218a1b0d22 0x174403a885d0002 0x29603280210036 0xf743388441060d))))) (q (q (q (q (w 0x317c2de887b10b6 0x544de81ab0516 0x6c2ea85c700ea 0x189c35380650042) (w 0x182c0504075814a 0x189c645830f10a6 0x284000885a8143 0x842ea85d90b8e)) (q (w 0x29403a817f0143 0x19600d819d00ca 0x17441b584e71485 0x1d6032801b0042) (w 0x2e4052c1171161 0x19404780ff00ea 0x5400d85c70baa 0x1bac094401b8042))) (q (q (w 0xc8414080d9002e 0x6437c89670156 0x1d65c8802080cb 0x2df403a88d30321) (w 0x1d601086910016 0x26ec06c862f0aa5 0x1d400c80ab8d52 0x2c0c84075802a)) (q (w 0x8405ccb7d0d22 0x232c1de88d28187 0x30c063c5f30bea 0x161403280210036) (w 0xd5400a86a900ea 0x2fc09b8c7080cb 0x24f44ed87d101da 0xd54001841b038e)))) (q (q (q (w 0xcbc5fe407585ea 0x1f440308c530a72 0xbd403a85ef0aa6 0x1ec400a89bb0eee) (w 0xc00d802104ca 0x104c17240758df2 0x15fc3128caf0f16 0x1d44588b6f0fc2)) (q (w 0x22cc45a83070362 0x984131801100ca 0x2c00d86db06aa 0x19600180210d22) (w 0x1a4400d892902d1 0x16cc333801900eb 0x17ec431810b0c3a 0x542c3825911ae))) (q (q (w 0x2cc400180070042 0x194004832f0db6 0x7c10d82aa8187 0x6c143807510a2) (w 0x30c06380c50042 0x6c00a8009065e 0xc03280070042 0x23141978050800f)) (q (w 0x1c45f80110066 0x2aa003c021002a 0x235c45989bb07a2 0x17440ea8a1b048e) (w 0x1a440108015000e 0xd6c0ff40078036 0x14e400b8d030c1e 0x3643ad823b065e)))))) (q (q (q (q (q (w 0x97c37c896706ae 0x6200fc6270d4e 0x5400f88db0172 0x8434880070036) (w 0x184649852e8067 0x1be460c80b90a72 0xcc45a83070d72 0xce0108003000e)) (q (w 0xd5c43181e90031 0xcc5988009065e 0x2601080070db6 0x8400480a30021) (w 0x139c4484009800e 0xe400f88ce8023 0x2940d64033802a 0x26f405040398b4e))) (q (q (w 0xe404c8033065e 0x17640038691048e 0x6c00481d10baa 0x17642ea81570042) (w 0x1e01080070012 0xe9c5e3400989ca 0x13c41b581e104b6 0x4ac0bd8497111e)) (q (w 0xc1c096805d0026 0x9941308009116a 0x6c12f86910db6 0x8400386ff011e) (w 0x1e003808f036e 0x1bfc313857100c5 0x262ad82690406 0x283c103861d0229)))) (q (q (q (w 0x1aa40038015066e 0x1c45280210362 0x6e00388a1014e 0x22ac00a801f185d) (w 0x8400d80071142 0x1c45080a70d26 0x189c08a889e803f 0x5400f801b0d4e)) (q (w 0x1c450880f000e 0x27fc154889e8037 0x1bfc00381b1066e 0x306200fc0210036) (w 0x39429c83c30262 0x25ac07b81ab11fa 0xcdc272889f13fe 0x189c353801b0dfe))) (q (q (w 0x6e003801f114a 0x17544518c8b014d 0x174445285d9111a 0x7e00380210036) (w 0x1bfc2b88293002d 0x7c45040338c4e 0x228c53283db0066 0x17642ea88a5111a)) (q (w 0x1c010801b0ba2 0x229c0c180008037 0x1b6c0f182170ba2 0x1c00d88550042) (w 0x6c0188854803f 0x7c44f8021000e 0x22aa00fc007114a 0xc600386270eb6))))) (q (q (q (q (w 0x194463784910f5d 0x5c4018613111a 0x5443685390ac2 0xc438086270476) (w 0x228401086db03c6 0x1c00d8855003e 0x331c1ab88aa8063 0x7c00d88550002)) (q (w 0xc60038031113e 0x466389d510a1 0x1594380885512f2 0x2404288a3113e) (w 0xc400f826d10da 0x1c00d8855002a 0x2627080078042 0x46a00dc15502b1))) (q (q (w 0xde43ef401f816e 0x22b2010c865115a 0x36c3cd40318a2e 0xec641403381a6) (w 0x42444640398f9a 0xd8c11c89bc80a3 0x1a4c2908a770676 0x17600488df0ed2)) (q (w 0x1864328b3104f1 0x2a1c471802700ba 0x2446f85770a1e 0x18e2bb84f30a92) (w 0x2194032c337009d 0x11c019811302e6 0x237c29f876b05fe 0x8b40588089176a)))) (q (q (q (w 0x159c3de808302be 0x18c23e848308fe 0x2562019c19f0012 0x238a02ec05d00ca) (w 0x2a1c02e806180c2 0x15d42b9847f0a12 0x237c456819f0066 0x9e2019c00b0012)) (q (w 0x18e42f805d8e0e 0x1ce2032c54b0065 0x31a203ac76912ee 0x198c3338367079e) (w 0x256425a8219053e 0x1d417e847106ca 0x1da43c884230ae6 0x67c559857508fe))) (q (q (w 0x25b44ed40758d26 0x7c0a44085925e 0x2bc04a834b11f6 0x1ea4041815f045a) (w 0x33200fcad9024e 0x2fc069802300be 0x2bc04480fb0226 0x1743dd808308be)) (q (w 0x7c0b981db02c2 0x1d42ba847d1566 0x120c23f84230e52 0x67c03283330aea) (w 0xcc00580091566 0x17e4538162803f 0x17c42a805d1155 0x7e0058033003e))))))))) (q (q (q (q (q (q (q (q (w 0x226c02e816310a5 0x2444e889710ce 0x1c1c04b401f803e 0xce00488e30042) (w 0x122032c01f0a96 0x8b4024c1650e0e 0x1f1c4a387dd0106 0x1d423e84830f42)) (q (w 0x194199857513fa 0x7c004800b0066 0x2459f4065802a 0x22b44da87ce80eb) (w 0x5cc02440898012 0x20c116808910aa 0x15d423e84830f5e 0x19400a88ab00ea))) (q (q (w 0x2400f8051003e 0x240aa8060803f 0x17e42fa878c8093 0x1960aa801e80a3) (w 0x276c497821f0609 0x1b92013c74f004e 0x21403ac3490492 0x3bc12980848113)) (q (w 0x92430f89f9009e 0xd14564834b11f6 0x9e1a28027150e 0x242b685690666) (w 0x7c024800b024e 0x13c59b409580ca 0x25e1a58085130e 0xd1403a80998902)))) (q (q (q (w 0x2c093854b0ade 0x236a024c0490452 0x7c04a804900c6 0x17444d404980ca) (w 0x7c024815510a6 0x15a41a280888093 0x1ebc07681e480c7 0x52c0a988fb010a)) (q (w 0x5cc03a8345114e 0x7c0aa854b10aa 0x2402488ad024e 0x22600484428093) (w 0x25600f80490a96 0x15b42b487d9004d 0x194005803b0086 0x9e00f80490112))) (q (q (w 0x15bc3e6847f0131 0xccc02a834500ea 0x9c0058009012a 0x7c02480650112) (w 0x7e00f8049082e 0x18240cc81bd1361 0x26c2013c1790d36 0x1a6c304803b8332)) (q (w 0x160c01388e28087 0x241e28a890d56 0x9e00a801f0b8e 0x9c024c05102c5) (w 0x2403040278016 0x5405d804280c3 0x1aac0de82e310c6 0x171c10683b10b06))))) (q (q (q (q (w 0x27e2021c01f004e 0x2b241a5861d1986 0x13f2032c5830a96 0x194548408980ba) (w 0x22435585c700ba 0x9c00f80610086 0x122019c033004f 0x182427e40438016)) (q (w 0x27c28880cb00fa 0x1862e3869303da 0x171c0328c850139 0x1aac019828700c2) (w 0x7c143802700c2 0xce435805e804f 0x173c45286ab00c9 0x9c456888d1516))) (q (q (w 0x7e004801f0b8e 0x2272013c00b02c5 0x61415740398072 0x1b40d981d880c3) (w 0x238c59881f280cb 0x15943ef802106f2 0x5f417a82ec8043 0x237c0c8406d8736)) (q (w 0x2c03ec6930012 0x2c024801f16fa 0x12d423f87128113 0x2b2456c8085012e) (w 0x16e408e40958a1e 0xd0c59e8cbd009e 0x1a4c04280630d66 0x143c2848b7d050e)))) (q (q (q (w 0x1d2c04a40638e96 0x81432e88d0812b 0x238c598886501be 0x217c5b888da812f) (w 0x22404b809501ae 0x7c00580090a0e 0x2df403e4089824e 0x6a203ec00b0092)) (q (w 0x234443288e31662 0x186004801500c2 0x8a456c80990151 0x49c030874b012f) (w 0x2642fa8ac88133 0x2c044807d00c2 0x1a4c0c84061803e 0x289c031407d96fa))) (q (q (w 0x18243f4889280c7 0x18c25a8c670c06 0x141c44d807d10a6 0x227444b81270016) (w 0x13c4c740638012 0x1d2c34983391a06 0x32f42308b6c80fb 0x2b241a580a90e1a)) (q (w 0x3e43a582870cda 0x24030889d00c6 0x18600f8b7d0016 0x25428887d90171) (w 0x2401885110fb2 0x18e030801f0016 0x25a03ec05100f9 0x3e403e874b1906)))))) (q (q (q (q (q (w 0x1b425f408996fa 0x217c06588c3125e 0x2243ec80d711b6 0x18c07c802100fa) (w 0x7c5be800b0012 0x24030803900c2 0xce01988ac8043 0x89430485830075)) (q (w 0x1a0c13d4039802a 0x1861dd88be8077 0x1cba031c0150429 0x542a9406d802a) (w 0x25600a886c8113 0x95204bc0151361 0x543524099802a 0x27e00a83fc813b))) (q (q (w 0x70a02cc01500b1 0x5405540a1802a 0x1374382801c802b 0xfc049401d8a56) (w 0xe1c08981ef00da 0x5940418177013e 0x3bc32d403f83b6 0x1414f406d81e6)) (q (w 0x20e14380f1068a 0xa8a049c48112ad 0x8a04fc29f0ea6 0x226a03dc08100f6) (w 0x13c693408189d6 0x29601088ac8147 0x29e3ee803d0fa1 0x22aa054c0bd10ad)))) (q (q (q (w 0x2a445c40ab83ee 0x228400f889e8153 0x236400488b28163 0x238c00488b8816f) (w 0x2ee01088a48173 0x2fe432800910ad 0x30e4578009118d 0x237a062ccd51365)) (q (w 0x218a063c8b50012 0x4ec3b440cd8aa2 0x56c3668ab10a7a 0xed428f809c81a7) (w 0xb8c2c18609037a 0x28434e86ab044a 0x337449d409d8e0e 0x30fa06bc3391892))) (q (q (w 0x36617e869306c2 0x22ba030c06111ad 0x2ac45040a98152 0x2406888c681b7) (w 0x271a068c0b90152 0x22c2051c3390146 0x1f6a072c8d10012 0x271c1e681ab0a72)) (q (w 0x91c44640f18672 0x4e445a40f3911e 0x3e6003810481ef 0x2f642980bd1121) (w 0x2a4047803d0155 0x7444940ab87f2 0x944447401d8f9a 0x223c004889c81f7))))) (q (q (q (q (w 0x1f7c00487d081ff 0x42e00388ac8213 0x44e44785d31161 0x45613980771171) (w 0x44a08bc3ef1249 0x45c067811709ca 0x13840bc86d6819f 0x5f435e89b305ea)) (q (w 0x18240cc87e500c6 0x139446281bd0d36 0x160c08b81150d56 0x33e06785c70d26) (w 0x33c45f84e51165 0x44e2728114819f 0x1cd4323849d00e9 0x10a40f3880701de))) (q (q (w 0x138444880b10742 0x3c402783c307ba 0x2c19c89c71892 0x33c06182251182) (w 0xd2c0c44075917e 0x76c4628b33023e 0x89403a885902e6 0x44c06188bf117a)) (q (w 0xe203ac1150012 0x1a6c270841f02f2 0x271c46287d30356 0x139c2c1821110ee) (w 0x9cc45f86ab0186 0x231201cc11300ea 0x1d413988bf013a 0xe6089803910b2)))) (q (q (q (w 0x13a408540758246 0xe413a8075011e 0x23e2d3880f00eb 0x23c063802b00e9) (w 0x434150402b8b4e 0x1b12047c693053e 0x28c12286e509c2 0x13c028808f05ee)) (q (w 0x23fc4da80d91336 0xa1c25885a700ea 0xae01583390db6 0x9bc04c85070da1) (w 0x5cc34e84e11176 0x169c03a802b017e 0x40a04cc0ff0172 0x266015809909be))) (q (q (w 0xa7c150802d0181 0x1d4143800b0d26 0xdfa016c89b0b4e 0xbd45988095198e) (w 0x218c0b988e3005a 0x13ac04c803d0056 0x215a04ac123005b 0xae04a802b09c2)) (q (w 0x26602e84e11171 0x25404c84e1014d 0x9140e9402b8056 0x26f44c3851315be) (w 0xd2c5648c83029e 0x26603a800b111e 0xb404a802b09c2 0x412015c4eb0b4e))))))) (q (q (q (q (q (q (w 0xc1c07b845902c6 0x169c03a80070016 0x139c00f402d8056 0x1d4015802d003f) (w 0x2f4445d402d8b4e 0x169c03a8007115a 0x27cc04c40958056 0xb4183805d080e)) (q (w 0x26604a802b0b4e 0x76c02681ab0fed 0x21c113809502e6 0x1d400f8099005a) (w 0x282015c02b0b4e 0xac46b402d8e0e 0x1d40dd889a80eb 0x13a41394075807a))) (q (q (w 0x247203ac075012b 0x22ec34e82f508ae 0x45403a88b91342 0x40a04cc07510ae) (w 0x1d603a809906aa 0x1d204cc4ed04e5 0x276091807589d6 0x9a051c4eb111d)) (q (w 0x9c36340a7916a 0x27403a88b510ae 0x1ec4076803e8173 0x1743628c6f11f6) (w 0xd540b980a90e0e 0x1d436d888f0172 0xfe275809d1172 0x22b412186b504e5)))) (q (q (q (w 0x48c015803f001a 0x1d405388ba80eb 0x454015803f001a 0x174203409d80ea) (w 0x22ec005854b00aa 0xac45a889f001a 0x274054830708b2 0x1384006c03f00ea)) (q (w 0x7e006801f007f 0x1e3202ac4e70019 0x12ec20086610b5e 0xa6c386802f0052) (w 0x1d6005869314ee 0xd7435981510e89 0x27606b829d1476 0x22ac44d82c700ea))) (q (q (w 0x8fc4e380d900a2 0x13c2648039050e 0x3462480ef0672 0x2e627288a08153) (w 0xce402780d90139 0x7204ecc4901de 0x1d4386889103ce 0x21dc005809d14ee)) (q (w 0xb1c19c804f138e 0x8fc0288c4901de 0x342648039050e 0xfc02a80a90172) (w 0x216200ec00d003e 0x74006803f89ca 0x1394061401d803e 0x132400e801f009f))))) (q (q (q (q (w 0x173c492401d801a 0x132400e803900a3 0xec202ac043001a 0x34015805509ce) (w 0x139c1e24055803a 0x24015801d00aa 0x1e44de401d801a 0xae04381730696)) (q (w 0x1394462805d0fa5 0x11743b44055801a 0x1014200850d0a2a 0x1c340178029097e) (w 0x27c46180cb086a 0x23416580ef00aa 0xa1c11f800b0696 0x230449286930072))) (q (q (w 0xac27084e50162 0xe4028800d0992 0x7c027800d0992 0x3600e800d0992) (w 0x3a00ec05f10a9 0x5bc25d82a7028e 0x1f451384a10396 0x22843bd8b7d03d6)) (q (w 0xbdc2708ced0e32 0xce443b81af1a06 0x3644e3874b0d1a 0x30c42c88c1050e) (w 0x3434984c90016 0x8400e80a4801f 0x2c00784e109ce 0x462007c4e50012)))) (q (q (q (w 0x3bc2d286b305f6 0xd2c33682cb02e2 0x76006800b050e 0x249407f889702c5) (w 0x1764264800b09ce 0x219200fc00d001e 0x175442d80090b42 0x138c42c85d110ba)) (q (w 0x3400785d910a6 0x221c45f400f803e 0x2ea00fc00d0186 0x1384273800d110e) (w 0x7e26484e5003e 0x7c06884e10149 0x139c00783550992 0xeac047401f8012))) (q (q (w 0x2b6404288ff01de 0xa1c00e834b0cda 0x229c00ec00d0e96 0x3c1aa80a50042) (w 0x86270800909ce 0xa6272802d1179 0x2f4014870701bd 0x34273800f06aa)) (q (w 0x3a401084e1003e 0xd54270802101b6 0x1384050401f801e 0x290c43d889b0e0e) (w 0x7c2ec84e7001e 0x58c00e400f801a 0x3c066401d8016 0x247401388ba803f)))))) (q (q (q (q (q (w 0x13a41fc4021801e 0x115c45c869d0042 0xcdc681896b05ea 0x3c07b800d0d26) (w 0x7e258801f050e 0x3c07b84b10039 0x24bc04f83aa8043 0xd1c251800508f6)) (q (w 0x1a4c48080530a8a 0x3c07b800d0016 0x19b40108103050e 0xa1c258800d001e) (w 0x3c04a801f06aa 0x15040628120800b 0x3bc32f80a10b4a 0x23fc37187070656))) (q (q (w 0x2df422c8cbd137a 0x58c1a58ad90a96 0x1a4c005866d003a 0x3dc1398287001a) (w 0x1c0078307020a 0x3c08a401d800a 0x742b283070cee 0x160078005000e)) (q (w 0x3ea00ec0a704e5 0x142ec800f09d6 0x176404084b1001a 0x106200fc00d000a) (w 0x6944de88ff042e 0x2df41a58ad90766 0x2c44f81750fca 0x142e880eb01ee)))) (q (q (q (w 0x3c00f830701f2 0x85c1004021801a 0xecc0d28083013e 0xd1422883390816) (w 0x11e40ba87e50946 0x1d2c01085430a0a 0x3dc2e3800b0d26 0x3400285d101d6)) (q (w 0x3c00f830701f2 0x860078099050e 0x3400285d901e5 0xc1a014c00f003e) (w 0x142ea80210242 0xa4007801f001a 0x45407b8026800b 0xf425880010aa2))) (q (q (w 0x3600284e10032 0x3445d80571341 0x12c40008551022a 0x142708019007a) (w 0x3e0028018801b 0x7e00283110b01 0x2010c0050049 0x203c4294025800a)) (q (w 0xa627480c2804f 0x95a015c24f00b1 0x354011402d800a 0xc44020824f00b2) (w 0x9fc2ac855d0112 0x82405a86091862 0x1fc034402f800a 0xbc00c40398046))))) (q (q (q (q (w 0x2e52017c005005a 0x3401940418ba2 0x56c069874c809f 0xb04142898280a3) (w 0x1429480dd064a 0x56c0cb874c80a7 0x6c446f80530fbe 0x1bc0b5405381fe)) (q (w 0x5f4020806503b2 0x176446f81b100a6 0x2d9c031405581fe 0xbbc31582ad00af) (w 0x14a40bc82330fca 0x1660028609001a 0x13c0248055016d 0x12600584e700b2))) (q (q (w 0x26c2458111015d 0x40404b801704e2 0x124007401782be 0x1260068007005e) (w 0x13e4698163016d 0x14c02ac4c702c5 0x3400380330362 0x225402887d680a7)) (q (w 0x18fc02988d3016e 0x143048529121a 0x3f460887bc80a3 0x193c14280231336) (w 0x14e00280dd02ce 0x72a02ac1b100a9 0x194037870d0166 0x14c02a803101fe)))) (q (q (q (w 0x764132827700d6 0xcc0d88041098e 0xc60278a43000e 0x8cc315808900ad) (w 0x6840d1803102f2 0x3c304805102fa 0x139c006800b0a52 0xc60178049000a)) (q (w 0x22d400381631175 0xc6005800d0062 0x224188802b0071 0x3c618855900ce) (w 0x14a4273838b020e 0x8244aa80b5001a 0x405f402b800a 0xac0104033800a))) (q (q (w 0x1c400b87a88043 0x5f442e81b103b2 0x13340ca82c100b2 0x1b5c01d80dd090e) (w 0x144408787c70cba 0x215430485290a0e 0x140008853001a 0xa140d883d6802f)) (q (w 0x14a448682c110ba 0x1f1c06e810f0c12 0x64a015c0050002 0x1940ec81b900de) (w 0x18ea01cc0050362 0x164187817900b6 0xac0be803910ba 0x14a408787c701ba)))))))) (q (q (q (q (q (q (w 0x214c00688550c12 0x1400b800110be 0x176400b82291906 0x442a88530d22) (w 0xcc01084e7001e 0x1b2200bc005001a 0x5e0188017000a 0x132c010c505062d)) (q (w 0x1744010402b8672 0xc1c19c85e70056 0xaa010c00d0992 0x269c2ec83170bb6) (w 0x34183802101e6 0x3e400c40218992 0x34264802f0042 0x2152010c005002e))) (q (q (w 0x140068001048e 0x4a00bc021002e 0x4bc446818b09ca 0xbc173861d0032) (w 0x215400b88a10216 0x6002800d0002 0x4bc03b804b01e5 0x7c031862b0466)) (q (w 0xbbc00680190e0a 0x44528013800a 0x600b800d1142 0xae200cc0050581) (w 0x14190401f800a 0xae00285288043 0x2552018c0050649 0x140444033800a)))) (q (q (q (w 0xee002842e8073 0x1d0a020c0050ad5 0x1424a4049800a 0x13e0028c368097) (w 0x18fa028c0050279 0x141fb4053800a 0x15e00280e280ab 0x37202cc00501cd)) (q (w 0x14022405d800a 0x17e0028236808b 0x66a02dc00500b5 0x141194063800a) (w 0x19e00280e080cb 0x122002c0050029 0xa340a18a3b08c6 0x27e431082cf0592))) (q (q (w 0x9442c82e70672 0x5c093804b1182 0x5601781b1001e 0x32433485150979) (w 0xbe4164873d0746 0x153c310826302d6 0x27e41e3837111ce 0x1a440c683cf05ce)) (q (w 0x6c446087d31122 0x2c27384e50672 0x41238115002a 0x45401f802f002e) (w 0x41238017004a 0x1427288c6802b 0x3c00b8247022a 0x299a000c0150002))))) (q (q (q (q (w 0x187431586e10072 0xac304806502f2 0x139c19c800f001a 0x9d401288590186) (w 0x400b88bf04e6 0x5c0098060800b 0x2b2000c001000a 0x13cc371400580da)) (q (w 0x1c45d400d8d62 0x5613a80c28027 0xc1a00bc1631141 0x1ec026402b81f2) (w 0x13840488856805f 0x138445740398016 0x5c42a40398072 0x5e0058039114e))) (q (q (w 0x5f4283894f15b9 0xc4029803b00b6 0x1fba01cc02100ba 0xec3c1851501ea) (w 0x86c17a82f90e2e 0x1f4c1b888e7159a 0x22441d0800f0072 0x230445e802d09ce)) (q (w 0x1ca01dc0010672 0x50433e86890786 0x155c0d382990032 0x4fc49d808b0a72) (w 0x141c00681f9082a 0xc402e80210672 0x13a006c00102be 0x19a425081870cda)))) (q (q (q (w 0x3425b84bf0b52 0x1ecc46087d30072 0xe8434883390e66 0x36000800f117a) (w 0x140648187143d 0x2b3413182f90e32 0x2244006837111ce 0x22f4005803b09ce)) (q (w 0x1600083391182 0x22f400285d30021 0x1600b80430002 0x3a006c50f06dd) (w 0x139c10689d30072 0x46000885b0066 0x8428381f9139d 0x88404988ee8033))) (q (q (w 0x27842b78229055e 0x3c0188019038a 0x139c42989d3155e 0x175434a885910be) (w 0x152c000885b0022 0x1400b88590016 0x216400d8bd48023 0x5c00280110f8e)) (q (w 0x1400e8856800b 0x8c031801e800b 0x12008c05500ae 0x218a002c123004a) (w 0x13940024017807a 0x660028565022a 0x2ac007401b99c6 0x6400284c90aca)))))) (q (q (q (w 0x4cc25d40058036 0x13a445e4019896e 0x3944688007101e 0xf0200dc0050002) (w 0xba00ec0050426 0x2b7c01a401f831e 0x6ac00f80ff0ee2 0x1d1c3c58267003a)) (q (w 0x30bc583825f0e36 0xbd417c830100aa 0x31c2e4810911ce 0xa40aa80050016) (w 0x1400d802d00b2 0x2a1200ec00f007a 0x2aa4577803709ce 0x5540068b0f08c6))) (w 0x15fc00584e5002a 0x6c2e480070056 0x1400e810b066e 0xd8002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,6980034645),(2,127),(3,2089172),(4,2089175),(5,67),(6,6912745512),(7,252),(8,959370087072055336),(9,117661972283478),(10,15033417824),(11,117110873972800),(12,4280027476153483108381),(16,2072821),(17,9798992004),(18,193),(19,900825485100638280),(22,1515560),(28,76471347199566743295664196),(30,16980287575),(32,140204712886460),(34,134153036562579),(40,140754468642973),(43,1745045),(47,124807187726484),(51,103366442131496),(81,117662039064648),(91,126452293746774),(97,123153758814294),(129,117656200593472),(132,85770363387932),(133,14228111444),(203,122407650382620728362549280),(207,436895898267099168),(274,15638257704),(291,712789),(315,14905446628855235551270),(505,4362469405),(506,2150175607069564678944540112306220),(561,35738289020960),(569,262474118076943804446558969862),(781,1144031961552789569),(854,17046683732),(870,436891499951816733),(913,35737282355232),(1031,6510272577),(1139,4362567709),(1169,15100182600),(1232,6510092348),(1290,9076870068535266394247),(1346,9371972920119111884869),(1348,1144039663100477545),(1367,522470889196527684),(1390,486445941139210276),(1391,53331616145440),(1401,4021795574921199894577),(1559,6510092336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x42a00dc4e50025 0x7600288bb09c2 0x8c164804708e5 0xbe400c80450cd2) (w 0x239c1f9846305ea 0x19a00cc337029a 0x424473801905ea 0x139c5448a850072)) (q (w 0x3446f8021003a 0xb445d88d10d1e 0x144718001000a 0x91c00286ac8033) (w 0x17c50a40198032 0xbd411286270022 0x15c353802d1342 0x2dc2748015000e))) (q (q (w 0x1400c8007001a 0x13a400a400d901e 0x1400c8007001a 0x460128864801b) (w 0x40a00cc005001a 0x3400c8009002e 0x140858025000a 0x342588006801b)) (q (w 0x13ac456400d8032 0x14200bc005113a 0x1408540198df2 0x7e00480a2803b) (w 0x7400f84eb004d 0x940028015002e 0x1c8c00640179246 0x231c270861a803f)))) (q (q (q (w 0x460028011000a 0xbe436683f50ae5 0x6402087d10a0e 0x2b7c00f800f05ea) (w 0xcdc0aa89a108c6 0x203c00488b50016 0x4400b8005002a 0x40c01e800e8017)) (q (w 0x2c00880050012 0x72004c0050216 0x12c4004c00909d2 0x2bcc0e48adc8017) (w 0x30bc56f819f04ee 0x240068155032e 0x2abc44e888911be 0x1a5443284e7150a))) (q (q (w 0x2400288d10baa 0x4c0618001001a 0x2446885d50006 0x400680050016) (w 0x1754001801a801f 0x4006800511a2 0x1c007800b0012 0x250016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h64 h76 h91 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z183,Z4093,Z183,Z183⟩,(R u120 Z1228 120),Z2022,(R u121 Z2940 121)⟩,⟨(R u108 (R u76 Z598 76) 108),Z1514,(R u101 Z2310 101),(R u120 Z3299 120)⟩,⟨Z896,Z1655,Z2511,Z3774⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u37 Z1882 37),Z2824⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4115,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R (R Z1311 u28 28) u154 154),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1543,Z2362,Z3352⟩,⟨Z927,Z1726,Z2591,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u37 Z1910 37),(R u120 Z2890 120)⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,Z1339,(R u108 Z2154 108),(R u121 Z3144 121)⟩,⟨(R u15 Z730 15),(R u27 (R u15 Z1565 15) 27),Z2387,Z3524⟩,⟨Z981,Z1763,Z2644,Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z499 76),Z4161,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1456 21),(R u108 (R u76 Z2253 76) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z815 76),(R (R Z1630 u64 64) u160 160),Z2425,Z3645⟩,⟨Z1020,Z1808,(R u120 Z2679 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1064 85),(R u108 Z1849 108),(R u120 Z2790 120)⟩,⟨⟨Z284,Z4101,Z284,Z284⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u121 Z2944 121)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1527,Z2330,Z3306⟩,⟨Z901,Z1659,Z2548,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨Z400,Z4119,Z400,Z400⟩,Z1319,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z678,Z1547,Z2370,Z3449⟩,⟨Z934,Z1732,Z2600,Z3903⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u120 Z2903 120)⟩,⟨⟨Z477,Z4141,Z477,Z477⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2170,Z3199⟩,⟨(R (R u15 Z748 15) u143 143),(R u27 Z1571 27),(R u15 Z2391 15),Z3547⟩,⟨Z990,Z1772,(R u60 Z2649 60),Z3947⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,Z1213,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨Z505,(R u85 Z1475 85),(R u108 (R u76 Z2262 76) 108),Z3247⟩,⟨(R u76 Z822 76),Z1634,Z2439,Z3663⟩,⟨Z1030,Z1813,(R u120 Z2686 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4013 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u108 Z1858 108),(R u120 Z2794 120)⟩,⟨⟨(R Z297 u69 69),Z4105,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u108 (R u76 Z611 76) 108),Z1533,Z2342,Z3319⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),(R Z2565 u178 178),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,Z1328,Z2117,(R u57 Z3117 57)⟩,⟨Z687,(R u27 Z1554 27),Z2375,Z3496⟩,⟨(R u27 Z945 27),Z1752,(R (R Z2615 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u101 Z1937 101),(R u120 Z2909 120)⟩,⟨⟨(R Z481 u12 12),Z4147,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1431,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3206⟩,⟨(R u15 Z785 15),(R (R Z1600 u79 79) u91 91),Z2399,Z3613⟩,⟨Z996,Z1782,(R u60 Z2656 60),Z3951⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨(R u27 Z528 27),(R u85 Z1488 85),Z2276,Z3260⟩,⟨(R u21 (R u1 Z847 1) 21),Z1640,(R (R Z2457 u44 44) u176 176),Z3670⟩,⟨Z1037,Z1819,Z2700,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u37 Z1874 37),Z2799⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,Z1296,Z2059,(R u57 Z2956 57)⟩,⟨(R u15 Z621 15),Z1539,(R Z2354 u62 62),Z3325⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2586,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),Z1905,(R u120 Z2886 120)⟩,⟨⟨(R u1 Z420 1),(R Z4131 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1335,(R (R Z2140 u44 44) u170 170),(R u121 Z3132 121)⟩,⟨Z718,(R u27 Z1560 27),Z2382,Z3517⟩,⟨Z959,Z1758,Z2626,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,(R (R Z1442 u91 91) u124 124),(R u108 Z2205 108),Z3210⟩,⟨Z792,Z1614,Z2411,Z3639⟩,⟨(R (R Z1013 u28 28) u148 148),Z1791,(R u60 Z2667 60),Z3955⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4088,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨(R u27 Z532 27),Z1503,(R u37 Z2287 37),(R u120 Z3292 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1647,(R u108 Z2472 108),Z3746⟩,⟨Z1041,Z1831,(R u37 (R u21 Z2720 21) 37),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R (R Z1843 u44 44) u164 164),Z2753⟩,⟨⟨(R u76 Z184 76),Z4094,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1229,Z2029,(R u121 Z2941 121)⟩,⟨(R u108 (R u76 Z600 76) 108),Z1517,(R u101 Z2311 101),Z3300⟩,⟨Z897,Z1656,(R u121 Z2516 121),Z3810⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4116,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R Z1312 u28 28) u154 154),(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,Z2365,Z3384⟩,⟨Z929,Z1727,Z2592,Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R u37 Z1911 37),(R u120 Z2892 120)⟩,⟨⟨Z466,Z4136,Z466,Z466⟩,Z1340,(R u108 Z2156 108),(R u121 Z3150 121)⟩,⟨(R u15 Z731 15),(R u27 Z1566 27),Z2388,Z3525⟩,⟨(R Z983 u91 91),Z1765,Z2645,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z501 76),(R Z4167 u62 62),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1461 21),(R u108 Z2254 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z816 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3649⟩,⟨Z1022,Z1810,(R u120 Z2680 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1065 85),(R u108 Z1852 108),(R u120 Z2791 120)⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u121 Z2945 121)⟩,⟨(R u108 (R u76 Z607 76) 108),Z1529,Z2333,(R u120 Z3310 120)⟩,⟨Z902,(R u37 (R u1 Z1666 1) 37),Z2551,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨Z402,(R Z4122 u62 62),Z402,Z402⟩,Z1322,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨Z681,Z1548,Z2371,Z3488⟩,⟨Z936,Z1734,Z2601,Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),(R u101 Z1934 101),(R u120 Z2906 120)⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2188,Z3201⟩,⟨Z777,(R u27 (R u15 Z1572 15) 27),(R u15 Z2392 15),Z3601⟩,⟨Z992,Z1773,Z2650,Z3948⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z510,(R u85 Z1482 85),(R u108 (R u76 Z2264 76) 108),Z3257⟩,⟨Z830,Z1635,Z2444,Z3665⟩,⟨Z1031,Z1814,Z2689,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u108 Z1859 108),(R u120 Z2795 120)⟩,⟨⟨(R Z298 u69 69),Z4106,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u76 Z612 76),Z1536,Z2344,Z3321⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),(R Z2566 u178 178),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1898 101),Z2849⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1330,Z2124,(R u57 Z3118 57)⟩,⟨Z690,Z1557,Z2377,Z3500⟩,⟨Z946,Z1754,(R (R Z2616 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R u120 Z2910 120)⟩,⟨⟨(R u76 Z486 76),Z4148,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u76 Z1432 76),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3207⟩,⟨(R u15 Z786 15),(R (R Z1605 u79 79) u91 91),(R u15 Z2400 15),Z3632⟩,⟨Z1001,Z1785,(R u60 Z2661 60),Z3952⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4085,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1219,(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u85 Z1493 85),(R u37 Z2278 37),Z3261⟩,⟨(R u21 (R u1 Z849 1) 21),Z1641,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z1038,Z1821,(R u37 (R u21 Z2710 21) 37),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u37 Z1878 37),Z2804⟩,⟨⟨Z336,(R Z4112 u62 62),Z336,Z336⟩,Z1305,Z2064,(R u121 Z2977 121)⟩,⟨(R Z643 u5 5),Z1540,Z2358,Z3327⟩,⟨Z923,Z1712,Z2588,Z3870⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨(R Z429 u137 137),Z4132,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1336,(R (R Z2141 u44 44) u170 170),(R u121 Z3137 121)⟩,⟨Z720,(R u15 Z1561 15),Z2383,Z3519⟩,⟨Z968,Z1760,Z2641,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),Z1958,(R u57 Z2917 57)⟩,⟨⟨(R u76 Z496 76),(R Z4158 u62 62),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1447,Z2222,Z3211⟩,⟨Z793,Z1620,Z2414,Z3641⟩,⟨(R (R Z1014 u28 28) u148 148),Z1797,(R u120 Z2674 120),Z3956⟩⟩,⟨⟨⟨Z177,Z4090,Z177,Z177⟩,(R u120 Z1224 120),Z2009,(R u121 Z2937 121)⟩,⟨(R u76 Z542 76),Z1506,(R u37 Z2290 37),Z3293⟩,⟨(R u85 (R u65 Z875 65) 85),Z1648,Z2485,Z3749⟩,⟨(R u21 Z1045 21),(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1061 85),(R (R Z1844 u44 44) u164 164),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u76 Z185 76),(R Z4099 u62 62),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1235,(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨(R u108 (R u76 Z601 76) 108),(R Z1524 u62 62),Z2325,(R u120 Z3304 120)⟩,⟨Z898,Z1657,Z2537,Z3813⟩⟩,⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1889 101),(R Z2830 u56 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4117,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1314 u28 28) u154 154),(R u121 Z2093 121),(R u121 Z2982 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1545,Z2367,Z3412⟩,⟨Z930,Z1728,Z2593,Z3900⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u21 Z1142 21),(R u37 Z1913 37),(R u120 Z2895 120)⟩,⟨⟨Z469,(R Z4139 u62 62),Z469,Z469⟩,(R u27 Z1355 27),Z2161,Z3155⟩,⟨(R u15 Z734 15),(R u15 Z1569 15),(R u15 Z2389 15),Z3545⟩,⟨(R Z988 u91 91),Z1770,Z2646,Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z502,(R u21 Z1462 21),(R u108 (R u76 Z2256 76) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z820 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3651⟩,⟨Z1026,Z1811,Z2683,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1066 85),(R u108 Z1855 108),(R u120 Z2792 120)⟩,⟨⟨Z288,Z4103,Z288,Z288⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2049 120),Z2946⟩,⟨(R u108 (R u76 Z609 76) 108),Z1530,Z2336,Z3317⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),(R Z2562 u178 178),Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨⟨Z403,Z4123,Z403,Z403⟩,Z1325,(R u121 Z2109 121),(R (R Z3050 u91 91) u124 124)⟩,⟨Z683,Z1550,Z2372,Z3491⟩,⟨(R u27 Z941 27),Z1735,Z2610,Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u101 Z1935 101),(R u120 Z2907 120)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u15 Z780 15),Z1583,(R u15 Z2395 15),Z3602⟩,⟨Z993,Z1774,Z2651,Z3949⟩⟩,⟨⟨⟨Z151,Z4082,Z151,Z151⟩,Z1216,(R u101 Z1987 101),(R u121 Z2930 121)⟩,⟨Z512,(R u85 Z1484 85),(R u108 (R u76 Z2267 76) 108),Z3258⟩,⟨(R u21 (R u1 Z836 1) 21),Z1637,Z2450,Z3666⟩,⟨Z1033,Z1815,(R u120 Z2692 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1867,Z2796⟩,⟨⟨Z300,Z4107,Z300,Z300⟩,(R u121 Z1280 121),(R u120 Z2056 120),(R u57 Z2954 57)⟩,⟨Z618,Z1537,Z2347,Z3322⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R Z2567 u178 178),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u1 Z414 1),Z4127,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1331,Z2135,(R u57 Z3124 57)⟩,⟨Z699,(R u27 Z1558 27),Z2379,Z3505⟩,⟨(R u27 Z954 27),Z1755,(R (R Z2618 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R u101 Z1939 101),(R u120 Z2911 120)⟩,⟨⟨(R u76 Z488 76),Z4149,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u76 Z1434 76),(R u108 Z2198 108),Z3208⟩,⟨(R u15 Z787 15),Z1606,(R u15 Z2401 15),Z3635⟩,⟨Z1002,Z1787,(R u60 Z2662 60),Z3953⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4086,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨(R u15 Z530 15),Z1500,(R u37 Z2281 37),Z3262⟩,⟨(R u85 (R u65 Z862 65) 85),Z1643,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z1039,Z1822,(R u37 (R u21 Z2716 21) 37),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2806⟩,⟨⟨Z345,Z4113,Z345,Z345⟩,(R (R Z1309 u28 28) u154 154),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨Z651,Z1541,Z2359,Z3328⟩,⟨Z924,Z1723,Z2589,Z3871⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,Z1337,(R Z2142 u170 170),(R u121 Z3138 121)⟩,⟨Z722,Z1562,Z2385,Z3521⟩,⟨Z969,Z1761,Z2642,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1180,(R u37 Z1959 37),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z497 76),(R Z4159 u62 62),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u21 Z1449 21),(R u108 Z2250 108),Z3231⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2416,Z3642⟩,⟨(R (R Z1015 u28 28) u148 148),Z1799,Z2676,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4091,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1226 120),Z2011,(R u121 Z2938 121)⟩,⟨(R u76 Z547 76),Z1511,(R Z2299 u173 173),Z3294⟩,⟨Z883,Z1653,Z2488,Z3756⟩,⟨(R u21 Z1050 21),(R (R Z1840 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),Z1845,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u76 Z187 76),(R Z4100 u62 62),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R Z1525 u62 62),Z2329,(R u120 Z3305 120)⟩,⟨Z899,Z1658,Z2541,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨Z363,Z4118,Z363,Z363⟩,Z1316,(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z671,Z1546,Z2369,Z3415⟩,⟨Z932,Z1729,Z2594,Z3901⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u21 Z1143 21),(R u101 Z1932 101),(R u120 Z2902 120)⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,(R u27 Z1358 27),Z2168,Z3188⟩,⟨(R (R u15 Z746 15) u143 143),(R u27 (R u15 Z1570 15) 27),Z2390,Z3546⟩,⟨Z989,Z1771,Z2647,Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u56 56),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨Z504,(R Z1470 u157 157),(R u108 (R u76 Z2258 76) 108),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z821 76),Z1633,Z2437,Z3661⟩,⟨Z1028,Z1812,(R u120 Z2685 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z1857,(R u120 Z2793 120)⟩,⟨⟨(R Z296 u69 69),Z4104,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),(R u120 Z2051 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u108 (R u76 Z610 76) 108),Z1532,Z2340,Z3318⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),(R Z2563 u178 178),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,Z1326,Z2112,Z3105⟩,⟨Z684,Z1553,Z2374,Z3495⟩,⟨(R u27 Z944 27),Z1750,Z2613,Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u120 Z2908 120)⟩,⟨⟨(R Z480 u12 12),(R Z4146 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u15 Z781 15),Z1588,(R u15 Z2398 15),Z3604⟩,⟨Z995,Z1775,(R u60 Z2655 60),Z3950⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,(R u120 Z1217 120),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u85 Z1487 85),(R (R u108 Z2270 108) u124 124),Z3259⟩,⟨(R u21 (R u1 Z842 1) 21),Z1639,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z1036,Z1818,(R Z2697 u124 124),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u37 Z1873 37),Z2797⟩,⟨⟨(R Z323 u5 5),Z4108,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1288,(R u120 Z2057 120),(R u57 Z2955 57)⟩,⟨(R u15 Z619 15),Z1538,(R Z2353 u62 62),Z3323⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),Z2580,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1334,(R (R Z2138 u44 44) u170 170),(R Z3129 u62 62)⟩,⟨Z713,(R u27 (R u15 Z1559 15) 27),Z2380,Z3506⟩,⟨(R u27 Z956 27),Z1756,(R (R Z2619 u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R u101 Z1940 101),(R u57 Z2915 57)⟩,⟨⟨Z491,(R Z4152 u62 62),Z491,Z491⟩,(R u76 Z1437 76),(R u108 Z2203 108),Z3209⟩,⟨Z791,Z1608,(R u15 Z2402 15),Z3637⟩,⟨(R (R Z1011 u28 28) u148 148),Z1788,Z2663,Z3954⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4087,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1222,(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1501,(R u37 Z2284 37),Z3263⟩,⟨(R u85 (R u65 Z868 65) 85),Z1646,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3743⟩,⟨Z1040,Z1824,(R u37 (R u21 Z2719 21) 37),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u37 Z1880 37),Z2823⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4114,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R (R Z1310 u28 28) u154 154),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨Z654,Z1542,Z2361,Z3351⟩,⟨Z925,Z1724,Z2590,Z3872⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,Z1338,(R (R Z2143 u44 44) u170 170),(R u121 Z3143 121)⟩,⟨Z723,(R u15 Z1563 15),(R u15 Z2386 15),Z3522⟩,⟨Z972,Z1762,Z2643,Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z498 76),Z4160,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1452 21),(R u108 Z2251 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z814 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2420,Z3644⟩,⟨Z1016,Z1801,Z2677,Z3960⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4092,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1227 120),Z2016,(R u121 Z2939 121)⟩,⟨(R (R Z564 u79 79) u91 91),Z1512,(R u101 Z2304 101),(R u120 Z3298 120)⟩,⟨Z894,Z1654,(R u57 Z2490 57),Z3773⟩,⟨(R u21 Z1053 21),(R Z1841 u164 164),(R u101 (R u85 Z2745 85) 101),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
