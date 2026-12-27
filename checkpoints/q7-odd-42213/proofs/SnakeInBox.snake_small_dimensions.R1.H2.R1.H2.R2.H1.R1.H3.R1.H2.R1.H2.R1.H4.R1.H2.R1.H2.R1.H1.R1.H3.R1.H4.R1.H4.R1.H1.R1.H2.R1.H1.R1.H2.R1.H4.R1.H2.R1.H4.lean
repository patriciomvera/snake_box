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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 216195324652584968) (lf 127007486189767) (lf 7047274537)) (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 7449747535) (lf 811091)) (node (lf 188435) (lf 34088216215574) (lf 14967038103) (lf 3187075)) (node (lf 10805813393) (lf 139650796044462) (lf 8523604055) (lf 3252619))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 44535120437257) (lf 1049465172316979368)) (node (node (lf 113261375783055) (lf 17046683755) (lf 113261375783055) (lf 113261375783055)) (lf 11215908654132681342992) (lf 53331750412361) (lf 1859795)) (node (lf 1319049) (lf 16845889723) (lf 4501428942933745877018) (lf 3227941)) (node (lf 1466531) (lf 106115557171377) (lf 53332488618016) (lf 139647641436176))) (node (node (node (lf 1543577607) (lf 13423370312) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 12175328519692063703106) (lf 15906480301)) (node (lf 1812127763) (lf 434227) (lf 8265082710607389065360) (lf 17114816731)) (node (lf 51129505521685) (lf 4094074909) (lf 6510321741) (lf 3350935)) (node (lf 125905692598437) (lf 1630403) (lf 468429893160960036) (lf 11274616867))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 7315497029) (lf 9372022478413690945710)) (node (lf 10537312403) (lf 103915996995749) (lf 51132995510293) (lf 69827176415294)) (node (lf 6375530511) (lf 4362592303) (lf 1008927826794610844) (lf 3293521)) (node (lf 6912598055) (lf 117111747289221) (lf 495453140528414790) (lf 15033172003)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 127007486173319) (lf 57731139051561)) (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 6375989263) (lf 2023669)) (node (lf 5838659591) (lf 12953526441) (lf 1761493) (lf 3293443)) (node (lf 123705863938193) (lf 35738221944865) (lf 140202833862863) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 468414498119122952) (lf 876643)) (node (lf 44532435656713) (lf 106114751783057) (lf 53331750363153) (lf 16443547861)) (node (lf 1269787) (lf 35738222026805) (lf 14967070875) (lf 3227943)) (node (lf 55528357437477) (lf 7121298999747529801888) (lf 6913040483) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1925325) (lf 69826438291503)) (node (lf 12013756563) (lf 417811) (lf 5704933395) (lf 8255283293)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 51132995575837) (lf 3342661)) (node (lf 99517413499013) (lf 46734412161093) (lf 9003074085041039229124) (lf 12885426211))) (node (node (node (lf 40134926016521) (lf 13422649416) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 14027432133) (lf 17248919761)) (node (lf 117110136283283) (lf 9002857885867424759972) (lf 414377900465750036) (lf 9445881521099734106334)) (node (lf 423372451980951566) (lf 69823350956079) (lf 6510338139) (lf 3162467)) (node (lf 127005338443943) (lf 8412670170696942895236) (lf 131407277777095) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 16040730831) (lf 2007219)) (node (lf 14429642887) (lf 8254890043) (lf 15101239497) (lf 3211529)) (node (lf 15101075617) (lf 35738154827808) (lf 1843297) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 14027399367) (lf 1925347)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 15101206735) (lf 17114783959)) (node (lf 120407060603027) (lf 4094124061) (lf 53332555817045) (lf 3244331)) (node (lf 29140078338053) (lf 9445602264933327044768) (lf 59930162520133) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1794243) (lf 16040911055)) (node (lf 46731190509587) (lf 1482805) (lf 14430150867) (lf 8188166204)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 121510733455517) (lf 3342663)) (node (lf 8412490009117514285188) (lf 55530236715013) (lf 9003074083391570215076) (lf 1335363))) (node (node (node (lf 11342520455) (lf 123159530176596) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 15906480325) (lf 1153052362330144944)) (node (lf 12147925125) (lf 9002857885867424645268) (lf 1761367) (lf 9445881518900173848766)) (node (lf 6509830173) (lf 8523341883) (lf 69825498701903) (lf 3342697)) (node (lf 1035923583015338118) (lf 56630687899719) (lf 9076843046387410583718) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 57729259987013) (lf 15638241481)) (node (node (lf 5301985295) (lf 139653278580836) (lf 5301985295) (lf 5301985295)) (lf 26941055115281) (lf 14966972559) (lf 2023603)) (node (lf 1515671) (lf 12819341499) (lf 123159665344712) (lf 3326229)) (node (lf 417827) (lf 106115691389105) (lf 53332555735073) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 8560226109437932765320) (lf 7315693613)) (node (lf 1204243) (lf 11879653521) (lf 14027432081) (lf 1007707)) (node (lf 119859250946194) (lf 4362575917) (lf 6241869853) (lf 3244337)) (node (lf 88255274378863047984037892) (lf 581699) (lf 59930430971941) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5436448837) (lf 16040714415)) (node (lf 46732801187861) (lf 32988906012708) (lf 14430134419) (lf 2089087)) (node (lf 6375612439) (lf 1564735) (lf 1008927827197329612) (lf 3293515)) (node (lf 56628003282983) (lf 125907840344261) (lf 61029808365639) (lf 14227767331))) (node (node (node (lf 110510650499205) (lf 15772319828) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 15906480269) (lf 1153051262549885104)) (node (lf 117110136348821) (lf 4161159206) (lf 47834259308566) (lf 141304358772929)) (node (lf 35736342732817) (lf 8523341871) (lf 6376087639) (lf 3211631)) (node (lf 57727112241189) (lf 56630687883271) (lf 7047274597) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 116559507521576) (lf 155655) (lf 155655)) (lf 468400752277372964) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 13490266249) (lf 14362173526) (lf 13490266249) (lf 13490266249)) (lf 12819226791) (lf 6375989319) (lf 811059)) (node (lf 5838659603) (lf 106115288703145) (lf 14430036119) (lf 3195139)) (node (lf 12953329821) (lf 1581121) (lf 8523604047) (lf 3187075))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 468418346611163204) (lf 1925227)) (node (node (lf 113261375774854) (lf 17047576702) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 53331750412305) (lf 1859763)) (node (lf 1515681) (lf 12550824091) (lf 14967087323) (lf 3309861)) (node (lf 1859747) (lf 106115557105825) (lf 15101305041) (lf 10469269532))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 1695949) (lf 1067481769849749676)) (node (lf 3422740499) (lf 3959857203) (lf 1728595) (lf 17114816699)) (node (lf 33537050976269) (lf 4094009373) (lf 53332555702301) (lf 3178821)) (node (lf 99517145063557) (lf 1728707) (lf 486445941139210276) (lf 11275624488))) (node (node (node (lf 40134925950983) (lf 123158724870216) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 5167947789) (lf 16040960209)) (node (lf 12147925139) (lf 99517816152213) (lf 50583239802948) (lf 69826371108926)) (node (lf 6375858199) (lf 532543) (lf 1826911) (lf 3227987)) (node (lf 6912532487) (lf 125908377182341) (lf 495453140528414758) (lf 15033720928)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 127008023044231) (lf 7047028777)) (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 4058707078566841466894) (lf 2056437)) (node (lf 712727) (lf 105565532881064) (lf 15101255881) (lf 3326211)) (node (lf 123708011454621) (lf 35738289143856) (lf 140202699612375) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (lf 876589) (lf 468418346611163144) (lf 1007723)) (node (lf 44533509398537) (lf 12953460911) (lf 12396576851988690042896) (lf 16443547829)) (node (lf 3959660571) (lf 4362575931) (lf 16846119067) (lf 3309863)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 106993846205060452603936802) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1695939) (lf 13503516619794991923246)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 6107619411) (lf 8255152189)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 6241820701) (lf 3211591)) (node (lf 125906229502117) (lf 55530505183301) (lf 9003074085041039229092) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 15772221512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 14832771277) (lf 17248886961)) (node (lf 10537312389) (lf 9002857885867424759956) (lf 50583239688212) (lf 9445881521099734106302)) (node (lf 1318945) (lf 8523358271) (lf 53332690001999) (lf 3228003)) (node (lf 127004935774343) (lf 1630279) (lf 9076870068535266394310) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 8486466154191170060422) (lf 128108608659625)) (node (node (lf 918828892453732493) (lf 126459138850916) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189333009) (lf 14966972615) (lf 2056439)) (node (lf 117657878806662) (lf 4228341787) (lf 1843413) (lf 3326217)) (node (lf 1335331) (lf 106115691421873) (lf 53332690051153) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 15638012103) (lf 2056427)) (node (lf 7674638256168252850316) (lf 12953460909) (lf 14027448465) (lf 16577781975)) (node (lf 120409073885339) (lf 35738221977645) (lf 6510321755) (lf 3309867)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 59930162520101) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 15436636262) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 1925339) (lf 16040911023)) (node (lf 46732801122323) (lf 33538661834773) (lf 14698586323) (lf 8188035132)) (node (lf 2214813719) (lf 103915996946589) (lf 123709890928797) (lf 3162443)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 9003074085041038983332) (lf 1597603))) (node (node (node (lf 13490004103) (lf 125358553464916) (lf 13490004103) (lf 13490004103)) (lf 3154436111) (lf 13758931085) (lf 1071986469257216176)) (node (lf 14295408773) (lf 4228276247) (lf 52232641372183) (lf 9408965512754617893054)) (node (lf 4362346513) (lf 516143) (lf 6510338127) (lf 3178861)) (node (lf 1384489) (lf 47833655336967) (lf 9076870068535266164902) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 40136939708425) (lf 15638241449)) (node (node (lf 113809185431687) (lf 15435915366) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 16040714383) (lf 2056419)) (node (lf 1319061) (lf 12685107355) (lf 1794139) (lf 3293467)) (node (lf 811043) (lf 141300197744825) (lf 53332622934096) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 12885778496) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 647245) (lf 13429720636300764741676)) (node (lf 1543675923) (lf 12953460881) (lf 15101206729) (lf 1007675)) (node (lf 1286173) (lf 4362575901) (lf 53332555767885) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 680003) (lf 59930162274341) (lf 10469859356))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6241787981) (lf 140203773452495)) (node (lf 46732801122309) (lf 32988906012692) (lf 14698569875) (lf 69827243532351)) (node (lf 6375858209) (lf 4362592315) (lf 1008927827197329564) (lf 3342667)) (node (lf 2751782919) (lf 125908377215173) (lf 61029808365607) (lf 14228414548))) (node (node (node (lf 11342520453) (lf 139652204838996) (lf 11342520453) (lf 11342520453)) (lf 4058562945784431820814) (lf 1695823) (lf 1007715)) (node (lf 117110136283269) (lf 4161159190) (lf 51682885550102) (lf 17248821441)) (node (lf 53328528777233) (lf 140200686117051) (lf 8523604059) (lf 3244399)) (node (lf 26940786663433) (lf 98530627489893313900199942) (lf 57731273498697) (lf 105564391079976))))) (node (node (node (node (node (lf 286727) (lf 117659019165736) (lf 286727) (lf 286727)) (lf 468396903785332744) (lf 127007083520135) (lf 7047258185)) (node (node (lf 7379454313395251101828) (lf 15772336214) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 7449731143) (lf 679987)) (node (lf 5838659603) (lf 12953526453) (lf 9076798001593970114710) (lf 3227907)) (node (lf 15100813469) (lf 35738356260897) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 360328107062231048) (lf 893035)) (node (lf 1187857) (lf 97318524493969) (lf 53331750395977) (lf 1728691)) (node (lf 1515657) (lf 16845856923) (lf 16846135515) (lf 3326245)) (node (lf 1351717) (lf 141300197728433) (lf 9445746397716005126304) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 1679555) (lf 1957999)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 5839167571) (lf 16846119099)) (node (lf 3394471143134332141580) (lf 95507501207548606221221916) (lf 6510321693) (lf 3227973)) (node (lf 125906229469349) (lf 1859779) (lf 130307766132901) (lf 12080021539))) (node (node (node (lf 22541129293829) (lf 125357748158536) (lf 22541129293829) (lf 22541129293829)) (lf 15906218125) (lf 7315628109) (lf 16040960177)) (node (lf 14295408787) (lf 134702322458773) (lf 50583239802900) (lf 141304358756543)) (node (lf 6375858191) (lf 8523358271) (lf 53332690034775) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 468430992672604198) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 8486466157489772093634) (lf 13282128667113555558440)) (node (node (lf 112711552868493) (lf 15033262176) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 14027448519) (lf 2007267)) (node (lf 5838659591) (lf 4228358203) (lf 1843415) (lf 3350935)) (node (lf 12953329809) (lf 35738289143840) (lf 140202699579599) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 385059) (lf 468418346611146760) (lf 1941739)) (node (lf 2951623176328392572936) (lf 106114751766697) (lf 12396644407632502292496) (lf 16443416757)) (node (lf 10404369013426366930962) (lf 33539064504349) (lf 9224371956933029675162) (lf 3162411)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 15504023779) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 1794255) (lf 13503584176538449985582)) (node (lf 1220629) (lf 12148170899) (lf 5839151123) (lf 7315628093)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 125906229436549) (lf 55531042054213) (lf 8707908163813707907236) (lf 548899))) (node (node (node (lf 9740205138888510980100) (lf 139651399532616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 15906513101) (lf 15638077617)) (node (lf 12147990677) (lf 9002839869819446395028) (lf 14832804037) (lf 9445881521099733975230)) (node (lf 2214830097) (lf 516155) (lf 69825498701911) (lf 3309923)) (node (lf 127005338427527) (lf 47834058006599) (lf 9076870068535266394278) (lf 876579)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 1646665) (lf 15638257865)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 16040714439) (lf 2023651)) (node (lf 1319063) (lf 8254906427) (lf 1745097) (lf 3178773)) (node (lf 303139) (lf 106115691421857) (lf 53332690051105) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 14027399365) (lf 1941613)) (node (lf 7674638256168252850312) (lf 106114751733905) (lf 14027432137) (lf 2056315)) (node (lf 102265051635858) (lf 35738221977629) (lf 6241869909) (lf 3326251)) (node (lf 55528894275589) (lf 1597507) (lf 55531981545509) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 1053962173398220994) (lf 17114718415)) (node (lf 29139004465157) (lf 29140480991253) (lf 14295916691) (lf 67077457805372)) (node (lf 4228128795) (lf 864795044787683500) (lf 123709890863261) (lf 3195211)) (node (lf 1368103) (lf 55531042021381) (lf 1892455) (lf 13422362659))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 15906611405) (lf 1153052362329948336)) (node (lf 14295670933) (lf 3422871575) (lf 51682885648454) (lf 17249067233)) (node (lf 6509830161) (lf 8523341871) (lf 8523620447) (lf 3309933)) (node (lf 26940786663461) (lf 56629748359175) (lf 9076870067985174806694) (lf 17046683683)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 113811198697607) (lf 15772467302) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 8781650092566125265038) (lf 2056403)) (node (lf 1220745) (lf 12819325107) (lf 6376104027) (lf 3178789)) (node (lf 1351843) (lf 106115691323553) (lf 53332622934048) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 15772155968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 745549) (lf 15906676941)) (node (lf 3422724115) (lf 7084346957107568115856) (lf 14027399313) (lf 8523833435)) (node (lf 51129505521691) (lf 33538661785629) (lf 6510321749) (lf 3178813)) (node (lf 99517413531813) (lf 811075) (lf 486445941139456068) (lf 15771861020))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 7315529805) (lf 140203773452463)) (node (lf 10182836931262867980292) (lf 29140413874196) (lf 1744981) (lf 69827176546398)) (node (lf 4228079639) (lf 4362592315) (lf 1008927827197264028) (lf 3178833)) (node (lf 6912548903) (lf 125907571875973) (lf 56631493189671) (lf 14362001443))) (node (node (node (lf 11342585993) (lf 123159664394326) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 5436465223) (lf 1007699)) (node (lf 7822230220957683957892) (lf 3355754518) (lf 14430134471) (lf 141304291655872)) (node (lf 53330676293661) (lf 140200686117039) (lf 69825364418639) (lf 3309935)) (node (lf 57727649128487) (lf 98531217785703672605851654) (lf 57731273498665) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372936) (lf 127008023109831) (lf 7047258153)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 7449862223) (lf 67076786634802)) (node (lf 188423) (lf 12416622761) (lf 14430150857) (lf 3252619)) (node (lf 106113677893777) (lf 35738356162593) (lf 140202833862871) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 3837283095438648967176) (lf 909419)) (node (lf 26940249612297) (lf 11879702697) (lf 53331750395921) (lf 9224480056518695862450)) (node (lf 828750302433935496) (lf 1548349) (lf 14832853147) (lf 3211559)) (node (lf 29140078370853) (lf 141300197728417) (lf 1859683) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 1794253) (lf 69826438291535)) (node (lf 10403111059) (lf 483379) (lf 6107603027) (lf 1144052309766652090)) (node (lf 121508719730843) (lf 106115557187765) (lf 6241820749) (lf 3293509)) (node (lf 125905424130181) (lf 1613893) (lf 130307497435301) (lf 12080930868))) (node (node (node (lf 40134925950981) (lf 126457259802696) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 7315496973) (lf 17248936169)) (node (lf 99516339626131) (lf 6936804533563976614036) (lf 46734747664404) (lf 140203773386943)) (node (lf 423372451980984334) (lf 4362592303) (lf 69825498701915) (lf 3318163)) (node (lf 96218610196615) (lf 8412634141899923931268) (lf 495453140528185382) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 7896134315035445444742) (lf 15638257893)) (node (node (lf 112711552966797) (lf 15772418144) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 14966989007) (lf 2007251)) (node (lf 14429642899) (lf 4094124083) (lf 1761481) (lf 3178761)) (node (lf 15100813457) (lf 35738289045536) (lf 1008928926708973774) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 114912455614661) (lf 1958123)) (node (lf 2951695242168969052172) (lf 11879686313) (lf 14027448521) (lf 17114783975)) (node (lf 102814874558611) (lf 4094124085) (lf 1810525) (lf 3195179)) (node (lf 55528088969221) (lf 9445602264933595480224) (lf 1876069) (lf 109961632350236))) (node (node (node (lf 11208302727) (lf 15301640259) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 1925327) (lf 17114718439)) (node (lf 29139004465171) (lf 12550824083) (lf 102157552558725185994768402) (lf 8188166236)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 123709890977949) (lf 3293511)) (node (lf 6641602578041397330052) (lf 46734143692805) (lf 9003056068993060733092) (lf 1597475))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 14832738501) (lf 1153052362330144976)) (node (lf 14295474325) (lf 9002857884217955877012) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (lf 4362346525) (lf 8523341883) (lf 6510338135) (lf 3342691)) (node (lf 783718705347707014) (lf 56630151028807) (lf 8781695141208057757862) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 44535120453701) (lf 15638257833)) (node (node (lf 5301739535) (lf 15772450916) (lf 5301739535) (lf 5301739535)) (lf 35737416605737) (lf 13893165199) (lf 2023635)) (node (lf 1237129) (lf 4501284810151336230938) (lf 1843401) (lf 3227925)) (node (lf 319523) (lf 141300197744829) (lf 53332689952801) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 15638077641) (lf 7315693645)) (node (lf 7674638256168252833928) (lf 12953460905) (lf 15101206733) (lf 1040507)) (node (lf 119859250954395) (lf 4362575925) (lf 51133398294557) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 565315) (lf 59930430971973) (lf 125354795368476))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 1679437) (lf 17114718383)) (node (lf 46731190509573) (lf 33538661720085) (lf 14698602707) (lf 7248511036)) (node (lf 4228128791) (lf 864795044787617948) (lf 121510330736797) (lf 3244363)) (node (lf 3154452519) (lf 97926681079912863791333380) (lf 57731273252903) (lf 13423108168))) (node (node (node (lf 92918464454789) (lf 14227955796) (lf 92918464454789) (lf 92918464454789)) (lf 4228243471) (lf 14832738445) (lf 1153052362061512880)) (node (lf 99516339626117) (lf 4228177943) (lf 51682885648406) (lf 17249067201)) (node (lf 6510092321) (lf 1040447) (lf 69825364451415) (lf 3342701)) (node (lf 22542605918217) (lf 56630687948871) (lf 1908841) (lf 17046986878)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 57729796874309) (lf 15638012073)) (node (node (lf 95667176464518) (lf 139653412798566) (lf 95667176464518) (lf 95667176464518)) (lf 11215841098488869093392) (lf 1712209) (lf 2056371)) (node (lf 1515669) (lf 12819325083) (lf 6376087635) (lf 3195173)) (node (lf 1368227) (lf 141300197744817) (lf 53332622835744) (lf 15771762704))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 745551) (lf 15906676909)) (node (lf 5570207763) (lf 1466419) (lf 15101206673) (lf 8523833403)) (node (lf 33537319477269) (lf 4094074925) (lf 53332555767837) (lf 3244349)) (node (lf 95119098552453) (lf 1614019) (lf 486445941139456036) (lf 139648446742556))) (node (node (node (lf 7305658333200028598407) (lf 116561655005256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 6241755205) (lf 140203773255855)) (node (lf 10182981046450943836164) (lf 32988905898004) (lf 51132995624981) (lf 69827176546366)) (node (lf 6375858203) (lf 69823350956091) (lf 995415378645057692) (lf 3211601)) (node (lf 56627600613383) (lf 125908377247941) (lf 61029808136231) (lf 14362632278))) (node (node (node (lf 13490069641) (lf 125358687682646) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 6376005711) (lf 1007667)) (node (lf 1237015) (lf 4161060886) (lf 14967038151) (lf 3162371)) (node (lf 53330676293649) (lf 105565935583406) (lf 6376054863) (lf 3342703)) (node (lf 26940786647049) (lf 98531217821735768159698950) (lf 7047274569) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc452c3630719 0x22a61f884f4914f 0x22ae1fb856b09e9 0xb9e173869105e1) (w 0xddc178c6b70dc1 0x22b626284f68d23 0x22be367867d09c5 0xdee1bd837d0485)) (q (w 0x22c61a7830505d5 0x22ce2f2868305f9 0x1a4245ac3f109f5 0x1a342e948b78aea) (w 0x1a7437445cd8b9a 0x19fc17d45d38d2e 0x13da45dc6e11173 0xb0417d48bd8d0a))) (q (q (w 0x1392460c10b117f 0x1adc36948c3898a 0x231e08584f8918b 0xc143fd48c9898a) (w 0x16a42f048cb860e 0x206428a881a919b 0x23463c28754919f 0x234e4018513100d)) (q (w 0x2356431851510e1 0x235e28b851310bd 0x143c43e48d591aa 0x145c43048d990c6) (w 0x236646c850d11b7 0x20c246ec6810b81 0x1b7246fc82f0a2a 0xb0416e48e18d6e)))) (q (q (q (w 0x20bc28b883491c7 0x21b428b889091cb 0x23a635b86de91cf 0x6f40e288970485) (w 0xd9437048eb833a 0x23be2fc888891db 0x23c63d480f50f61 0x90a479c69905d5)) (q (w 0xdec43d48f5855a 0xbe247bc7db10f2 0xeca139c27704e6 0xd641c74277856e) (w 0x1ebc28b87b491f3 0x217c07a881891f7 0x23fe0ea82f891fb 0x232c40983090ff1))) (q (q (w 0x20a407a887a9203 0x1ccc3b387589207 0x90a482c2330882 0xbaa483c62f0cae) (w 0x242e0748909859a 0x1cd2486c2b70755 0x139a39ac2330e1a 0x1a0c2e0490f898a)) (q (w 0x2014183881c9223 0x3b4077881a9227 0x94c12148f191e2 0x245e1b2838e922b) (w 0x246640f81911025 0x246e43881911061 0x247643e81911065 0x170248fc2b7044d))))) (q (q (q (q (w 0x60c41a49218b52 0x67c1114923830a 0x1af43704925833a 0x24a634284e6924f) (w 0x14b2399c7330465 0x89a098c4db0262 0x892495c2ad037a 0x24be30f892d856e)) (q (w 0x24c6203840110c1 0x24ce2a283410da5 0xbe249ac3630715 0x9f41d4493786ca) (w 0xf6c2e749398506 0x1b1636286a69277 0x1de249ec34105b1 0x192c468c44111a2))) (q (q (w 0x25060d28202927f 0x250e49b867f11d9 0x1c124a2c177122d 0x1c39889478f02) (w 0x252e29784ee9293 0x110400389470ead 0x253616082d8928f 0xbaa4a7c7810ead)) (q (w 0xb0417c4951864e 0x1c2e386870a92a7 0x16f2386c2cd0195 0x24224aac4e30d02) (w 0x6b4101495781ce 0x256e26284f492b3 0x254a4aec6b70d9d 0x364272495f86ca)))) (q (q (q (w 0x1a1427149618a7e 0x20dc1e6882e92c7 0x259e19383ae92cb 0x19c4246864108a9) (w 0x19ba4b4c3c10cee 0x190c12cc67704b2 0x1b0c121496b8cde 0x25be1e684e292db)) (q (w 0x1b3a4b8c49f0b41 0x1c1400349738c6a 0x9f41d547058e0e 0x1a1427247078506) (w 0x11b4321497585ba 0x1b4a4bbc6710cee 0x135c3624979864e 0x20641e6882092f7))) (q (q (w 0x25fe19b86d292fb 0xfa24c0c4610d9d 0x33427549838076 0x261e0f48242930b) (w 0x26261ea83cf10c9 0x16824a4c9490465 0x19fc16d498b8952 0xea24bfc97f066e)) (q (w 0x1cc4119498d82d6 0x263e34182f88e63 0x2646272867d0d9d 0x11024c9c67b0b79) (w 0xd1c12147578eae 0xd4c1a58242932b 0x265e33e86d286a7 0x96c175499989c6)))))) (q (q (q (q (q (w 0x267633f86e09337 0x1a4cfc53b09c5 0xea237fc7010dfe 0x1672380c28f064e) (w 0x18cc4b649a18a7e 0x268e2b1859c92db 0x173a4d2c36305fd 0xb0417e49419282)) (q (w 0x26a61f185ce934f 0x1b4a4d5c68509f1 0x26be16d89ad8cfe 0x49a4d8c0cd09dd) (w 0x1f405a49b381fe 0xd0406c82da936b 0x26e61b18952936f 0x16724ddc0cd09c9))) (q (q (w 0xc8c35349bd82e2 0x1840934323864a 0xd043d5432581fe 0x270633e84f4937f) (w 0xd5a4cac34d1329 0xae44da49c384b6 0x27162c088ec936b 0x3644e3c54b1185)) (q (w 0x19dc23686709393 0x13e434085e09397 0xeb41548994939b 0x152c27249cf8762) (w 0x274e32e824293a3 0x27561e688dd09cd 0x275e1d9825305cd 0xd261a483510485)))) (q (q (q (w 0x1b4a4ecc5a90bc5 0xba24edc6b70a96 0x277611c82cb03a2 0x24124efc18b0765) (w 0x17924f0c6470c92 0x160434849e38d02 0x279e15583b093cb 0xbb417583191385)) (q (w 0x27a613e83b09387 0x27ae2d483f10bc9 0xb9a4f6c9e309f1 0x17aa4f7c02b005a) (w 0x278c27a49f18c8a 0x180443349e387e2 0x1640f749f38c16 0xfc427c49f58506))) (q (q (w 0x245613f891493ef 0x1baa4fcc0510be1 0x27ee35785f50d36 0x27f634686a305d1) (w 0x27fe34686a305d9 0x252500c6b30be9 0x1c2c0034a0388f2 0x281635785ec8e17)) (q (w 0x16b430786b30be1 0x2826034842c940f 0x282e35581cd05d9 0x276a506c6350ce9) (w 0x266c1764a0f864e 0x2c00481129337 0x284625f80b68017 0x2712509c5a90bc9))))) (q (q (q (q (w 0x25b437549c58d6e 0x13c02a80b0942b 0x27c61f589f08163 0x17aa50bc0d913a1) (w 0x195c4b64a198b5a 0x115250dc6f10dda 0x1a6c36085f510a6 0x1bb250ec6e90c66)) (q (w 0x253c3a24a1f86b2 0xeca4a7c3d70882 0x1bc2510c34d0566 0x742349c6ef0d26) (w 0x27d2377c03304ba 0x67437746f1833e 0x1b1e31986c68ddf 0x1032330c62f0cc1))) (q (q (w 0xf04208440d8782 0x103e1e0840e8823 0xf9a1f2c3bf07c9 0xefc1f443e7877e) (w 0x7be0cf81ee87d3 0x104a0f8c19f03e1 0x18b432144138782 0x7460ce81d08c87)) (q (w 0x74a0e7c19d039d 0xefc4c141d3833a 0x24560ce89149307 0x18ea458c0ed1161) (w 0x65c0f2463b8c4a 0x133e1dd84ce83cb 0xfea1ebc3b707ad 0xee41ff43fb8772)))) (q (q (q (w 0xff61dc83fc87ff 0x19320dbc195036d 0x189c325464d8c4e 0x16ae31485aa8c97) (w 0x6ea0dcc1950371 0xc0c49541bb832a 0x24ee354893a9257 0x27aa4d4c6a91351)) (q (w 0x42c4d249eb8bf6 0x25a611d8968934b 0x26f24eec23f13b9 0x189c4f049f58a8a) (w 0x1c26384800693c3 0x8ca003c703000d 0x1cbc11947038e5a 0x1cb63a984408467))) (q (q (w 0x1102397c7550881 0x1d6c22047538eb2 0x133e3b184ce8883 0x16aa3aac76b0b55) (w 0x1db42d547598ede 0x16ae3b485aa8eb7 0x1cb2381c7830e05 0x1e0c2d5472d8f06)) (q (w 0x1c7e3c2871e8b57 0x8ca003c785000d 0x1e1439742338f0a 0x1c5e3c087168e5f) (w 0x1ca2390c7810e41 0x1e043a247298f02 0x1d363c0874c8e8b 0x1d52267c781099d))))))) (q (q (q (q (q (q (w 0x1d9c38d47558f02 0x1d1e3b387468e37 0x1d823a7c7670e9d 0x1d9c38447618ece) (w 0x1d4e3b387528e13 0x1c4a392c7410e49 0x1d0438c47138e82 0x1cee3a0873a8e33)) (q (w 0x6a3a0c8590035 0xf0c00d444b8896 0xefe1df801a8787 0x6a3b1c7cf0035) (w 0xed400d476790ae 0xf061e0801a876b 0x6a1e2c3c50035 0x114400d4445888a))) (q (q (w 0x1da63ff801a88a3 0x6a3b5c8510035 0x211400d476d9082 0x1e06416801a8edf) (w 0x6a3c1c85d0035 0x214c00d47859092 0x1ffe426801a8f9f 0x6a40bc8170035)) (q (w 0x1eb400d47938f26 0x6600c84548037 0x11523d6c7d308a9 0x5422a400f801e) (w 0x11563f987ac802b 0x1d8a3a0c7f30e81 0x1fc43b347638326 0xed63e883b48ecf)))) (q (q (q (w 0x1d621e2c1a30789 0x66c3ad47598336 0x16ae0cd85aa8eb7 0x1da23aac19b0ea9) (w 0x1f9c3b547698f86 0x1db63eb876c8ed7 0x1e023b7c7db0edd 0x1fdc3c147818f96)) (q (w 0x1e163ef87848f07 0x1ffa3d6c7eb0f9d 0x1f1c40b47cf8fc6 0x1e2e3c587928fa7) (w 0x174200dc7a50035 0x23023c9c6d70c6a 0x6b42e147ff86c6 0x6b448882d8902f))) (q (q (w 0x182c3038864905b 0xb1416189489083 0x266c01681d0908b 0x42c17d484985da) (w 0xd5a428c363109b 0xbb42e582cb0c7e 0x71435589ff05ce 0x12dc33748538c36)) (q (w 0xddc46048578c7a 0x266c1ab82ea90b3 0xb6a42ec69f0d86 0xb3417649118582) (w 0xdac1c6499b838a 0x92c23089049447 0x28962df85c10c4a 0x289e40c83f11045))))) (q (q (q (q (w 0x28a630b864f0ce1 0x28ae2bf85790ea5 0x28b644c83cd10d9 0x2262517c1c305d9) (w 0x2172518c86d0c0a 0x1814410485d8d16 0x42c4564a339032 0x229a51bc581146b)) (q (w 0x6b416c4a398676 0x28f61e384ee9477 0xb2c51fc03705d1 0x1bbc0a849dd93ba) (w 0x19ec3674a4185ce 0x131c4a34a438b7e 0x6942e049478992 0x33434082e7148b))) (q (q (w 0xb6a523c4eb09c6 0x77c4a449299252 0x277417541d983b2 0xaa412141df8596) (w 0x15d42ce42b18562 0x29261ac83a893bb 0x249a525c37705f5 0x7744ec49278ace)) (q (w 0x293e2b4859c949b 0x29460cb81950405 0x17d2529c5310881 0x11842754a558806) (w 0x296616482fa94af 0x138a52dc531149d 0x94c0e84a5d8a62 0x297e1b1838e84a7)))) (q (q (q (w 0x1b8a530c1dd0bc9 0x29961bb8a638aea 0xbe2533c087016d 0x76c17e4a698cfe) (w 0x3c00a878294d7 0x1e405b4a6d9146 0x14bc2724079810e 0xdc61b886e094df)) (q (w 0x6540cd85bf0fc9 0x252e066894a94e3 0x29ce312862b0da1 0x1c0c39ec73d0689) (w 0x15cc2cf43118622 0x1b3c315831094eb 0x18ac36743118dae 0x29e6163868694ef))) (q (q (w 0x1b4a53dc367071d 0x29fe1988a7d8d76 0x1b7a540c6b10de5 0x138a541c26d04de) (w 0x1b8a542c3bb076e 0xbe2543c26d04de 0x2a0a544c4e50d0a 0x29a6136826b14d2)) (q (w 0xa8615087030e6d 0x1d72545c0270b85 0x2a3e2558a8d8e5a 0x286a548c6290b7d) (w 0x1a0c2f24a93869a 0x9b413582fe952b 0x2a6613682f8952f 0x81253bc62514ed)))))) (q (q (q (q (q (w 0x1b5a54dc197032a 0xf4c4aa4a9d8492 0xcac53e4a9f8c6e 0x2a8e02485e49543) (w 0x2a96137826b13b1 0x1782553c5a90b7d 0x2a8a554c483090e 0x193c33b4aa3808e)) (q (w 0x2ab62d485bc9557 0x170a545c1af1515 0x1b72557c45f08ca 0x1b72558c62b0c4e) (w 0x1afc3704ab38cf6 0x193c3494ab586be 0x2ae620185ea956f 0x2a8a55dc64f0c2a))) (q (q (w 0x12f421c4abd8b52 0x2b0631c85c2957f 0xe32548c6251521 0x16cc3434ac386be) (w 0x264c36845b38d92 0x264e01d83be8d93 0xe32562c6cd0b85 0x10b2563c32b06ba)) (q (w 0x137c3434ac98952 0x2b3601282049597 0x3c00c80150ed5 0x2a761258a9c959f) (w 0xbc2568c64f0de5 0x7541034ad38aea 0x1ac432785f295ab 0x134407c84ee95af)))) (q (q (q (w 0x2b6e1ac86e095b3 0x16724c9c19d1325 0x11744aa4add82c6 0x1ad4379495588b2) (w 0x189431485bc95bf 0x116422e88ae95c3 0x2b962a289dc95c7 0x2b9e3a987750c75)) (q (w 0x1dfc3254ae984a2 0x2bb631a867895d7 0x1b4a577c53d0b39 0x193c2f64af18d72) (w 0xcac5614af38c2a 0xa4414b87329587 0x2bde1b4838e95eb 0x6400780150f09))) (q (q (w 0x1a842f54af9910a 0x1854201864f0a0a 0x2bf634d86f295f7 0x2b5c57d85eb0de2) (w 0x1bc620186b30c9e 0x138a55acab51209 0xdec50d4ad7898e 0xdec50a4aff8dee)) (q (w 0x285637b82b30556 0x812580c3d10851 0x1df43254b0383ba 0x1bc630a86f08efb) (w 0x17f452684850bc9 0x272a582c1dd0b52 0x2854583c6150c9e 0x1672584c6f70c9e))))) (q (q (q (q (w 0x159c3a94b0b8a8a 0x131c52e4b0d8ae2 0x228c00c8a6c94bb 0x2c3e24a86f294db) (w 0x2c4615982ab0485 0x2c4e31986e91145 0x2c560d0819d05d1 0x1e5a589c62f1625)) (q (w 0x1a7c1764b178952 0x2c6e0c383b29633 0x2c7607f83eb0a09 0x2c7e52383271331) (w 0x2c8607c80fb0035 0x1e7a591c34f05cd 0xd3c58a4b258576 0x1ae43674b278f4a))) (q (q (w 0x2cae19c83909653 0x7ba590c0e91641 0x2cb62f885eb050a 0x80a51fca3f05d5) (w 0x19544b54b2f83ba 0x2cce04581509663 0xbaa59ac6570dd5 0x167a07cc0f906a6)) (q (w 0x6da59bc4230906 0x128459b4b398e4a 0x25e635a8978966f 0xbf253dc29514f5) (w 0xe3a59dc1970332 0x18dc2de4aa5954a 0x11c41f34b3d8796 0x29d62508a74967f)))) (q (q (q (w 0xfea554caa90b3d 0x1d1c3ba4b418096 0x9c5a1c63b07ae 0x22ba5a2c4e504a2) (w 0x8825a3c63707a6 0x78417c4b4983e2 0x78c17e4b4b86c2 0x120423e85e0969b)) (q (w 0x108a554caa9169f 0x1de43264b5187d6 0x2a961b38aa496a7 0x2d5630b864f0ce5) (w 0x6da5abc6350dad 0x70c1134b59849e 0x193c30a85ea96b7 0x2aee3588aba96bb))) (q (q (w 0x16725afc3370da1 0x111c2ad4b618ade 0x1dcc31d455b8ac2 0x2d8e03f88008ac3) (w 0x1be41bd834d13ad 0x2d962b184f493af 0x285258fc3cd163d 0x10a25b3c6af0c9e)) (q (w 0x18d42e64b69879a 0x27e602789f896d7 0x13da5b6c63d0cf1 0x3fc27b4b6f8ade) (w 0x28841bd83ac96e3 0x2dd62b788ac96e7 0x2d5a5bbc6ab05d5 0x1a8c17385cb064e)))))))) (q (q (q (q (q (q (q (w 0x2de63558a0b039a 0x2dee40085ff1015 0x26825bcc0f116f1 0xfc42114b7d8aea) (w 0x1bfc3a183d696ff 0x2e0e2b7859a9703 0x172a5c2c6ad05d5 0x172a5c3c63f0396)) (q (w 0x181458f4b898b5a 0x1c6638c8440963f 0xf342e04b8b8942 0x2e3e1e684ea971b) (w 0x2e4619c8a9d0721 0x147e28e851f09c9 0x2e4e0cb819905f1 0x245213bc30304ed))) (q (q (w 0x2e561d983ad063e 0x1a1a542c53d1509 0x195c3494b978582 0x142446388469733) (w 0xeec1dc8a851086 0x2e762b789bc9737 0xee44644b9f8a8a 0x143428988471086)) (q (w 0x2e8619388a49193 0x231e1dd83b9118d 0x22fa5d1c4bf0b49 0x212a5d2c0ff06c6) (w 0x17aa464c8c91736 0x1abc32d8b9b8802 0xc1c0e282e6974f 0x1abc32786e89753)))) (q (q (q (w 0x2eb619b88a69757 0x17b255cc6b31571 0x16243494baf8416 0xb6a5d9c6551763) (w 0x266a5dac0d9066a 0x16b45964bb78d56 0xb9a596c6b30806 0xc0c1734b95972a)) (q (w 0xd6417d4bb9838a 0x2ef603e81269777 0xe3a5dfc1770b39 0x1adc4764bc1853a) (w 0x2f160c585a49787 0xd8c5e3c177071d 0x2f2e1f285ce9793 0x2f0a5e6c3db0b91))) (q (q (w 0xc241124bcf8ada 0x63405a4bd180e2 0xb3426c80ca97a7 0xec25eac10f01c6) (w 0x19d25ebc21f0506 0x16b42e74bd984fe 0x2f761b2838a97b7 0x2f7e2c286c10a59)) (q (w 0x123e24784910d25 0x124635984030be5 0xb045f0c36505f5 0x2f9619b82d897c7) (w 0x1732257c4af0ced 0x7cc3104be7834a 0x2fae0be838c97d3 0x52a5f6c6550ced))))) (q (q (q (q (w 0x138a5f7c18301da 0x5dc1c64bf18a7a 0x2fd61ac838a97e7 0x16925fbc63f0b99) (w 0x1ab41764bf9893e 0x1aac1764bfb81ea 0x71407182ec97fb 0x161c3744bff8d56)) (q (w 0x97612e81ce9803 0x2cc2601c3370719 0x2cc637a84430962 0x1dba602c8bd05f9) (w 0x21e400a800f0032 0x38c078876e980f 0x384075876e9813 0xd6c05d89489817))) (q (q (w 0x303617c8b4b05fa 0x303e0e282cb05d1 0x89247ac2a311e9 0x13e2608c1e9054e) (w 0x1abc2f54c13898a 0x17bc359840e982b 0x14742204c178bda 0x1abc2f94c1988ca)) (q (w 0xdd44824c1b8c9e 0xec0e74c1d86de 0x34c06d870a983f 0x308e29e89989843) (w 0x3a626a80e90e19 0x3062386c8bd05f5 0xb6c36880250e16 0x87260cc2d90da6)))) (q (q (q (w 0xb6a015c0370056 0x1adc4994845908a 0x309e19f86d2984b 0x30a625481750b3d) (w 0x30ae093807f0a31 0x1c840868a6b0371 0x30b639987310e12 0xcfc16c824f0dad)) (q (w 0xbf402584f8985f 0x11f41fe4c31821a 0x1ec4cd87629867 0x1de4325499b80e2) (w 0x30de26289f6986b 0x1f5261cc3eb09f5 0x3ec5174c3b8a1e 0x5bc1c640fb8d5a))) (q (q (w 0x5f45854a2f8676 0x66c0ca8b8c987b 0x38c0788762987f 0x310619d838c8ec7) (w 0x26f23bdc74d0ef5 0x15d44de4c438a7e 0x2aea623c53f188b 0x2cb43f24c498b5a)) (q (w 0x180430387d50fd2 0x2cb62fb87c10c16 0xbf2625c6a505d9 0x42c59d4c4d8216) (w 0x1c4c0364c4f8fba 0x31461b18b928e27 0x2e4a629c3591725 0x5ac1c74c5586ee)))))) (q (q (q (q (q (w 0x316630087e898af 0x1412238c47107c9 0xec262dc6f30d3a 0x13143434c5d8322) (w 0x1b7262fc19b0332 0x1682630c6b70ada 0x1b42631c4a90a8a 0x18042f14c658c76)) (q (w 0x88c0f4899498cf 0x184c5d481c51336 0x14f458f87e50d56 0x14343f085090fb2) (w 0x1f2418287ef0326 0x1d8c20187d518a2 0x6343c44c698816 0x3fc0308069024e))) (q (q (w 0x6640cb82fd1536 0x1e2662887c9060a 0x1d8c63487c1165a 0x2cb6201840b0faa) (w 0x1434210859b0fc1 0x14142a584eb0ac6 0x3b407f87d90f46 0xbf454d80cd01ea)) (q (w 0x6640cb860b0f12 0x173c31e83e498d3 0x16b40e28b790b96 0x14f43f286ab0c26) (w 0x1f2418287d9187e 0x1f04284841518a2 0x1f843598b2d18d2 0x1d8c4cd47e18a1a)))) (q (q (q (w 0x71411381eb1337 0x1f9415b8a070d56 0x1f043f085f70c0a 0x1f2418286b318d2) (w 0x1f8661d8b2d18a2 0xbb43c481c50f81 0x2c7c3f289d1019a 0xc1445887a30a96)) (q (w 0x1d8a596cc510f92 0x71410f82ed03d6 0x17dc30587c1056e 0x1f5458f87e5165a) (w 0x1f643d1854b0a1e 0x1a9426184d11162 0x1f2418287e10d1e 0x3fc28244d198a2))) (q (q (w 0x13462688c4e8ec7 0x1f8637b864f12ed 0xc0c3558347181d 0x1aac038899a965b) (w 0x266e62887c90606 0x89a5bcc4170b35 0x2cb447a861b1336 0x1fbc0c98303038a)) (q (w 0x30ea4cdcc510f92 0x13443f486010f12 0x13ac20d8c3a8f13 0x3b43ec87a30a96) (w 0x1f743c480cd01ea 0x2cec54d85e50216 0x1f04300819b032e 0x1e2626887e91336))))) (q (q (q (q (w 0x28844ca837b13cd 0x131c343499b96e6 0xfec3a5872f0d72 0x13c428487d9079a) (w 0x1fb43e680050332 0x6542e08a710c6e 0x66c2f285e3090a 0x1fa43c487e50bf2)) (q (w 0x1932002c19709a2 0x1adc35c89e791a2 0x18dc3f687cd045a 0x17942f1848514e2) (w 0x1e243f285f90336 0x8b60cb84d10fd2 0x8b462f85150fb1 0x143ee83f10faa))) (q (q (w 0x1e243f285f90bca 0x66c0cb84d10fd2 0x17b424a840e800b 0xadc30b8224832f) (w 0x8b632a84ae8337 0x284a257c56d0b39 0xec1f244d18bf2 0xadc62983ae8077)) (q (w 0x29423c4cc510f92 0xa3c5b387c118b2 0xd6419383af0f12 0x64c0cc8b9305b2) (w 0x143e281950fde 0x31543fa8c510f92 0x60c49e87a28327 0x1f140ca81990326)))) (q (q (q (w 0x1662887c9000a 0x1f220c9c4610859 0x1fd40028c510dee 0x334471400598aa) (w 0x6661de875a832b 0x1d623aac3bd0ea9 0xef42d54759877a 0x16ae07a8c08877b)) (q (w 0x27623adc6ad15b1 0x17e455e47898bf2 0x1f0630b8c108f47 0x2ffa3e2c34f17dd) (w 0x1ac457d47c9860e 0x1f562a38b468f9b 0x2cc23ecc17314f5 0x1abc58447dd889e))) (q (q (w 0x3e635680f88fcb 0x2f5a3f4c6f71335 0x1abc56847ed8546 0x17bc34a85f28fdf) (w 0x17ce16687c88bdf 0x1f923e4c5fd1499 0x151c54f47e58892 0x24f622d89548feb)) (q (w 0x224a4aac54715c5 0x238a4cdc6010c0e 0x294c2714a13835a 0x128403189471842) (w 0x36c2118429094a 0x14ec2204a21800a 0x27cc5bd45318a62 0x2ec5518948949b))))))) (q (q (q (q (q (q (w 0xb7416c826d061a 0xb044a982fd0406 0xb624a4c00503ba 0xb044a482030492) (w 0x7c16e494983ba 0x81446482c11292 0x6b42d481dd0bfa 0x1a1a4a4c7c90c4e)) (q (w 0x414179870b0eb2 0x13dc17883f307e2 0xf3c00288c909ea 0x131427184c5079a) (w 0x294e0da82dc94a3 0x2e8a538c0051701 0x77417e4a7b8dea 0xc3418782f89537))) (q (q (w 0x263e4c785e2861f 0xf0a54fc26f04da 0x1a94016884900e2 0xfc42f04849833a) (w 0x28f2568c5a9157b 0x28f627a84230986 0x1392567c897159d 0x43c3c14ad98d02)) (q (w 0x181c4084ae38222 0x15bc51a887a95f7 0x239e43688e70a2a 0x22d42b786fb1121) (w 0x221c2fa889f11ce 0x49c07f811100b6 0x90c03881e70512 0x70c0de82e30f06)))) (q (q (q (w 0x1a6418287f71146 0x239e16582cd0d46 0x2c2628689c7110d 0x2b642b18b790bc9) (w 0x13ac20a85190a0a 0x21b428788869663 0x224429f8b311186 0x1742fb889f1612)) (q (w 0x89c0ea81eb00b2 0x1efc3c18071043a 0x3b407880f51206 0xb3447382e7019a) (w 0xea416886990d4a 0x135c28248e7860a 0xb2417e4b098d62 0x26042714b31820a))) (q (q (w 0x1c5406e4b3b8a8e 0x6ea5a3c0050dfe 0xa642564b73848e 0x14244f5887c96f3) (w 0x8740ea81e91116 0x2224431899511ea 0xb2c03d800d111e 0x145407a81c305ce)) (q (w 0x24a5bdc30501f6 0xf6276803d08ee 0x24e3d98ae5110d 0x13b63d78ae510d9) (w 0x2dfc3dc8ae5113d 0x19d424f809309da 0x17dc0f482850dd6 0x1ef4631879e95cb))))) (q (q (q (q (w 0x190c572899510d6 0x13bc1e383e307c2 0xe9c10e8227007a 0x5ac0c683950746) (w 0x1a6403d800d0d5a 0xb9c1a7834d0d3e 0x1a9428a80f50386 0xf6284830501f6)) (q (w 0x1514254817b0b41 0x23d4142821c81f7 0x26a2142c62f132a 0x2c09343e18c36) (w 0x14241f08b7b007a 0x3d403d81c313fe 0x1574277403d860a 0x111422883bf07c3))) (q (q (w 0x2b9615b821c9353 0x1a9416689a900b2 0xd3c35682ed0342 0x2dfe1f384ee96f7) (w 0x2e062ba856f110d 0x1ebc3f4817109d9 0x1fa25c9c34f10d6 0x2e8e5c0856f110a)) (q (w 0x265445a87c10f71 0x2f5e1a787bd0f66 0x6745c98ba313ea 0x2dec08a80ff0a12) (w 0xc1401e8515022e 0x2c2c3de4b7b81ea 0x8745c081e7132a 0xe541d183a70dd6)))) (q (q (q (w 0x1c4093828502d6 0x1a7c0d086a51352 0x17cc0e282ed0d32 0xf418280f50d5a) (w 0x2dec1a783470a12 0x18b426086749727 0x79c4ca8449089e 0x6341d183a7043a)) (q (w 0x26a40388127050a 0xbb40d086a5059a 0xf418280f50d5a 0xa161a783470a2a) (w 0x49c1ca83a70dd5 0x1a5c26a88a31092 0x15742a284ef118a 0x112422987bd07ce))) (q (q (w 0x3d435686330c5e 0xd3c1938515060a 0x15140858bd69747 0x24c2768b810b3a) (w 0x13b61a786eb0127 0x17c2f484950819 0x79c5e884ed0516 0xc1434b869d0786)) (q (w 0x1964206805e892b 0x148c5bf44ed8516 0x24a291c58f088e 0xa3404e85230d26) (w 0x79c1a786ad09da 0x1ab424a89a90f82 0x26541a785090a2a 0xd1c01e8ba311ea)))))) (q (q (q (q (q (w 0x5ac5c98285033a 0xc1409383a7072a 0x2dfa049c0f516f6 0x3a409b84470a4e) (w 0x1ab4049809d89aa 0xd1c28a803d01ea 0x24e5c98b7b069e 0x26a204ec6ad0139)) (q (w 0x67407a86ad1092 0xf861f383e0851b 0xa3224ac5450f0d 0xa140498071013a) (w 0xd1c1a78b7b1726 0x145401e830501ea 0x112422983e08127 0x2ee401e82770306))) (q (q (w 0x3d418282eb0d4a 0x2b6c1d4428d8d5a 0x228c0c186b70ada 0x13bc14686f70aba) (w 0x1124229888507ce 0x1a945dc8515007a 0x3d4049830505d6 0xa3615b85090d5a)) (q (w 0x3d417582f111cd 0x142437b8b810d5a 0xc1415b83a906b2 0x12a42a287ae8bd3) (w 0x6342ce84950b3e 0x2e042f4816b0306 0x24c28485150dee 0x110c22683e0892b)))) (q (q (q (w 0x26a402f840d07c3 0x11365c0859c881b 0x48414387c10819 0xeac3838183022a) (w 0xa34121849504ee 0xb3416581bd056e 0xbac58a82e70d4a 0x3d435680931772)) (q (w 0x142428a803d060a 0xa3637b88908127 0xbc2206c3ab13ca 0xd641bd88910b02) (w 0x6f447a840d092b 0x1ab417582e70596 0x1f8c447830501ea 0x1036049850910fa))) (q (q (w 0x1bb4269865f0b1d 0x148a269c6a70dd6 0x1a8426943e187c2 0x1ab454983e10d3a) (w 0x1a4a269c995069e 0x1a5c35783e109da 0x79c4f2889109a6 0xa1404e82e10f9e)) (q (w 0x145401e80f50d5a 0x26541a7850910fa 0x24c3f1888f068e 0x48408a840d072a) (w 0x1f3c0f3821c813b 0x48404e85f3038a 0x23d44ca803d060a 0x1f8c447840d068e))))) (q (q (q (q (w 0x2794448403d8126 0xf424a83b0813b 0xd34284887d060a 0x223c206834711ea) (w 0x224201ec0930fc6 0x1f8c44789e50fd2 0x21f401e83a7060a 0xf6049840d0a12)) (q (w 0x24e0b881750f0d 0x1abc2fa862f13a5 0x3c00c878a850b 0x2d1a170c79f002a) (w 0x14121f0c105021a 0x1692206c6b10b0e 0x1b4a24ac4b70aaa 0x42c17f44d38672))) (q (q (w 0x15dc36e44ed86ee 0x22e436f45238d7a 0x19663a883fc8bd3 0x142bb857d1209) (w 0x1af630284228cbf 0x1c1e2cf845b0b39 0x762424c00513c1 0x1451241d9800a)) (q (w 0x1bfe00286fe91cf 0x251a003c005000d 0x143854947800a 0x1c1600287048e17) (w 0x1cca384c0050e11 0x1439a4733800a 0x1cc600287308e6b 0x8ca381c0050e05)))) (q (q (q (w 0x141884233800a 0x26a60028ab48623 0x2bd2482c0051209 0x1415049d3800a) (w 0x27860028c0c8543 0x2112512c0051839 0x1460c4845800a 0x2ad60028c209527)) (q (w 0x2412002c0051859 0xf2c2de4adb8942 0x1cac0f243cb920a 0xdac5f94af58e12) (w 0x2a3c14d890496f7 0x21fc0d688048537 0x2e4e03e821c96ff 0x1c3a5d1cab50881))) (q (q (w 0x1c243914bd18dfe 0x16a45c64bd78372 0x3c00a87ce97df 0x11025ffc88f0032) (w 0xfb42114c098e16 0xd244ef4c0d8942 0x13ac16b899693bf 0x61c1d74c0f8a7a)) (q (w 0xbf434185e2830f 0x7841ba89529823 0x30760d682dc9833 0x308635c86371209) (w 0x30b6112802d043d 0x15324c3c19f130d 0x2f5a2a6c72d0eca 0x1d9616c82db004a))))))))) (q (q (q (q (q (q (q (q (w 0x19fc35b82db1051 0xfb427a4bd78da6 0x6cc16c4c3b8afa 0x7ac20585f0987f) (w 0x2ec5a34c4f8d66 0x314e250894698a3 0xf241e785a109ca 0x15ac2b2875698ab)) (q (w 0x317e137864a98b3 0x152c631c0d9135d 0x31ae3588b1298d3 0x3022636c00f14da) (w 0x35c0688c6f8792 0xfb426289c709c6 0x14f45df4c7187e6 0x31d60348b2498e7))) (q (q (w 0x17d263bc2b7101d 0x181c63b4c7983de 0x31f6461888498f7 0x18b431784bb0cdd) (w 0x18bc56a85ec98ff 0xec2e54ad58c62 0x18c431684490b92 0x320637483808077)) (q (w 0x31da641c1d50be9 0x14f42724c858c16 0x1aa43088bcc990f 0xbc25e6c6310c5a) (w 0xd644604c898ada 0x2c962548b249917 0x10c42e486890bd5 0x3214435866f086a)))) (q (q (q (w 0x18bc2fb8c7b112e 0x225a646c6310c5a 0x322c4424c8f8b9a 0x18c43178ab91923) (w 0x1a41044c938c2a 0x325e15d82e1192b 0x113c224828f035a 0x1a2456a4c9988a6)) (q (w 0x183c170803b00d2 0x113c224828f0576 0x49a56ac86b08a6 0x254c07f81f7032a) (w 0x65603082c105f6 0x137464c8ad5112d 0x324c435839f191a 0x324256ac2b7101e))) (q (q (w 0x183c2f64c918a12 0x32660d682089927 0x2b5656a8c9110f1 0x3246034851510d5) (w 0xbea64dc6130b95 0x69415f8209064a 0xf417382eb101e 0x1ab41ce828f01ea)) (q (w 0x209c1ac83990a26 0xe7c646839315aa 0x18bc10b8bae864b 0x1742f54baf8c62) (w 0x18c43178c8d8bda 0x16ec1a286d0993b 0x2b3c27381a913a2 0x1c1435580cd0e7e))))) (q (q (q (q (w 0x69401082e905ce 0x19fc34282c70592 0x203c17c8203040e 0x112414781d50426) (w 0x209c42a8453089e 0x271c3de43458bee 0x49c39fc0cd01da 0x102c028805b110a)) (q (w 0xfc64e83450bea 0x209c1ac86310c5e 0x2fe4211405b90f2 0x2c7c297853d111e) (w 0x1a9c3558acf079a 0x21ac20784ff09fa 0x113c22486330866 0xfac2fb863108a6))) (q (q (w 0x18c431785ed0bea 0x13f607687bc868b 0x8f41a282b703dd 0xe7c192805b10f2) (w 0xe641c98383073a 0xff202dcad5104e 0x22121a2c7570e9a 0x1a2435982eb0e7e)) (q (w 0x209c1c9839900b6 0x16e192887915aa 0x90411e86d90701 0x102c47f85f489ff) (w 0x221247fc6310c5e 0x158c47f8bf9946a 0x21e41ac84ff1626 0x1a641cf82bf064a)))) (q (q (q (w 0x140c63c432580b6 0x3c41738127175e 0x27bc318823d0c5e 0xc943a083930d32) (w 0x2b54413805b059a 0x103a27fc399073a 0x7bc2f685f50866 0x13fc07882e7175e)) (q (w 0x1a6416683250e82 0x18bc56a882700b6 0xe64318844f047a 0x15b4589405b8726) (w 0x145c5ff88ad0ac6 0x113c2248c3710d6 0x7744f5432588a6 0x203c28a886b0867))) (q (q (w 0x114c0e68acf0386 0x3c4173844f0892 0x1a2434c8a3e89ff 0x13fc192887891ff) (w 0x140464044ff91fe 0x3fc47f84ff15f2 0x18cc4f780f1024e 0x1124120823d0c5e)) (q (w 0x203a27fc453089e 0x17440e281a5192e 0xa3c58f88970d56 0x18b4229844f0892) (w 0x17fc29e83990c62 0xf9402d889d10d6 0x1434287887917fe 0x114c22784490a12)))))) (q (q (q (q (q (w 0xe7402d889d09fe 0x23fe1cf83930732 0x21e42a58c7d10f1 0xbac3de80cd01ea) (w 0x21e251fc6991162 0x28d239fc0f50e7e 0x176c17c4ad58ac6 0x2ebe35b86870dbe)) (q (w 0xd645d78ad51625 0x1cfc17582bf098a 0x16c44e8399147e 0xe4c1cf88ff110a) (w 0x2ebe0ee82f8947f 0x21e4289803d101e 0x1cfc17582bf147e 0xe4c47f888506b2))) (q (q (w 0x28fe1cc805b113a 0x74419282151365 0x1aac43c873f05ce 0x221451f86890d5a) (w 0x227427f823b11fe 0xe4c1cc839d00b6 0x7741034215873e 0xe761608bae864b)) (q (w 0x22741ac82b7101e 0x16e10a882700b6 0x31da10ac1750b41 0x1a3c282439f8c02) (w 0x23fe2ba8bfe89ff 0x18b41ed86a90b91 0x15ec42449b38c62 0x21aa51fc6df05e2)))) (q (q (q (w 0xaec170828f192a 0x6942248453089e 0x10d431686310b96 0x18b431785c90cde) (w 0xc9221ac80f0c62 0x18645d7c86b00d2 0xb84407828f086a 0x1124229844f0576)) (q (w 0x6945974435873e 0xa3c21a866b0b96 0xe7c40786310c5a 0x14f42ba859a886b) (w 0x19bc63f849f17fe 0x113c224862f0c32 0x228c5d7862d08a6 0x2cbe31786330dd6))) (q (q (w 0xb5c2e683c709d5 0x23140ee8203034a 0x19ac5ff88a30a7a 0x21e459786fb0dee) (w 0x1a2435586a9104e 0xaec170839f086a 0x114c2278449051e 0xe7e407805b0c5a)) (q (w 0x10d629e8c0f09c5 0x163a1cfc39f112d 0x2cbe37586930d62 0x1a4c358856317f1) (w 0x2ebe31786330dd6 0x209c182873f05d9 0xa3c10181a5035a 0x1a64358888503ba))))) (q (q (q (q (w 0x203c2fe86eb0d12 0xe7c319862f00b6 0xddc17f4bf98dee 0x21ac63a8324981f) (w 0x203c2fe828f0a1e 0x113c2298af9073e 0x1434447439f8892 0x228c0ee84ec986f)) (q (w 0xadc407839f17f2 0x13b635786ea873f 0x21aa32cc70b0cb1 0xe41f24b25964a) (w 0x112435582e70ba2 0x21aa5fcc6310c5a 0x1a464c4c759572 0x1854307886b159e))) (q (q (w 0x114c22784490bee 0x225c34485ca98ef 0x7540d281ad0bda 0x321403482070412) (w 0xaec170862d051e 0xe7c44e82b7101e 0x112422784530c62 0x307c2e44c798c5e)) (q (w 0x18b411d8c1f8b96 0x27944514c7d8c62 0x22142f686af18ff 0x18c463c886b1572) (w 0x31e61cf889d0c5e 0x1a24640cc9d03dd 0x6940d688970b96 0xa3c63c81d50406)))) (q (q (q (w 0xadc407862d047a 0x31e6318839f113a 0x1a24640cc810bd9 0x31e463d889718fa) (w 0x2274168823d056e 0x31e63178631073e 0xb8263dc2c11899 0x112414782bb18ee)) (q (w 0xe7c44e8453089e 0x1a1a170c80f18f2 0x3fc52546db8db6 0x31de37988a29497) (w 0xb8263cc10509ed 0x1be42c742e1856e 0x228c35786eb0de6 0x113c317863313ca))) (q (q (w 0x1d0263ec4f108a6 0x221264ac0e301e2 0xe7c44e805b18fa 0xea64bc50d18fb) (w 0xf3444b86ab0c1e 0x325c4478b250846 0xb8441383eb09ba 0x31f4201886b190a)) (q (w 0x228a592c39f113a 0x142443c4c8589da 0x2c9663e8b25192f 0x1e7a63ec05903dd) (w 0x49c103818d1922 0x17dc4078059009e 0x17ac0ea821303de 0x18c411e862f0bea))))))) (q (q (q (q (q (q (w 0x2c941cf889d051e 0xb8441380f5060a 0x1514289888e9923 0xc9c3de86b70da6) (w 0x1abc17588b11146 0x1ab407a8c910d32 0x22741708827060a 0x3344e34c91873e)) (q (w 0x22143de8a0f05d6 0x1abc35988b11146 0x327e18286890d32 0x2fe4650c3cd112d) (w 0x2214275850f10d6 0x694182873f0a96 0x203c14785f70406 0x17d40ea85eb0426))) (q (q (w 0x22746488879193e 0x2c94318862f073e 0x209c07687bd019a 0x283c642473f85c2) (w 0x3b43de873f074a 0xb84413805b0c66 0x21e41cf889d0c5e 0xe8c173405b9922)) (q (w 0x80c0d2805b024e 0x16402785f7101e 0x17ac0ea821303de 0x209c1828c9f0bea) (w 0x18c411e862f05c2 0x2c941cf889d051e 0xbba02dcc9110f2 0x2212170c38b064e)))) (q (q (q (w 0x17ac1cfc6b313ca 0x19bc37a88a30c62 0xaf4317862d097e 0xe9611e823b00b6) (w 0x103a1cfc39f1145 0x1cfe22784f10a2e 0x1cfc592c50d1109 0x1bd41d2839f193a)) (q (w 0x18b431784bf0cde 0x16c11e823b057a 0xf1c1e68c8e874b 0xd645e3473f8c5a) (w 0x323e08584fa990b 0x223c648c28f1289 0x228c02d883d074a 0xe943578c80874b))) (q (q (w 0xe9611e86310c5e 0x116c28e847f1811 0x13d427c84230176 0x13141e684e709c6) (w 0x1d5a640c8550c46 0x1c145a385370a92 0x228a29bc8550c46 0x75417d828506ca)) (q (w 0x8ec59881050592 0x327e31882410fe6 0x327c29b83371059 0x320427384e307da) (w 0x19c03183cd098a 0x143429e888e8a6f 0x228c1ac84ec993f 0x25bc342893705f2))))) (q (q (q (q (w 0x1acc2fa81d5193e 0x18bc3198537110a 0x21ac33585f70c62 0x183c44b883d0c2a) (w 0x14de407805b074a 0x139c1b280cd05c1 0x251c34486991146 0x24f42fa8285104e)) (q (w 0x6940d781ad08fa 0x10a421681d503b6 0x18bc29b82070412 0x18c431182410fe6) (w 0x20f42fb828f10aa 0x185443583cd101e 0x8ec1d2860f112e 0x327c27142e180b6))) (q (q (w 0x18c0338c81110a 0xfac40783cd0852 0x21ac307889705c2 0x14de1d285f70c2a) (w 0x188c4a384a1186d 0x14dc033806310aa 0x19c49e8c81110a 0xfac214842300c6)) (q (w 0x21ac2fb83cd05c2 0xe9430788970c2a 0x2fd427642e1901e 0x18bc3198bdd1146) (w 0xe9441e866b051e 0xdfc276453780b6 0x19ac120862f0c66 0x24f602d823d074a)))) (q (q (q (w 0x223a2a9c5530b49 0x158c0b58553128a 0x228c1b282f1071e 0x14dc19d87bd127a) (w 0x19ac33682e110f2 0x16c41e828f074a 0x172a1d2c61705c3 0x90411e889711d6)) (q (w 0xbe229bc6310c5a 0x13f41734553933a 0x39c3a0466d904e 0xcec17387bd01ee) (w 0x1bcc1ac838b064e 0xa3c31786330d5e 0x8440f5805b107a 0xbfa073c2e10416))) (q (q (w 0xd942a9838f02b2 0xa3c0ea80e71146 0xe7a073c05b107a 0x18bc07385ed0d5e) (w 0xcdc1c540e78c62 0x16c41e828f01ef 0x228c35786f2873f 0x18bc319835906ca)) (q (w 0x39c1cf8826927b 0x185c02d883d127a 0x1a1442840e785c2 0x158c02d883d09ea) (w 0x102c44280e707d6 0x161c5e4888e873f 0x16c41e80e7051e 0x250e4a188a2927b)))))) (q (q (q (q (q (w 0x158c02d883d127a 0x18c42f681d501ce 0x103c1d286b30c5e 0x17ba1cfc44f073e) (w 0x250a1d2c62f074a 0xe940ea8213182a 0x16c41e86310c5e 0x84e073856305c2)) (q (w 0x158c4ad851510f1 0x39c201888507d6 0x30fa073c213073e 0x14bc27142138666) (w 0xe7e1b0890485c3 0x40e22081030e15 0xe9644b86ab0a6d 0x214229bc4f305fd))) (q (q (w 0x9442df493d857e 0x5cc3cf4943849a 0xa3c1b1838f0572 0x21aa5fac05b107a) (w 0x17e42ff88971366 0x18cc3588c009367 0x1aac4134c018c5e 0x2ec06185c905ba)) (q (w 0x1cfc3828897034a 0x18c03383c7079a 0x1d7c256842b0846 0x2cec2bb87570e5e) (w 0x13146098c3b09ea 0x188c1f8851310f2 0x223c42a86310c5a 0x39c44e86010d6e)))) (q (q (q (w 0x172a39fc88f164a 0x1cfc4354c3f8d52 0x8ec02d82bd014a 0x1cfe5fa880f047a) (w 0x32060ee8a95126d 0x327e1fd870b0ea1 0x8416484f3090a 0x80c17f86df0082)) (q (w 0x2f0c19289371902 0x180435b81dd06ca 0x2fd4407873f082a 0x16c41e80e7113a) (w 0x2412279c855051e 0x324441e473f8672 0x3212279c4f300b6 0x321602d883d051e))) (q (q (w 0x18bc25f86f50cdd 0xa3c5e44c918c5a 0x13cc4518c91111e 0x8f411d8bf5057a) (w 0x1b215ec05b107a 0x4344f644f397a2 0x5f427e49ed87f2 0x18cc6428b2e89fb)) (q (w 0x1644229844f0c5e 0x2f460708740965f 0x2cbe15e866b165d 0x2fd635c85350d9d) (w 0xaf2642c66b0579 0x42c45a4c918c36 0x77454a82f89947 0xd8c073889d152b))))) (q (q (q (q (w 0x22141f8805b107a 0x21ac073889d1802 0x17dc648880f0c32 0x2cbc4478c85057a) (w 0x39c28b8620990b 0xcdc19d866c9923 0xd8c147838b064e 0x86c10b805b107a)) (q (w 0x2cbc44782bd1922 0x1a64174421b990a 0x251461b466d8d12 0x20f410d88a3051e) (w 0x14dc2a9494580b6 0x14de0ee83651902 0x227415e85f7101e 0x228c02d883d01ce))) (q (q (w 0x154e4a288850436 0x20f414781730721 0x154c15c879f00b6 0x2cf432f8bc2965f) (w 0x192459789430656 0x21ac44b85a915a2 0x2154311861f0c36 0x251444280e7113a)) (q (w 0x20f415e85f70aa6 0x16e10d88a300b6 0x542073c7350efd 0x1adc368421b8a5e) (w 0x154e1b286e2857b 0x166a4a2c34f0f79 0x15c2084b2f8ada 0x2b4e1ac8ad2986f)))) (q (q (q (w 0x2c7a1d2c3a5101d 0x2d642de4c858a7a 0x212436e45bd8b82 0x2d6635b85930a66) (w 0xbe2648c2c305b1 0x191c36e4ca5858e 0x14d456b4ca78ae2 0x1dca655c3cd1953)) (q (w 0x1c244e94cad8e06 0x2a3654684ac995f 0x32c60d783d50b81 0x225a659c2c90d0d) (w 0x14fc3de4bcd979a 0x1cc40ed8704996b 0x301265cc2fd196f 0x77444e4cbb83ba))) (q (q (w 0x1ae428e86ce997b 0x1aec19786d0997f 0x23ac35585d09983 0x14ec2d04cc3912e) (w 0x33162ba88a28a77 0x330a663c04b0e15 0x8cc3934cc3878e 0x332624184228e4f)) (q (w 0x3322665c6b31139 0x1c9c0f24cc988fe 0x2f365e6886a8e4f 0x10a2666c4c51675) (w 0x542667c60f1942 0x27945924cd18122 0xdfc5d74b25911e 0x21e437a8241047a)))))))) (q (q (q (q (q (q (q (w 0x26925d7c8a30a26 0x2ebc4474cd383ba 0x31c427c4baf964a 0x215431188ad0af2) (w 0x21ac43c854b098a 0x1ef408585170a26 0xc1437c83b3069e 0x223c5d7819100b6)) (q (w 0xe325d7cb251146 0x1ffc41e4c7182b2 0x19d266acbaf104e 0x5cc1c64cd7897e) (w 0x22740ee8c4c99b3 0x18bc3198c8b09da 0xec2626c2c10df2 0x313440783091916))) (q (q (w 0x209c66a81910df2 0x228c447805b175e 0x1bd46004baf964a 0x2c944518baf110a) (w 0x18141d2488f911e 0x1e7a1d2c5f70c16 0x127c25e859f02fe 0x12a43cf4b25911e)) (q (w 0x300633d85e2975f 0x103a626c4811209 0x2d1a64ec5eb193a 0x30e41424cd583b6) (w 0x1fcc11d81d505ee 0x2142142c6310482 0x1fce2b7810b117a 0x89c10e861703e1)))) (q (q (q (w 0x223c3f9883c9873 0x774142889c99b7 0x42c60288bd05f6 0xa1663f888f0ade) (w 0x21e45bac10b16e9 0x336c142880f007a 0xa164478591104e 0x254a66dc10d0e09)) (q (w 0x327266ec38b03ea 0x113c31786170d5e 0x1fcc4474c9d8c62 0x33860858c0499bf) (w 0x113c317858f0d25 0x1bdc447859108a6 0x13c466f883d1916 0x27b2142c28518fe))) (q (q (w 0x9e42f14c7f83c6 0x2fcc4474cdf84e2 0xb62671c83d06c6 0xb041c5895303ea) (w 0x142401783e499cb 0x33a6224812719cf 0x5ac0bd89450751 0x2516182888f00b6)) (q (w 0x1674284853d10f1 0x1ef24a2c88f128a 0xd3c675c8791886 0x1e7c0c683a90a12) (w 0x2214447805b128a 0x32e24a2c305050a 0x34c1b6837302ae 0x325c16088550c46))))) (q (q (q (q (w 0x209c4078285110a 0x228c1b78b589973 0x183c33a889d0dee 0x2154316862f0ce6) (w 0x1c1c24f888f00b6 0x223c65c859d0b3e 0x69c44b8359128a 0x244416c81ab035a)) (q (w 0xd644a288270582 0x308a5acc80f19c6 0x143c4358c851986 0x90411e803d10f2) (w 0x223c2c886310c5a 0x2d641848285110a 0x30a43cf4cb999c6 0x33b64358cc380fa))) (q (q (w 0x223c0b5850f024e 0x6345de4cef819a 0x143c43584a90f3e 0xc244478cef0b3e) (w 0x1ec10e4bbd819a 0x43c17e874103aa 0x2ef402d80ff0222 0xb0448882d9034a)) (q (w 0x2d641848285110a 0x2d6665c882719c6 0x225a5dec94519c5 0xfac6674cb98c1e) (w 0x227435985f50bda 0x18c431781d503ba 0x1b4a667c285110a 0xbe433f8cef8a7a)))) (q (q (q (w 0x32540934cf1911e 0x17d43cf840b031a 0x227403080690d66 0x33c40ea81dd199e) (w 0xc145ac86310c5e 0x2214671850f10d6 0x22142848879050a 0x18e43994cf1850a)) (q (w 0x282c38486d1112e 0xb240eb81db003a 0x32543a082bf058e 0x43c17d88b905fe) (w 0x188c67880ff0222 0x2d64142888510aa 0x33c64078ce3060a 0x87429f8b8f11d5))) (q (q (w 0x334076811d0f7a 0x223c02d8241047a 0x60c4d087bc91d7 0x10b2679c88f02d6) (w 0x1d0425485f31942 0x1ec03e80710f3e 0x1e7a650c88f00c2 0x2544d080b102f6)) (q (w 0x3b464a88eb0f7a 0x21ac650812701e2 0x16c224823b0a1e 0x33cc1828285110a) (w 0x223c2c8803d10f2 0x14041cb86e899eb 0x1d0435881c305ce 0x4440878381192a)))))) (q (q (q (q (q (w 0xc145de8cf119ea 0x90411e862f0c66 0x2ef66718285110a 0x6b43598cb90bd9) (w 0xe7416c81d5113a 0x18c431782c112a6 0x33a265cc285110a 0x2d6465c4ce98a1e)) (q (w 0x32e65de8827101e 0x6942878ced0439 0xb044a982d903aa 0xa14442888f00b6) (w 0xc245de882716b2 0x29525accce31972 0x7540ee889d0d66 0x223a52ac6310c5e))) (q (q (w 0x325c447817715de 0xe725dec285110a 0x143c4424cb986c6 0x186c0e94ce3850a) (w 0x33c61e784ea99db 0x33aa5decbbd1079 0x33ae44780f501da 0x18467bcccf0409)) (q (w 0x203c6798cf9824e 0xc9c18282e7034a 0x33ac287886b16b2 0x325c1428885177a) (w 0x2ef2675c285110a 0xbfa675cceb19ea 0xd64642886b14aa 0x1424407894510f2)))) (q (q (q (w 0xb9c0e681c3112e 0x4440878c950e82 0x223c1828ceb01fe 0x2d641938285110a) (w 0xd043de4945977a 0x13941e48c5294ab 0x21ac29e84350b36 0x6ac42a862319c6)) (q (w 0x3ac0708741007e 0xb0406682dd14aa 0x2d644a28827111e 0x28942638520886b) (w 0x4a437b88a30d6e 0x166c0a584a50942 0x14f419f85590f7a 0x11241ac83af136e))) (q (q (w 0x16c42a862308a6 0x13745ac83270b22 0x223c67984350582 0x4a65de8945104e) (w 0x288427084210b35 0x1acc2fa88e307d6 0x754667889d03ee 0x21ac0948953073a)) (q (w 0x18c4311862f19c6 0x223c142888510aa 0x24ea094c945104e 0x4a464b44358c32) (w 0x4a61428885101e 0x12a40708cb50b35 0x1f4038879f0e82 0xac47181a5043a))))) (q (q (q (q (w 0xae447805b019a 0x21ac0158cc3024d 0xd644a981d50a1e 0x221402d8cf30752) (w 0xc9c142888f0612 0x4a44a2882716b2 0xa144428c97177a 0xd6467983a88057)) (q (w 0x2d64193805b05f6 0x3fc5de81290612 0x2514413802b0582 0xae1428885192e) (w 0x3b427e8c410f79 0x1ac46624129911e 0x18cc26c82cd0d4e 0xa14442888f0c62))) (q (q (w 0xf3446e49458056 0x102c65e82f891bb 0x18cc3538505057e 0x158c14288850c62) (w 0x314452c4a218056 0x2d6627183cf168e 0xdfc344857518ed 0x8f43178633128a)) (q (w 0xac2b1888f0482 0x13240318b46977b 0xf344b78b8f0852 0x1aac282889707d6) (w 0x221442a86890d1e 0x209c0158563050a 0x333c034879e98a7 0xafc0a882f9010e)))) (q (q (q (w 0x18c431986a70246 0x25bc0e688968247 0x31de35284c305de 0x1bf40e686210ce1) (w 0x1a6435886b305de 0x746298c770246 0x21ac02d862d0c5e 0x22141b1812919c6)) (q (w 0x13742298559050a 0x209c29e85910892 0x4ec447880f107a 0x19c0d78cf68247) (w 0x209c3558c53112e 0x21545ac84e48253 0x28840ee8cca96b3 0x2d6434284c305f2))) (q (q (w 0x48c3a0803f0252 0x338c435813b177a 0x14f4142888506c6 0x223c407883d104e) (w 0x1ef419d8bea8247 0x20f41b1888f0246 0x2d6402382f88247 0x1b4c4cb867f1172)) (q (w 0xc9c1c6817d0b2a 0x4a61b1888f0056 0x1840fd8c57024d 0xd8c671886b199e) (w 0x18c0338cae9443 0x81410182c70592 0xb9c0d28a2105f2 0x338c43588550c46))))))) (q (q (q (q (q (q (w 0x31542754b5986c6 0x13f43de803f0a7e 0x2d6406680ed192a 0x338c43581290246) (w 0x203c42a8623104e 0x1412091c88f107a 0x3ac5e841298d4a 0x2ed4342896089fb)) (q (w 0x1acc20585f492c3 0x754510889d09fa 0xc2c1b18953073a 0x48c16889610f7a) (w 0x2214318862f107a 0x48e447880f050a 0x1a943a080510a09 0x1aac17589450d32))) (q (q (w 0x49c17389ef03a2 0x8ec0c1834f01da 0xac2b18285110a 0x2ebc2d041d1860a) (w 0xc2e447816b031a 0x221431786331501 0x18ce0158563050a 0x2516015888f198a)) (q (w 0x242664a89090e81 0x188c275817118a9 0x2586447853f10aa 0xfc4b080cd19f1) (w 0x2fe40d281cd1212 0x137464288970d56 0x338c435830b060a 0x242644787bd0a7e)))) (q (q (q (w 0x283c1cb8c6b1145 0x7443de89451212 0xac2b18285110a 0x2c4a0e8c123101e) (w 0x654359839b0aea 0xe744358ccf113a 0x22141ac8ce312a6 0x223c0158563050a)) (q (w 0x209c4078183128a 0xb6a091c12303a2 0x1ef406c819594aa 0x74441382c10246) (w 0x48e1428885192e 0x15d4451837f0c65 0x223c0158241047a 0x906650812683a3))) (q (q (w 0x60c287886b01da 0x221409181d10612 0x7544a94397850a 0x6941d4821d06b2) (w 0xb0416d88e3064e 0x16c06684fd00e2 0x17421cdc1830612 0x225c344803b0432)) (q (w 0x10b41f583cd0a0a 0x1d0425484d90856 0x1ec03e80710f3e 0xe6c674812700c2) (w 0x143c4358397104e 0x2214318862d0306 0x13740158563050a 0x48c0e88309111e))))) (q (q (q (q (w 0x315405880928077 0x188c287886b11d6 0xa14442805b10aa 0x33427581230612) (w 0x74444787bd0a7e 0x3c404a8c95007e 0x46c01d823b0892 0x21ac1858240812b)) (q (w 0xa1444280950a1e 0x14fc09181d10612 0x256447803b0f7a 0x652058c50f10d5) (w 0x25441380d90582 0x221464b803b0f7a 0x1bdc636403b850a 0x44408787410ac6))) (q (q (w 0x228c2298449089e 0x744447802b0aea 0xae14288850076 0x2ae4442856f1649) (w 0x182c44e886b0ce6 0x18b4317880f0c02 0xac2fb805b0c62 0x1fcc442403b911e)) (q (w 0xe940584095911e 0x36c38240b18056 0x65628780948247 0x17fc44e8c4f182d) (w 0x254c0ea819510d6 0x2541b180b1104e 0x18c4227862f0076 0x2cba01dc02b0bee)))) (q (q (q (w 0x127c37b88a30a7a 0x18b431786730ce2 0x223c01585f700b6 0x65601d883d110a) (w 0x18043058c751139 0xac2fb86310c5e 0x1f4260867283a3 0x143c413839b024e)) (q (w 0x112431781830162 0x164402d862d089e 0xc2401585f7111e 0x318a058c1d1101e) (w 0x21ac1d2882714aa 0x2c43de853f0a1e 0xac01d883d032a 0x3fc5b7403b911e))) (q (q (w 0x2c644784c50076 0x17dc02d830716b5 0x43c3a0807b0056 0x744407803b0222) (w 0xea0cac0b1110a 0x6560ca8827174a 0x2ae444b860510d5 0x30b411381f1038e)) (q (w 0x1ec0ca883d0612 0x444087880f0e82 0xec058888503a2 0x16c318823d0c5e) (w 0x2f3201dc02b0bee 0x26cc44e86070c16 0xac2fb803b10f2 0x49c07f8c048163)))))) (q (q (q (q (w 0x15b411280cd03aa 0x6940c6807d11c6 0x32742e584c11146 0x181444b86a90ce6) (w 0xf44138ce310d6 0x221404a883d0612 0x18b422784490c5e 0x223c2c8805b0c62)) (q (w 0x26cc44e80b1101e 0xac2fb803b10f2 0xae01d88790a12 0xff4022804b040d) (w 0x16e0d782088077 0x238204ac0290411 0x15f427a80b1890a 0x74661984f4832b))) (q (q (w 0x1b4211dc53515e1 0x120c396423d8c72 0xa1602582048483 0x3192185c56f100d) (w 0x1cb448287730d76 0x1aec36843978a6a 0xc945b982048737 0x1c2432c872303ba)) (q (w 0x8145b98206874b 0x8c20d8a708893 0x1adc6668440889f 0xb7a229c5770afa) (w 0x8f227ec3330366 0xd3c520423d8672 0xe5a311c30501da 0x18b629a89050656)))) (q (q (q (w 0x812317c32b0735 0xfc40ee8a710052 0xfb46044631889e 0x8c04a4633879e) (w 0x188e0c18622812b 0x7c56647418f6e 0x7c01282088f3f 0x127c21688e48f7b)) (q (w 0x10b2407c8350b4a 0x1a1a413c3ed151a 0x306a41ec62b0c52 0xa4c39848558c2a) (w 0xdc635f83708527 0x1b82435c0af09e5 0x305235fc6bf061a 0x21e6307864f0b5a))) (w 0xfc4442c7530331 0xfdc1de488f87da 0x223c1eb894f0e86 0xef622f86cb0d0e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,1769950938648330244),(5,14362534021),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,235),(29,807168341448865030987638505513),(30,1008923427472842921),(45,3837377657284981751813),(60,62871559003799854209179781),(73,85771571437601),(74,468412297619251205),(78,139653009899607),(88,69825297244231),(115,1652879341253935148),(116,959366236768223379),(123,35738289086512),(124,579420320474669516182225436829),(125,53331213131793),(129,2150158273491163044391430826016772),(145,119989023840511190087385094),(148,9076798001593164652694),(152,9224371956933029240979),(195,77378373754336014173970577),(201,4021858626415561875464),(202,69824827506767),(203,4990047236500344315685013342699654),(204,222108194734179),(205,8523265057948307865736),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599370608644),(231,810742502202318980),(232,807167736690847856388574085126),(233,1026919682631049348),(236,2150190453584585897409895756611588),(239,73752887558569537844977832),(242,10847144907794660253702),(247,95668787273862),(248,126455515504774),(265,454899300049502253),(266,53332488618001),(269,6936696433976766726237),(278,9445881511201511907504),(281,1769972931565568044),(285,6107603004),(286,67076987822125),(288,117571947095157761389420610),(297,1026918033095172228),(300,1153052362061512877),(302,810740302977540228),(313,3355828239),(315,9445602263833614033056),(322,3837242545447534395399),(326,1157548262489571424),(329,119687567112827634096349201),(333,144294679032498808326202026140991415001134),(336,32038895664264827462058000),(344,8633945523490613641361),(350,8523710524),(368,121501739794500),(371,846777897163456660),(376,8523595838),(389,1008898681883779112),(391,4094124070),(392,32644391618763516815966236),(401,9076897086833086128283),(402,468430989316923400),(418,2150187984958800258232302042628102),(420,8633945525139679756445),(425,8633927506343123763357),(440,8523595835),(445,9408893426020367302818),(459,17614299415393040341799765633323614252),(461,7248248891),(462,56629010014249),(463,2150158270771006118245676999983148),(466,1159774876231794246947070154297012109136936964),(474,80273342496835),(478,1182075623922992485177106525844959055028043780),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,1204384537726240838788763832915610642992709676),(491,11953940561512800755716),(496,26296571781038489540403204),(498,954875284611965060),(499,1026932878649892996),(500,1026937276696404100),(509,12027664488512367419398),(510,12027736546106405347334),(511,12027736550504854511622),(518,9408852905719624155286),(519,963883583378350214),(520,1035941177416278150),(521,1035945575462789254),(537,463926292795433001),(538,1031448573777617060),(544,15053020595190753755202),(546,923326993851793540),(548,722988418703555085364703068164),(549,932334193106534532),(550,1144031959606591520),(551,247610980067397176060280905734),(552,986377388634980484),(553,123315119551120691188899906),(554,119860593524899),(568,1067469673342738564),(583,1153061706366836926),(584,8781695141207319584934),(586,9445746397714998100125),(599,572010485164728352),(615,14647120165776485146642),(616,56631627399206),(617,67076383842349),(630,9445881521099197178046),(633,21763099804354644795244548),(638,454899300049461268),(639,9076901588234025877654),(655,52232909922324),(657,69826371084375),(664,123314344747336099095494722),(667,4685941425714160476201),(669,436895898468458528),(678,2150173130585465956269840052797468),(681,69826371108929),(685,123160135106716),(688,1747456585514975276),(725,99515802632276),(729,4021845122763840700453),(734,722988418740655753939327975428),(742,1062977070777794724),(745,1153061708313116883),(756,69826370846742),(759,1071984270166769830),(761,125906229469331),(785,8412706195644597207197),(790,17614299415393040341799765633659158572),(791,7248289851),(792,141574580478012516496840492891156261257222),(793,144294679154210597108698960016868626284550),(797,1639370194458083372),(801,130307430383788),(805,1648378493358686254),(806,1648386740299874350),(812,252563344724350999821138575364),(815,2576128491667288936085707345477676),(816,1144045712428351662),(822,1112492474403037348),(840,1040478),(841,1153061708313116862),(862,454907547729051716),(863,69825297096763),(866,74357940935341590908985522),(867,139654822838458),(868,486445941139210300),(877,4685914399718014181426),(887,125355601207437),(888,9408879931166014644392),(895,1751936540138848260),(896,7121298997546894991409),(897,1751958533056086060),(898,1787965337157812228),(899,53332622811168),(900,1823994134176776196),(901,1842008532686258180),(902,51682885484566),(905,15089760920264280948740),(907,3252501),(908,10219973647878851231810),(909,3318043),(911,3219749),(912,3252517),(914,3350821),(915,262474118076930293647676858374),(916,3252519),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(925,3350833),(926,117268165960611931365933084),(927,2150158270771006118245676865765422),(928,68916889154720540320890908),(930,3252549),(931,3318085),(934,3252551),(935,3318087),(937,14942340130748496445506),(938,218259904036963),(939,14610298737421724516418),(940,224307217989731),(941,8117535783463230546077),(944,3318097),(945,9076798001593970114583),(946,2028404386586195586886435954900998),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(957,3006791),(958,1819515279198765102),(960,864771401797632064),(961,1143994578694602878),(962,963850593599782998),(964,60480052568102),(965,657604719426961424),(969,73752924623199417563578428),(975,468396903785209861),(977,56631627014151),(982,1035908187637710950),(990,468400752277233669),(992,1040432680737775752),(994,990898033041580186),(996,60480052568105),(998,9408879931166014644374),(999,1008886589873487968),(1001,810728206269186100),(1002,6778691661),(1004,4362461201),(1006,1148545463630962895),(1008,631420150756321103077707219116),(1010,9408879921819226218658),(1012,77077654945955001257967776),(1014,633895424932924320242417828000),(1015,1148555359436914878),(1017,6510272577),(1018,57181383336013),(1023,5839003701),(1031,42539799104800970232091296104182185992),(1035,3984965149812410720297),(1043,1182081068939323718610052077244168261102338056),(1046,3837377668281373466665),(1054,7181320242),(1056,125357748199465),(1058,2150098844208105591415719610859524),(1060,314470321470415540720478142508),(1062,5838979122),(1064,5839003698),(1065,69218087551423673300910228),(1066,1148544912062988454),(1067,9445804950009323200717),(1068,8523538485),(1070,77078282130749907755303060),(1077,108902321805420258307988355889296650059780),(1084,140203236565190),(1090,262474119626695511910847709250),(1106,4362567712),(1107,4362567709),(1108,463922444504809545),(1109,463924093772251215),(1110,51682885672982),(1111,59379802611780),(1112,1098984424098644125),(1113,468430990793293846),(1114,463922444504735766),(1115,1040481),(1116,8254898198),(1117,69825297104918),(1118,51682885394454),(1119,4161183766),(1120,5838979125),(1121,50583374045204),(1122,8523579452),(1123,712771),(1124,67),(1125,101716972797992),(1126,495453140528439366),(1127,98961684234292),(1128,13540387581146570522690),(1129,92365419872296),(1130,6443139144),(1131,15100182600),(1132,6443155528),(1133,123709420126280),(1134,3837377677628765970468),(1135,105558754000960),(1136,8523726942),(1137,3557064724),(1138,105559559307328),(1139,17282012711237326575327518455906025508),(1140,8523726910),(1142,69827176415297),(1143,1026943867390058592),(1144,81919253839900),(1145,9113790554088039424148),(1146,8633945523490613698722),(1147,7822288786995836600404),(1148,105007722922016),(1149,85768350007324),(1150,900801844728102964),(1151,8265123243004034801759),(1152,101709120962600),(1153,1143996227424780340),(1154,262470492037476332793191841836),(1155,1148549309102653602),(1157,9002970478057333629075),(1158,9445602264933595545769),(1159,47834460618772),(1160,4026966036),(1161,963872030854643752),(1162,1053947328648847525),(1163,69823350833184),(1164,810736450055700532),(1165,954851638131720256),(1166,963858837386477632),(1167,8560158546095726952584),(1168,468430992873914404),(1169,88521222914112),(1170,1044936279962443912),(1171,69825498669118),(1172,382843355748802580),(1173,8560158544446727987336),(1174,8560158546095726968968),(1175,7416460413525734768776),(1176,1040445326731427912),(1177,67076719288349),(1178,4362567728),(1179,69823350849574),(1180,7121289990348647751840),(1181,8560320698775009566884),(1182,12013199425),(1183,274854729019115366590001463342),(1184,4949482416688577983912224267509798),(1185,468429893160902701),(1187,262468981064678267941168398340),(1188,56631627259945),(1189,9002970490152766119957),(1190,4026966052),(1191,2150183033198643116711202311913476),(1192,9002839869819446263869),(1193,4161183782),(1194,5704917069),(1195,9002857885867424587923),(1196,3837377660034230853670),(1197,51682885673030),(1198,8523710556),(1199,69823350874150),(1201,50583239688243),(1202,8412616123095850721344),(1203,9445602264932790042685),(1204,77380034150470326601253037),(1205,77380034159485224383807692),(1206,1148555905367113890),(1207,454914145604223049),(1208,114905475416096),(1209,15905800284),(1210,414377898519330836),(1211,77380034159485224383545516),(1212,16845873244),(1213,74357940935341591244529842),(1214,8412616116498780954676),(1215,50581897388052),(1216,67076383940677),(1217,1026937276696404133),(1218,81919790981188),(1219,8634116660276118233255),(1220,1026930671908069381),(1221,436899746289025041),(1222,7121298999747529801761),(1223,495453140528119846),(1224,59379802611732),(1225,108312969494662),(1226,8633945525140149616802),(1227,6174695484),(1228,50583239688252),(1229,126459138875433),(1230,69825297104947),(1231,436895898602676292),(1232,436900846605959197),(1233,122602056810528),(1234,5839003686),(1235,3557081110),(1236,21103644601263457654040081686669410348),(1237,47833453846550),(1238,6174507059),(1239,50581561843732),(1240,9003002017000365522965),(1242,936841641964216462),(1243,46732801359901),(1244,4362510374),(1245,81919790981202),(1246,53332622934045),(1247,864776894657568821),(1248,67626274054214),(1249,604172774658092074357392375956),(1250,8523538497),(1251,47834460299284),(1252,47834460495901),(1253,1153052362061488304),(1254,4058752127208035762198),(1255,5192876272810894574414864539975825),(1256,46734747344916),(1257,14905446628855839596585),(1258,3837377677628094578708),(1259,42373889006622803336390581270682534036),(1260,495453140528439334),(1261,69824693108765),(1262,69825498677280),(1263,5192876282482411811793592221188253),(1264,17614360195767043513140630773060124676),(1265,3837386689776091471910),(1266,1040471),(1267,311994441502525245713119985710),(1268,77378373754333815083688096),(1269,463926292795432998),(1270,468430991934144519),(1271,846777897163235461),(1272,9076843046387409870919),(1273,126457259827241),(1274,6510329885),(1275,463918595878494230),(1276,9076843046387410083975),(1277,77380661366797577248817318),(1278,1022420481855627428),(1279,1022418282630906004),(1280,8781690634858913120422),(1281,1067447680156934276),(1282,9408911461862038323366),(1283,1040457422433992870),(1284,3837283095438514528273),(1285,8449437547608159715461),(1286,1153052360450637933),(1287,103912372346909),(1288,8301827554674377588872),(1289,55528894308372),(1290,77078097870502242115002530),(1291,46734747541533),(1292,9076870068535266418886),(1293,77380661402821425928437922),(1294,42540468488704677714836320578067284070),(1295,9445881521099733975103),(1297,69823350931488),(1298,314468809833471633322033012780),(1299,8486403092793753395252),(1300,9445881513402145570985),(1301,14942340133497879494722),(1302,9371972920119111884869),(1303,4362584093),(1304,1144039663100477545),(1305,1026930678283706420),(1306,6308946005),(1307,8523538517),(1308,532509),(1309,454896551270432809),(1310,40545916528959928319303275651009159238),(1311,314473646016356425058098823212),(1313,486445941139406884),(1314,743151119899574340),(1315,465521072037195040879723323460),(1316,7121289990348714803263),(1317,10134478898),(1318,126457260343401),(1319,53332488708128),(1320,38387896201707409774387273),(1321,454892702778163205),(1323,490942942623146004),(1324,4160929811),(1325,53332421550112),(1326,53332421550148),(1327,4362469408),(1328,468430992672604201),(1329,69826371133502),(1330,8523726945),(1331,62870636594536924620849285),(1332,8523227183),(1333,27490542338055),(1334,1144034165945630846),(1335,121501739794452),(1336,247610980104290664207699984388),(1337,876604),(1338,53331616145440),(1339,876636),(1340,67076786634811),(1341,9408852909568585629841),(1342,6174507067),(1343,6174498845),(1345,69827176046639),(1346,6510256195),(1347,69825296998447),(1348,414377899123326996),(1349,3984965149810598518789),(1350,262472305868950137102397882384),(1351,262470492148165809933201719312),(1352,58830852235300),(1353,20272877106370138091793196425368715270),(1354,468430990793490473),(1355,3288719382),(1356,27491079413798),(1357,56628204609558),(1358,6174416941),(1359,468430989384081446),(1360,6174548027),(1361,468430992672219143),(1362,3837386693622905561120),(1363,486445941273698340),(1364,3837386691975785865248),(1365,9445881511203122577584),(1366,486445941273698372),(1367,468429892825489444),(1368,8523702366),(1369,69826371149918),(1370,15089819494550180372486),(1371,1153061707843354814),(1373,1148544913740849353),(1374,4058752127208774099017),(1375,8560194582591139094664),(1376,468429891147505700),(1377,69823350923296),(1378,3837377682025805750308),(1379,4362559520),(1380,3837359656632179630088),(1381,4501446957881608257557),(1383,1026940575633997924),(1384,4058752127208975425609),(1385,12818833505),(1386,14965989461),(1387,50583642480708),(1388,54432000286740),(1389,17614238560735380151456110419145769004),(1390,436899745617936407),(1391,9408947493956987895931),(1392,58830852235332),(1393,1144032512986611838),(1394,7121271967703197057160),(1395,269902968788186869195566759980),(1396,269902968788186869195566759997),(1397,1837529677708247086),(1398,1153049061915754605),(1399,53332622876704),(1400,6174761020),(1401,9408947490108965724326),(1402,252559716987521837668862312452),(1403,571992890025566240),(1404,981902380337037398),(1405,1144006672785416293),(1406,9408947493957323702462),(1407,77078097852481246535712930),(1408,3837377671030823256069),(1409,468430988847120392),(1410,56631627472937),(1411,9445881510651621875888),(1412,9408839397120100843670),(1413,53332622442525),(1414,122408425186410819356295234),(1415,77078245480477032680317118),(1416,1053948428160475298),(1418,1098981675520925859),(1419,7822068058931142991945),(1420,9261364504478491115668),(1421,77378373745326615895974033),(1422,9076798001593969074199),(1423,6789217026189180969033),(1424,959366236432547868),(1425,7121271974300132548756),(1427,9002880403865561489436),(1428,7248511067),(1429,35737349496864),(1430,1031430430090764457),(1431,572010485164728400),(1432,5838782483),(1433,66498484090639526938181777),(1434,9445881521099733713071),(1435,3837359659931050475552),(1436,15089670863666976956420),(1437,67075914219597),(1438,468429893161033801),(1439,1067478469435760772),(1440,12027664488512367419431),(1441,32946918275626545650696196),(1442,2211030262614319319231187575676989),(1443,19949194611137382822494212),(1444,574473697957081921931403395206),(1445,56629211316271),(1446,56628204453895),(1447,468430992672694351),(1448,896273505820680260),(1449,1765480330611507246),(1450,9408902454111483855017),(1451,15905554492),(1454,9408947490108965724358),(1455,67077457584181),(1456,53332488675360),(1457,756684461185761320),(1458,122601385640006),(1459,9408893446911222489250),(1460,3837377677628094857224),(1461,1044961020786016365),(1462,9445777926760882086064),(1464,83019436843090),(1466,6510272597),(1467,8449455563656138211476),(1468,831924723608170158329017245737),(1469,69825498456124),(1470,572010484694515741),(1471,8412679160296561352741),(1472,139652338819167),(1473,53332488675408),(1474,7859159753297432559764),(1475,9003056068993060610221),(1476,9003074085041173471396),(1477,685850821877394178768682688578),(1478,3837377684775725768740),(1479,454914145604149268),(1480,50581897322528),(1481,6789194545579406164113),(1482,5192876272810820787438569567510676),(1483,67076786634805),(1484,1153061707239112879),(1485,74357719601440902302261449),(1486,53332488675357),(1487,6510272541),(1488,12684107808),(1489,2150158272886700134584118252052486),(1491,9408884439714182586569),(1492,1031427680908943508),(1493,1153061709118496990),(1494,4362510365),(1496,9445881514501254799550),(1497,1153061707440578750),(1499,8449437547607555735699),(1500,8449478083853298245780),(1501,12818202646),(1503,53332622934081),(1504,292768063391268881),(1505,8523595841),(1506,77379554490089513994952861),(1507,53330676531248),(1508,6510092336),(1509,4949482416688578056024804088381572),(1511,69825498636353),(1513,7674714826158011170952),(1514,118209647952019),(1515,1144013267573112852),(1516,9445804952206936891567),(1517,9003056070092773687460),(1518,69823350931504),(1519,9408852908469007302810),(1520,69823350849558),(1521,69823350874134),(1522,35737685082148),(1523,1062977070777794597),(1524,1049465172316979241),(1526,9445881511201579065520),(1527,3837386693624247951396),(1528,53332018872388),(1529,53330676531260),(1530,7248502869),(1531,1044961020786090148),(1533,959367887847833764),(1534,8449437547608159846548),(1535,1008926177124515936),(1536,554003234286264358),(1537,35738289086496),(1538,51682885287958),(1539,981901280825409620),(1540,262470492037476332790507159556),(1541,954849442665644116),(1542,3837359664329499680836),(1543,8523137046),(1544,495453140527923222),(1545,47834460635158),(1546,9408911461862038323398),(1548,69825901010991),(1549,1148545463832068262),(1550,454892702778335252),(1551,604186074354943536044875022504),(1552,2495006284217980488453061087707180),(1553,53332018757692),(1554,69825498357789),(1555,67076383744045),(1556,53332622778385),(1557,554661822953447983370938253457),(1558,8560118009301034123397),(1559,50581092057133),(1560,47834259144711),(1561,12027736547755672788998),(1562,1765472083670319150),(1563,1035941177416278159),(1564,55617081739906142700634246),(1565,572004986935435337),(1566,53332622712861),(1567,8707908163813708046500),(1568,35738288914461),(1569,53332622876701),(1570,69825498677277),(1571,69825498619933),(1572,1148544913942175945),(1573,9002961468658854166676),(1574,2251609936497483573855380341899308),(1575,8560329705974398263431),(1576,19949194611138482535448580),(1580,119687567288493311217205314),(1581,631423777755100336306609701014),(1582,9445746381771073061040),(1583,1648378493358686257),(1584,69826371133527),(1587,495452590436589606),(1588,46733271146525),(1591,17614096571487847391846150224063021060),(1592,427877702889340951),(1593,53332622876737),(1596,51682885648403),(1597,5838905382),(1598,95668787273879),(1599,57181517570055),(1600,4685941425713019625513),(1601,9076870067985174806567),(1602,6789217026189516513353),(1603,53332018872340),(1604,69825498636350),(1605,12818505781),(1606,9076870068535266394247),(1607,6308945990),(1608,32989308690468),(1609,9076870067985376362662),(1612,3837377660034230853640),(1613,73753182900152593737392292),(1615,212949263467218831024366600196),(1617,56631157776457),(1618,4161232934),(1619,572024229798355023),(1620,6107603012),(1621,55531444805705),(1622,1643872141999194156),(1624,3837377684775725506565),(1625,67076786634771),(1627,2150098843603384418182525842767876),(1628,56629211340841),(1629,463922444504473622),(1631,7248535643),(1632,7248240693),(1635,15089756444154457636868),(1636,468426593351049284),(1638,67076048461901),(1640,4462635249165255850931743397904516),(1641,56630687834153),(1642,163423802734133856290178482180),(1643,9445804952208077619345),(1644,35738289143825),(1645,14647106643978392584196),(1646,2398355985748044619813),(1647,468430992672546863),(1648,6308945958),(1650,292768064666509353),(1651,968386083494076553),(1654,8596993480850920480900),(1655,67076719550524),(1656,414377899861377029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223e2a385350ead 0x812149c2990525 0x1cc4149826b09e6 0x324214cc8c90e0a) (w 0xcc436a4897865e 0x21ac10343318d76 0x55c0a9831690d7 0x21ae464886a913b)) (q (w 0x228e10181d70e61 0x23ae06d81ab11c5 0x1a1a484c26d0e61 0x51218ac2f9062a) (w 0xb1c18782f90626 0x77427980a70526 0x10ec2318659074a 0x232438284e114e2))) (q (q (w 0x51633f86ce814f 0xc1417343a585f2 0x13ce619859a8877 0x25161e483f30c65) (w 0x110427c81091569 0x34c26283c9128a 0xa124b0c57f0af2 0xa1608484f9008a)) (q (w 0x13e212ec03304b9 0x18410341098212 0x31608280c49367 0x1962510c10509f1) (w 0x258427c82fd03ba 0xb04262810b0afe 0x193c2764a4181a6 0x179c0fb842a94ab)))) (q (q (q (w 0x29c63a4875907ae 0x1abc2d6864f1925 0x151c14883969503 0xe2c0ad8390872f) (w 0x29c21cbc3971573 0x41423f84870e16 0xef434384f90206 0x147c16d85470d96)) (q (w 0x23ac27284e711c6 0x13141608c31107a 0xef60ee85e68207 0x20f4538c57f111d) (w 0x30c408180d30e0a 0x23ac46484c50582 0x2b3452084e2959b 0x23ac51a88c90206))) (q (q (w 0x13141608c31107a 0x256413689528207 0xcfc384873303ae 0x238c16c80d3065e) (w 0x20f46188103035a 0x232426282c111d6 0x4261f981088207 0x11241eb87470e45)) (q (w 0x13e402080470856 0x1d1e000848308fe 0x18c224804709f1 0x1d4c4a7872307e6) (w 0x3024391c0010e8e 0xd123a3c5790afe 0x13e40ee82c90c66 0x42c2bf89a510a2))))) (q (q (q (q (w 0x2a044504633898a 0x18cc4acc89b112a 0x26940ea81db03ba 0x1394273845f0a3e) (w 0x1722319c581098a 0x41452c4a418c1e 0x1b6e16486db14b3 0x8141fe82f509f1)) (q (w 0x1c2c01483cf0046 0x13140cc86db0d0e 0x8c10242f58afa 0x1b6e598870b0052) (w 0x20844148a811045 0x9c4a28658959b 0x6444eb83ac9627 0x1122592c02b060a))) (q (q (w 0x2d6e0ed8b59808a 0x4340ed8b5909f1 0x29025acc71f000e 0xac1bd4a418b5a) (w 0x90e015824286f7 0xd4a4bbc02b12ed 0xac4ca43538056 0xd260158348932b)) (q (w 0x24524b5c02b12d5 0xac4e749158056 0x3e015800e939f 0x52158c02b0561) (w 0xac00c40158056 0x28560158a148033 0x3e257fc02b15fd 0xac4eb40f98056)))) (q (q (q (w 0x2c460158b1093af 0x2d9a3f4c02b0fd1 0xac5ca4b678056 0x23d601588f496df) (w 0x277a3f0c02b0fc1 0xac4c349df8056 0xa4c12382a08057 0xec1638721152e)) (q (w 0x2514618828516b6 0x13145ac874b1626 0xb1c18a4293804e 0x2cc43cf80dc862b) (w 0x1fdc54087ea930f 0x20e254bc19f0fce 0x20dc41f8b139502 0x2d6e540888a96b3))) (q (q (w 0xa044ca4b739112 0xc140c88b250762 0x2e963498b958df2 0x2ed65b98baf8df2) (w 0x6441a786fb0759 0x2ed444887bf060a 0x2d645668bb5952e 0x2cc452c81d506b2)) (q (w 0x158c464874701a2 0x2dd42c08027019a 0x2ef62628a350206 0xc1415f86ab12a1) (w 0x20f444a883b0daa 0x2546312862b104a 0x7545dac3591769 0xa4c0688b3114b2)))))) (q (q (q (q (q (w 0x15fc2c085631192 0x2ef41e488e50af2 0x3342708a3512a2 0x2dd4262810b09f2) (w 0x7545664bbd8206 0x25441498bbd1662 0x16042bf857909f2 0x28d426284e10216)) (q (w 0xa4e06688c90206 0x2ed60668bb514b1 0x10b253cc6bb14f1 0x2de600f87bd16f2) (w 0x3745668bb516b1 0xd1453c873316f2 0x261c0ea81db03ae 0x1cb438b87550eba))) (q (q (w 0x152c2a3888f1456 0x42c2c0857f09f2 0x2dd42b188c90206 0x131414984e30a3a) (w 0x22c43dd475d946a 0x261e15f86ab0a96 0x209441e88951076 0x131414984e30eba)) (q (w 0x6443da42938206 0x275c5d2475d8306 0x2de637c875d16b3 0x56c0b280a710d5) (w 0x27dc27c845908c6 0x1314085874705fe 0x23243cf8b47146a 0x77459889ed0206)))) (q (q (q (w 0x1e7c5a3854b09c6 0x13140ee8b3113da 0x29e14988c90206 0x225441d898712a1) (w 0x13140538825107a 0x2392053c0cd0206 0x59609380610856 0x1b6c0ea81dd1625)) (q (w 0x20dc41f857f0882 0x20ec27285470e46 0x40c053851f09ce 0xa4e26288c9146a) (w 0x1b6c3a681dd05e9 0x1adc229888f0ea6 0x151c39182930afa 0x20ec27284e70a3e))) (q (q (w 0x23240818a35098a 0x14f44614293814e 0x3140af8a5885eb 0x18c41a240c58592) (w 0x28d42628723128a 0x2de20afc8c90206 0x223445087bb01da 0x15fc27c80c502be)) (q (w 0x1d043558b270216 0xbd41498563060a 0x7cc51a851f09ce 0x13942a3852f138e) (w 0x1f4a0afc0a7098a 0x3143a34293801e 0x209428b8819079e 0x139c2a3815f103e))))) (q (q (q (q (w 0x40c26282f509ca 0x29e0538a351192 0x29a062c6ab1161 0x2ae2053ca350b02) (w 0x6620afc397052e 0x6ec34382030bba 0xcac19c86cb13a6 0x223c3a9872102be)) (q (w 0x314405e84f90906 0x232408184c5168e 0x151c51a851d014e 0xa5c2bf862c82bf) (w 0x29a0ccc7bd0522 0x296466a43979472 0x138c0138363134a 0x29c4648103098a))) (q (q (w 0x76c4d24453872e 0x114c1cb80a702be 0x28d422985470332 0x33420afc0a71192) (w 0x7340c2849514f6 0xbbc37a87bb0396 0x1aac297854b064e 0x228453b8a73057e)) (q (w 0x209441e8895111a 0x158c08184c502be 0x28dc5ba80cd146a 0x6661b0873282bf) (w 0x28d4464815f0c65 0x193c60a40a7814e 0xe5e28b897c82bf 0x207c41a86230f69)))) (q (q (q (w 0x1166381873c88a7 0x2cc40ee85790689 0x25bc3fa88c90006 0x28d424184c5014e) (w 0x6a4484820688c7 0xa1402282c705fe 0x2d1c38b8c3103b6 0xf8427c846301ba)) (q (w 0x131427284e307aa 0x118e05388c90206 0x2b022eec36d1209 0xd141e685dd0352) (w 0x13e40eb81dd0906 0xc0828b3114b2 0x29c3fa88c9098a 0x29c2316ca350a3a))) (q (q (w 0x131414286318e0a 0x118c3168a351192 0x18c2319c0a707aa 0x118c3168a351192) (w 0x1772318c0a707aa 0x13e417f848306e6 0x6a4318810d03b6 0x1fd446484c50c66)) (q (w 0x28d4231851d014e 0x23242ee884c8c63 0x75c2bf80a70fea 0x18e43418b470f3e) (w 0x40c2e185c1050a 0x18b451a851d1192 0x131431884e708c6 0x90438a45c3814e))))))) (q (q (q (q (q (q (w 0x941f080dd09f2 0x18b431884e70b86 0x28d426284630a3a 0x29c3fa88c90206) (w 0x90614c88a28207 0x1c142d8863914f2 0x1c1412042999192 0xd0c36a42419192)) (q (w 0xcc42df82410cf6 0x1d5a120c2850532 0x28d43fa85bb197e 0x35c12088c90e0a) (w 0x25bc27189d101a2 0x29c26281030a96 0xcc62a586d68533 0x50c435826d0749))) (q (q (w 0x11fc2448331027e 0x1c1439881d70532 0x29e40d48a351192 0x35c12085bb0b6a) (w 0x138c4b789d101a2 0x29c081854b098a 0x50c0a28c308287 0x34406b82410b76)) (q (w 0x152c4e8896f09c6 0x40e05384c50206 0x14f443485171119 0x40c5708a77079a) (w 0x543d640a7814e 0x2652081c00f0032 0x62c13b41438cae 0x275c5d74241869e)))) (q (q (q (w 0x1fa214cc7c3100e 0xb0461843a58fc6 0x21b2244cab508c7 0x131428b85b192de) (w 0x6444dd82988b6b 0x170e05384c5100e 0x25dc3f0865703e1 0x187c01f892b125e)) (q (w 0x1104431870b0106 0x23242d787f512de 0x50c1d5462d856e 0x35c068862c8287) (w 0x170c26281910eba 0x18b605388cb0dee 0x34009896f0ed9 0x145c5ac8631802e))) (q (q (w 0x131437b862d074a 0xe9606680a71196 0xec41d9834d06f5 0x26541bd83ac8c5b) (w 0x18b631682a3055a 0x11021d2c3a51185 0x1fe43fa84e50912 0x18ce46480a7098a)) (q (w 0x15bc48c89c90eb9 0xecc1a8837a8dab 0x1c8e15b86db8762 0x1ed439ec7e30dee) (w 0x1d0640f88c301b2 0xe5e262839709c5 0xe5c06c896f0f5d 0x1be42d784c513be))))) (q (q (q (q (w 0xec4318837d056e 0x1d0437c84c5056e 0x1b5446187410a2e 0x158c1d286330ade) (w 0xc242b7857f0af2 0x15bc2b183a50c66 0x22421cbc5790afe 0xe5e2b783970b6a)) (q (w 0xe5c262896f11c9 0x5414943978ade 0xab41bd42938032 0x170a1d2c3ad0766) (w 0x29c2b188cb0ade 0x201c28b88008b6b 0x1fe4464856f12c2 0x204427284e30b6a))) (q (q (w 0x1f9a2dac0a7098a 0x170e0d0819d17fa 0x18c637c819116b1 0xc9c27183c70f25) (w 0x7143558bb913fe 0x18c4262856f1112 0x158c18480cd0b86 0x18ce06c875c8c63)) (q (w 0x1c40f846d59232 0x1d06113821f1452 0x186c1bd81c10c7e 0x1bdc18488210f8e) (w 0x1d023a3c37d056e 0x1edc0e0863f0c36 0x1bdc184834906f6 0x87a3a0c37d056e)))) (q (q (q (w 0x6740cf87e70c36 0xec43a380d90e82 0xadc2b786d50766 0x16d431883090dee) (w 0x7045fb4631872e 0x1fb44ca46d58c36 0xc9c3c94741838a 0x1aac5dc874793fe)) (q (w 0x25844144793838a 0x224428b886d0f26 0x226427183c70ade 0xe5c26280cd0c62) (w 0x230c2da83091192 0x1aac3a382e68b6b 0x1ba2318c8cb038a 0xd4c34c869f0cae))) (q (q (w 0x1aac5d4885305da 0xdcc4604747838a 0x1c143b2832f0e62 0x34c1608463185e) (w 0xf1c01386311026 0x20ac26280cd09c6 0xe5c41b80a70ff6 0x1da21cbc8c30b6a)) (q (w 0x23ca2dac00f0032 0x241c37946318d12 0x12223c9c69f0596 0xcdc36b4489898a) (w 0x1fb633f82d88fc3 0x269452c8cc709f1 0x21ae22083630216 0xe5c2bcc57f0af2)))))) (q (q (q (q (q (w 0x131427180271192 0x19fc42848a39186 0xe5e1cb88a3199a 0xe2a451c61317b5) (w 0x230e16c8765048e 0x232e19483330e65 0x1a4a3f6c7ed0da5 0x1ffc41448e58c8a)) (q (w 0xa6614c87fa91e7 0x1f141a786f916dd 0x3fc0b2490781da 0xce4399416589f2) (w 0x151c515838d0fb2 0x24ae42882c71213 0x248c0c083630f36 0xc1c39e494582d6))) (q (q (w 0x5cc484473d8f6a 0xae430f82249213 0x24243cd807d0a32 0x269442881d5058e) (w 0x251439e883506c6 0x232427884dd0f6a 0x152c0538807060e 0x1e3239ec56f072e)) (q (w 0x2144163890914f6 0x29c297856306c6 0x25144808298928b 0x29c3d380ed030a) (w 0xe3214cc54b0ac6 0xd8c49549458656 0x6140c787ab0f0e 0x24ae2a5816b0322)))) (q (q (q (w 0x228e35581c51145 0x1e024a8c3c712ca 0x2c05c8a1d00b2 0x2d1c24a84b10c9e) (w 0x203c030801f024e 0x20e4357895109ce 0x5941f583f307e2 0x20bc46484c509e2)) (q (w 0x145c37a85a5093e 0x152c183890701da 0x7c41341658a5e 0x151c28e83cf121e) (w 0x1e52407cc13072e 0xb1c484880f14f6 0x5941b188510af2 0xa6408584c50a2e))) (q (q (w 0x14bc2a3892b0ade 0xe5c464873d0ac6 0x18b637c862c82cb 0xb1c484880f11f5) (w 0x1eac1b188510af2 0x24ac0b287a50c5a 0x151c0858299060e 0x15bc1cb84c50a96)) (q (w 0x24820b2c73d1192 0x1be43914299834a 0x203c16389088af3 0x120c435836310a2) (w 0x14f428e84c509f2 0x18b608583970a8e 0x207c40a85171032 0x204c39ec3970a7a))))) (q (q (q (q (w 0x1f1c05387f90af2 0x207c2a587a9030a 0x1e560b283970a7a 0x1e54053873d1201) (w 0xcfc2ee416582ca 0x1224460891106e6 0xabc12145dd8882 0x1c740dc473d854e)) (q (w 0x14742bf85dc8f2b 0xe5c2eec5471192 0x1bec5b7416582ca 0x61407687c5069e) (w 0x1774414480f8612 0x2044297883f101e 0x1efc29e8891014e 0x17760b283970a96))) (q (q (w 0x216c28b862d10d9 0x5941cb853d1122 0x19d20b2ca350bba 0x1ae429043978cae) (w 0x18b624f842c8bbb 0x23e2407c26b05f1 0x542da4827851e 0x21ae13881e48b6b)) (q (w 0x90247ccb3114b2 0x23d411342418df6 0x23ee0e28b2d0c3a 0x241e0f380710439) (w 0x242610e8ced0449 0x592495c3cf18dd 0x93c16c416593ca 0x1b7c62f838a92a3)))) (q (q (q (w 0x25f625885a492c3 0x108a4c3c7290ead 0x3345bb445b88b6 0x26ee57084e7112a) (w 0x226c1e688a31129 0x20343148627157a 0x27261e380a702ca 0x26ec4e4851710d1)) (q (w 0x1b4429e8327111a 0xafc41286250d9e 0x18a4262862b0d0e 0x2034412830702ca) (w 0x2e5a053c165014e 0x29c31484c50c56 0x65c2f840a782ca 0x9e4128845882cb))) (q (q (w 0x194e32985ec832f 0x1a4a4ddc56f177d 0x50e37b82b70286 0xb9a4e4c4710b95) (w 0x19624ebc0ed06a6 0xe423846598096 0xbb401cc5cf0b96 0x178a238c6950d32)) (q (w 0x18e432f49df83c2 0x287624f8b5093db 0x28ae31e83d90b99 0xe251bc5631755) (w 0x173a538cbb913fa 0x196255cc6890d2a 0x13e445682fd0906 0x13cc4ad4659898a)))))))) (q (q (q (q (q (q (q (w 0xd6c1cf44f398b2 0x256e13e81f0873f 0x2b062a385351209 0x18ea524c3271491) (w 0x7442cd4ae1995a 0x62e0c5857883a3 0x15e60c183490765 0x87a394c72918b1)) (q (w 0xeca589c19d033e 0x1b2c2724b2782d6 0x1c8e0c187228d97 0xfe61fc83f71811) (w 0x8220ccc35b0331 0x12342d24b51851e 0x12a45044b598926 0x2de6614879096ef))) (q (q (w 0x19c2495c3b71255 0x181c4444ba58c8a 0x2bec44c4baf900e 0x1f5c041892495f7) (w 0x197632e85ec924b 0x2ed641086070ff1 0x28d25dec3091249 0x1db251ac4f11702)) (q (w 0x2efe00c800f002a 0x29c618181c514e1 0x1abc121802b0cb9 0x193c3288a6c8cbb) (w 0x1a2c099852c979b 0x19445cd452d8d1e 0x2a9e2fe8aa69737 0x167a5c4c60f1711)))) (q (q (q (w 0x69c16c4bd18946 0x2fae031820697b7 0x2c225fbc0ef1815 0x18645154b098b16) (w 0x2e6e30a8b9a9457 0x2d1a4a3c3bb128d 0x18041924b479192 0x2fe64648c50864b)) (q (w 0x23ea227c3b9089d 0xc2439148fb8606 0xede1db894e8e47 0x2c921a2c3b90689) (w 0xc0c0a1494f8df2 0x1e4e34c87928287 0xfe2238c68908e1 0x1aac53843b98772))) (q (q (w 0x294635b8a5087f3 0x1d02538c1e1153d 0xc47c47418606 0x1d1e183874691f3) (w 0x2b4232cc8c70cb1 0x11422748c78bf6 0x2a7e1a08c68889f 0x139a3c9c1a10f25)) (q (w 0x1dec3254ad1879a 0x2c961418a808ef7 0x202a5fec8411001 0x302e4cd88090bf2) (w 0x305e40386011115 0x21045fe86051011 0x2044300889e97fb 0x10bc23483e49867))))) (q (q (q (q (w 0x31460ea89a4885f 0x16b45c4825b183d 0x1cf44b4865c98a7 0x23be477888a8cbb) (w 0x1faa4b4c3271299 0x219a62ac7e70bf2 0x224a62bc6050bf2 0x315e62b88650bfe)) (q (w 0x68c3fb864f1409 0x1d3c1fe4a05833e 0xb7c0da884498c7 0xa4457b44fd89fa) (w 0x16b4308893a908b 0x30b412f81d295ef 0x9fc1214c2d843e 0x31a62d68c9a98cb))) (q (q (w 0xcb6196833d0e65 0xb6a19ec46907cd 0x12c27d4c6b8586 0xefa636c10d05fa) (w 0xf7c22a80150032 0x69c00243df87c6 0x1646482c1035a 0x163a098c1310031)) (q (w 0x13da1f1c443088e 0x1c5406f44438996 0x7c223c8c90dfe 0x31d62668c7898df) (w 0x31de1ba81d712a5 0x10242fa849b00bd 0x39407987ce8813 0x3ce0868a6a81cb)))) (q (q (q (w 0x1c2224dc73515d5 0xcb619680cf01aa 0x294a535c2c11475 0xdcc3934a5381aa) (w 0x2a6a63ccc6d15d7 0x2ef43e14a9b8582 0x1854249840e977b 0x67c0d18a050bea)) (q (w 0x20c4974c918026 0xc241d54c938612 0x183c6294c95856e 0x325e0858cba98a7) (w 0x13ec64b83f11001 0x12a44334c9b8216 0x7744f1479d8f3a 0xc0c0de82e893c7))) (q (q (w 0x8d411c8380993b 0x8d411c837e8703 0x32862c28baa86ff 0x18240d783d10b81) (w 0x32be26588a8995b 0x1e6a63dc1dd18f5 0xa3c4d94cb580d2 0x214434289f69367)) (q (w 0xa143844cbb8216 0xb0c162802713a6 0x28ec41682df0d0a 0x32f630381ad1522) (w 0x150e25285430b41 0x27823bdc77b07f9 0x5c43df4cbf8f3e 0x33164b886749987)))))) (q (q (q (q (q (w 0x1eaa4dec5631379 0x31d42234cc7973a 0x1f1a667c56f1997 0x3d42774b15962a) (w 0x3356037812699a3 0x192a558cab11141 0xd12325c6dd04f2 0xd1627a84f70092)) (q (w 0x338e0cf8c930fad 0x6740cf8b930f15 0xadc00b800d0026 0x336e0828cda9727) (w 0x33a631388c71135 0x2d4e397827516a5 0x33a667488c713d6 0x111c510c4cd1441))) (q (q (w 0x1a675c3f118fe 0x8c03587111442 0xfc463f84230856 0x1a6c2fa406b9192) (w 0x2ae05583908e23 0x20da395c74f0e55 0x18144174a218c0a 0x18143db4ced906e)) (q (w 0x20e42ff882e99e7 0x227c2ff886c99eb 0x208c2ff881899ef 0x55c0ad88b499f3) (w 0x2d3267dc3910716 0x664398870919b6 0x158c6474cfd86b6 0x177e32285df0d26)))) (q (q (q (w 0x33fe4e682f70bcd 0x1cda680c0bb088d 0x1e1a39bc29f0e06 0x20423c3c17d02fe) (w 0x149c2ac4d0386ca 0x22540d68a908a4f 0x20945af883a9523 0x18a43138c669a0b)) (q (w 0x19463288a1898cf 0x32da50cc6fb1789 0x14e42234bc583ae 0x23243828757111e) (w 0x32de230863a8a73 0x2d3c23f868109e9 0x17ac02e81ee9a0f 0xa0c4f44d098bda))) (q (q (w 0x342e1e68aac93d3 0x3436402860710fd 0x343e24680150821 0x18761ed861d0b99) (w 0x344632d84071829 0x88224cc4990141 0x344e0e385cf005e 0x345643c805d1501)) (q (w 0xd5a5edc33f17b5 0x11020a3c1470636 0xa545474d178a66 0x2664550873e852b) (w 0x2a3e28687ce8e7f 0x3466284876f0a7a 0x15f418b813d0a99 0xbc432f8bcf0aee))))) (q (q (q (q (w 0x1d6c00d413d814e 0x14bc29e85450ede 0x197e45387808a9b 0xc9c3adc36317e5) (w 0x346e0538832914f 0x2b9219ac33516f5 0x68c2f84b7b8606 0x1f7c3598403033e)) (q (w 0x16342c582929a3b 0x2c4e15b8b129a3f 0x8ca690c74d0e61 0xfec4a3874b062a) (w 0x2a9c1258202862b 0xb1c11943fb8352 0x1934551877905fa 0x327a18ac0a7062a))) (q (q (w 0xbfc17c80450186 0x7745388cdf064a 0x1fc43e88aa7862a 0x134458285a9014e) (w 0x280264fc7c903ba 0x1dba500c1a3033e 0x23a45024d238a12 0x68c35985ed0c8a)) (q (w 0x34963f58363033e 0x68c0cf801302c9 0x349e4e287f682cb 0x34943ef81650d5e) (w 0x4c00687eb0f02 0x1ab41774165802e 0xcdc19d87c711e2 0x1dbc0ce81a1064e)))) (q (q (q (w 0x34960098017001a 0x1ad4379835918e1 0x265c36984f509f2 0x1e0c35785f507d6) (w 0x1fac0068013002e 0x13d2694c19f0346 0x116a265c4cb0a3a 0x185c3e1445b88be)) (q (w 0x1fc43e8875313a6 0x23c43568a3c9a57 0x5f42ca85990f8e 0x1bd43b487e3197a) (w 0x18d454b86170cea 0xe341478d2b0736 0x29c692876f0716 0x132c3e8845b0a5e))) (q (q (w 0x1e0c35785f507d6 0x17dc0cf81a30fd6 0x166600680170026 0xe440ad815709f5) (w 0x116c2cc835d1a56 0x124c2468d290996 0x1e0c35785f507d6 0x34943f581a3033e)) (q (w 0x29c00680170026 0x1db44e2847b0bee 0x3400b878102ca 0xb1c09e435d8026) (w 0x29a412584651a56 0x1b442be8577071a 0x2314476836517ba 0x17d435787f70d6e))))))) (q (q (q (q (q (q (w 0x29c692835d081e 0x1f440d1819f0fbe 0x343f587810fe2 0x5942fb80170026) (w 0x5c0068d22827b 0xd8c3c0435d8026 0x166600b8013001a 0x22dc51ec50d0fc5)) (q (w 0x34a66398a3c997b 0xe3c2d089551a55 0x5dc2b485731542 0x16646948a3d0a7a) (w 0x1fac3c0813d06ba 0x59400b8013001a 0x5961b285e8827b 0x1fdc2868a630fc5))) (q (q (w 0x1fdc1b2813d0c8a 0x5c009800d0f02 0xd763f5813d0c9e 0xd743ef864f1a4d) (w 0x3400b8781027a 0x27b209ec7eb0026 0xd7c1b486d108ca 0x23a435b88c511c2)) (q (w 0x349457b876b140a 0x185468e80a70ede 0x674009800d002e 0x23a21aec7f10fa2) (w 0xd742fb8a0506ca 0x3400b87810fd6 0x34721aec13d0026 0x19141ae435f8c2a)))) (q (q (q (w 0xda62018a0086bb 0x1fac1b489e50fbd 0x1abc30a85ec86d3 0x4f41ae83690f06) (w 0x5c0d1819f0fd6 0x1dba09ec013001a 0x17dc053835d8a2a 0xda6009800d002e)) (q (w 0x33f40b5821b185d 0xe443d280d3004a 0xb045a5894d0716 0x24419b8a171222) (w 0xa3c15c87d306aa 0x20c4928221060e 0x180462a87c31456 0x14543ed84c5014e))) (q (q (w 0x8fc0cf819d046e 0x4f42ea87f10fa2 0x4c00680170f02 0x249210dc369082a) (w 0x29c30087c3023e 0x24443e9423f882a 0x33411f8d250b56 0x1e0409e83690436)) (q (w 0x86e009800d002e 0x30fa11fc0a70fb5 0x1f8a1b4c1a3033a 0x26a42b684038a26) (w 0x231c31c86490c8e 0x119431a83690ed6 0x1adc46286d10996 0x34941f887f10fa2))))) (q (q (q (q (w 0x4c2ff80a70ede 0x1f0a2ccc00d002e 0x10ac03081fb0442 0x6741478673093e) (w 0xfc431a8cfb033e 0x27ac32280a71a4a 0x1d5a2d5c5ff118e 0x27dc27a848719b6)) (q (w 0x1b441e8867d0d72 0x231c59e85ab155a 0xfc43f887d10b52 0xf462ff80a71a4a) (w 0x2d3c55e8b530bc9 0x108c33d86b908b6 0x18d41e386d10dae 0x1f9c35483690b9e))) (q (q (w 0x68c0ce859907a2 0x1dbc1f887f10fa2 0x4c2ff80a71a4a 0x279a1e8c00d002e) (w 0x179427a8275090e 0x1adc35c845b157a 0x1b4436b867b0cfa 0x17fc1f887f10fa2)) (q (w 0x1da40fd8cfa8b33 0xf1c21483d10c36 0x34942cc86350ba2 0x1f9c35481a3033a) (w 0x17fc1f880a70ede 0x86c3b68781027a 0x16ae00b8013001a 0x1a426585931519)))) (q (q (q (w 0x1a043b486d309ea 0x16ac2f2861b0cf6 0x108c214845d1a0e 0x166431a85d1078e) (w 0x68c0ce87e70d52 0x34941f887f10fa2 0xf442ff80a70ede 0x1e0409e821b0eda)) (q (w 0x1666009800d002e 0x349436985930805 0x4c2ff80a70ede 0x33a2201c00d002e) (w 0x16ae2ea86b70d72 0x132c31c89a919d1 0x16ac36986d10806 0x17543f887d11a0e))) (q (q (w 0x2cf40538d2507e2 0x231c4f582750b52 0xc1c5fd44038bfe 0x1cca265c19d0342) (w 0x16ec0d987090736 0x8c675894d019e 0x132c3e984fd0846 0x100c21580430c42)) (q (w 0xfc41e885d50b5e 0x29c69287f10ede 0x231c4f582750fa2 0x86c3b685ff0b32) (w 0x3400b8781027a 0xfbc21140438026 0x348c3c2421b969e 0xe6e0098017001a)))))) (q (q (q (q (q (w 0x1e121e8c28f1269 0x24ec3eb44038a12 0x68c0ce85f70bfe 0x4c32f801a8997) (w 0x13f6193800d002e 0x9c17e8aa317f1 0x308c272867f0cf6 0x166629e89970da6)) (q (w 0x342d5c50d0f09 0x16643f18013002e 0x18040ee84fd0276 0xbb419383070ed2) (w 0x4f40ce81a105de 0x343e380430736 0x249227ec0170026 0x17fc30087c3060e))) (q (q (w 0x28e400d45998bee 0x343e3878101da 0x2c7a2f4c0170026 0x5c287876d1a32) (w 0xbe232fc013001a 0x1c140cc8ad1017a 0xfd43ab8753128e 0x1fc43e88cab167a)) (q (w 0x1f5a05ec4d10b52 0xfec05e89258a1e 0x1da40ee8cb1160a 0x1dac2d4865f060e) (w 0x1e142f484fd0d56 0x4c00680170f02 0x1f1c2cc80430736 0x163422a40bd827a)))) (q (q (q (w 0x32e43b444fd8b16 0x4c0068781027a 0xcdc48845e9802e 0x1c240f189b88cbf) (w 0x232e3f887d11196 0x6e40f187a305f9 0x1f4439887210e0a 0x1ce414f47a38fe2)) (q (w 0x78c38281731277 0x1e8c1ad8953071a 0x17a40f987d1048e 0x34c06d88cb129a) (w 0x4f41608b4b0cbe 0x10c05e839b0f02 0x24d400b8013001a 0x197c06980db1196))) (q (q (w 0xe6c3c0813d1696 0x4c00680430582 0x1042021c0bd002e 0x4c22a8b090a1e) (w 0x48e0698122817b 0xe6e0f183f50bcd 0x241222ac4c909c9 0x1f4434084c719be)) (q (w 0x93464385e98fe2 0xb0448882dd061a 0x232e2ff842a85bb 0x132e2ea84cb18a9) (w 0x10d60d1819d0869 0x2ef249ac3410035 0x17dc2ff89a98c02 0x1f5a4f3c043014e))))) (q (q (q (q (w 0x177c4e683f10a2a 0x23043c182fd06b2 0xb043ef89e50216 0x5c006876f0996) (w 0x338c3e145df8026 0x28f628387d693db 0x298e0cf819d15c9 0x14343f18c291725)) (q (w 0x177a556c0430612 0x5c006876f0a12 0x1bdc02145df8026 0x1bec3f14ae58bbe) (w 0xe743e18aad0aea 0x249457287f706ee 0x1e0a492c5df0086 0x24943ef89e50dee))) (q (q (w 0x5c00680430bbe 0x56c2d049258026 0x143c3c2415b8b36 0x3449289e7155b) (w 0x1412572c013002e 0x1a4c34e86550822 0x1102208c6b10dda 0x2ad44a385310bba)) (q (w 0x1f8c22b82dd01b6 0x58c208858709fa 0x1f4407f810702ba 0x1db42ff85d50fe2) (w 0xddc3c186f706b2 0x5760068013002e 0x60c48880d90035 0xadc64a83b1064e)))) (q (q (q (w 0xbf40ee87c30612 0xddc3c186f702ba 0x1e14160804306b2 0x34572892513ce) (w 0x29e20aec013002e 0x6cc0da87a3128e 0x342c5c6842d08ba 0x1dac03085a9079a)) (q (w 0x2c4c15b861b043a 0x40408381e10612 0xe7417d89530f86 0x1fc40cf819d02ba) (w 0x17fc49282c10086 0x5c0068ae50eda 0x28f43b7415d8026 0xb76009800d002e))) (q (q (w 0x104602185f71351 0x1f6c4f38cbd0f09 0xc140d0819d17f6 0x5c009800d0086) (w 0xc9c4cb44fd8f8e 0x1e8e0668b1509ca 0x32143f385c30d56 0x1f6c28687e30a7a)) (q (w 0x1f1c021830517f6 0x13923e8c1a1033a 0x1e8c1764925932e 0x1e8e3e3819d0342) (w 0xf5431c8c9f13d9 0x14f41938c230dae 0x5c355876b0fea 0x1f6c2cc8013001a))))))))) (q (q (q (q (q (q (q (q (w 0x674021830517f6 0x17a418049a98342 0x29fc0f181070686 0x6c4a38685132e) (w 0x33407683d509ca 0x1fd44d482e7148e 0x14f43d186ab0ed6 0x166427e87d10fe2)) (q (w 0x2fec3ed89e70f0a 0x5743e38043060a 0x5c00681a1033a 0x142c3f143018026) (w 0x1e143e887d70602 0xc145fd87db13ce 0x6740ae87c70086 0x4c00b800d0342))) (q (q (w 0x11f41de89ec82bb 0xb7429e859b0902 0xb76208815d0086 0xb743ef83f7191d) (w 0xb760ae857302ba 0xec2180c5730b35 0xd640c686f70576 0x1da4034839d0f16)) (q (w 0x5c465806114c6 0xfbc2508013001a 0x1046021815d05ba 0x1f4427ec9e70fbd) (w 0x10443e38bfb0fb6 0x104616e819d0342 0x17fc2f0867b194d 0x1fdc32382dd07de)))) (q (q (q (w 0x2aca16ec15d0822 0x7741de85e30906 0x177c3e944118c8e 0x1f7c4f3876f17f6) (w 0x6740d086f90a1a 0x3402182dd0fc6 0x23822ccc013002e 0x1fdc32385ab0afa)) (q (w 0x5c16e87e30b32 0xb760ae8013001a 0x1da4300841102b9 0x3402182dd0612) (w 0x1f6a208c013002e 0x28ac21a80bd09fa 0xbf458280ff0fce 0x57423d85d5033a))) (q (q (w 0xb04184876903ba 0x10c16e83050fa6 0x4c00b84110f06 0x19d227ec7d7001a) (w 0x2f415d84b90c7a 0x1bdc03487850f16 0x121c340842b09ea 0x3fc3f386450902)) (q (w 0xbf458285e70bca 0x10443c184fd07de 0x1f4c0ee86010582 0xb7418483050ed2) (w 0x5c2ea815d08f6 0x2f60218013001a 0x5763e38b2105dd 0x178216ec0bd0f59))))) (q (q (q (q (w 0x3472208c5e31682 0x6743088af7047e 0x10ae2998b28847f 0x57227ec53d1321) (w 0x68419383370676 0xb720aec19d0026 0xb760098017001a 0x6740d0830517f5)) (q (w 0x15f631a895c8343 0x16662a5899713a1 0x10c18280ed1645 0x2d6420745df833a) (w 0x114428688fe8bc3 0xeca2f4c4450896 0x13ba3b4c3ad122a 0x1ab429785451642))) (q (q (w 0xfb44c381e48f47 0x14cc2898bfe83cb 0x1fc63568cd08fa3 0x1b04361865d1829) (w 0x2eac32786170d36 0x19f427c465d8dea 0x1b3c33e896e9197 0x261e07a8b8491ff)) (q (w 0x1e124d4c54b163d 0x1e124f3c07500de 0x1b5a4f6c07100f6 0x26b451d4a2b8676) (w 0x28f65c08b0a935b 0x21b467b8aa313ed 0x216c2d7861d0eca 0x2e2230ec89f03e6)))) (q (q (q (w 0x21b2531c6a90c6a 0x17941f88ab38a2a 0x298c44f8c3303b2 0x228440881ad1132) (w 0x694369867b10b6 0x13d20ecc6d7049e 0x226431b83b91702 0x13c4450889f0c3a)) (q (w 0x1ae433e867b0cfe 0x18d412781a50da6 0x35406781d90dae 0x21ec3f682d117ae) (w 0x15141a08a7f153e 0x1d2c60681d08773 0x1c14003875718b2 0x16e42dd86371862))) (q (q (w 0x1e2ea885b1142 0x1c44c86a918d1 0x35406781d90772 0x19f435c81a50c6a) (w 0x1fb436b8bd70cfe 0xd0453f86d310f6 0x1e1688545153e 0x74647c872918e9)) (q (w 0x1efa0ecc8dd09c5 0x15042d043b98a8a 0x101c32845b9894a 0x19461608be48c3b) (w 0x21ea394ca07113d 0xcbc5e2474b8a12 0x21b41ed8a4091bb 0x7cc3548c330c16)))))) (q (q (q (q (q (w 0x12aa47cc81115f6 0x12ae2d0859d08fe 0x221c28987f31121 0x221a531c87b0e96) (w 0x144c43d4ae58fe6 0x2e0461487a095ef 0xcbc5754afb80fa 0x22d46028c6d067e)) (q (w 0x2e04160894d1182 0x3fc44381f31142 0x20a428a886d034a 0x2c2e41f8891007a) (w 0x21b45858afb024d 0x1efc07781830a2a 0x224401e8829000e 0x1d2c443830915ee))) (q (q (w 0x2bee531883f10f6 0x167419781750541 0x814297826b0fda 0x96c47c81510412) (w 0x73c3df824504be 0x2284168800704ba 0x1efa12ec811034a 0x32445888f993ea)) (q (w 0x1e84037878301d2 0x1ab428a886d1852 0x18441f825d1052 0x3cc03384468193) (w 0x97447182c118ea 0xc144368829000e 0x2e0406481270a2a 0x2044531883f034a)))) (q (q (q (w 0x1d2c443887b15f6 0x3cc66740c99122 0x20a400388e30582 0x740168127060a) (w 0x298c41f81a50192 0x221c4488afb1022 0x1c3df401d8e96 0x1d2c443890301de)) (q (w 0x3cc63740c990f6 0x238c160825d18ea 0x204453181a51702 0x221c00380c915f6) (w 0x1d2c005887b0e96 0xea41658b10800f 0x23e4182834f1162 0x2e0445e82fb06b2))) (q (q (w 0x1fdc00388290d5a 0x221c43d8a63107e 0x32400e80ff0e96 0x28f43df40079122) (w 0x2244003816b0306 0x2bdc531883f0e96 0xc0c15b821e800f 0x760b98bc08017)) (q (w 0x1682064c6f51555 0x1cca12ec53d12aa 0x186c33c474b961a 0x43c3e949f58c7a) (w 0xa241214a3d8222 0x2bde03183fe94c7 0x19e433b826314c5 0x5641784a638632))))) (q (q (q (q (w 0x2c2e034832495f7 0x1340514b158f1e 0x19d405980b70caa 0xdec1be826304c2) (w 0xaec0c683b30762 0x2ce1638bc4809b 0x2e92130c1830db5 0x2eec1d746db8c6a)) (q (w 0x1a9c29586c69643 0x279441443238646 0x23844f884f48a57 0x15b428b881e8d8f) (w 0x12141ba877a93e3 0x13d447082f1021a 0x206426289f1115a 0xdf436086ea89eb))) (q (q (w 0x2c1c32781ef0526 0x1abc5b38d15174e 0x16b427a8829159a 0x182c30088191046) (w 0x29c2fb8607176a 0x207a27ac1f30f8e 0x143c40e477b8a1a 0x208a583c4f513e3)) (q (w 0xa3c5b382bb162a 0x14f410a4b158f8e 0x2c8e24f84b90f1e 0xc4c29080bb0a3d) (w 0x1c0c39686ff0a62 0x1c743928a71048e 0x106c2248325040a 0x182c4128815079e)))) (q (q (q (w 0x1c12189c3ef03ba 0x139c3ab879f0176 0xfbc17c831314ba 0xe6c341867b0d02) (w 0x7742f18c110bce 0x19d4322864f1046 0x209440a88210c7a 0x1882189c4570c16)) (q (w 0x19d4224c6790c9e 0x13409280b708f2 0xf345bb878f031a 0x1dec59183130b5e) (w 0x13d440e81f30f8e 0x2c1c40c860b162a 0x1b6c685404d9052 0x7cc41186210f92))) (q (q (w 0x23fa189c5af1032 0xa4c29e84b3141a 0xc4c3278bab0d82 0x182c1e68b770f1e) (w 0x183c33843139032 0x1d8c17f44b38c9e 0x19d41ac86c11a1e 0x1ac434986e90ba6)) (q (w 0x3fc1f58b088a3f 0x195460885e70526 0x208c0ee851f0c8a 0x2064305863f0966) (w 0xc4c3bd44b39a3e 0x347c57f84b31042 0x2c1c40c8b15009a 0x207441486b10f8e))))))) (q (q (q (q (q (q (w 0x24c2ce404d89ea 0x12ce25a8b6c8627 0x187225ac2cf0195 0x18f452044f58d66) (w 0xddc2ba88ba8a3f 0x14bc01b84ee8a43 0x18d431f895d039e 0x16b43548a410b9e)) (q (w 0x29c40d40378c1e 0x14342898531903a 0x21e468a840e8c3b 0x13245e282fc8db7) (w 0x1bdc5d547638d0a 0x22ee0bb88128ef7 0x1b7a47fc3ef1255 0x2a8c5a64a0d86ca))) (q (q (w 0x154e2ba85529547 0x1394583c027076d 0x310c3d44b1589c6 0x61e15d81869647) (w 0x6ec1e7802509cd 0x267e1e4899e8377 0x1b8227ac60f09e9 0x1214211464b8c96)) (q (w 0x2ca62b884a10dba 0x14125a0c61d103d 0x1141ff4115822a 0x166a5a6c423085a) (w 0x2d4e2b88b4f8942 0xc34367819711c1 0x65e35b82f1118a 0x187203bc07714cd)))) (q (q (q (w 0x7ac40f851719f2 0x1f1c15b857894cf 0x127c0354b598612 0x3ec3c782b5016a) (w 0x1454467881d19f2 0x4ec07e84dd0a12 0x154004801103e6 0x49c53381eb1046)) (q (w 0x2db6184805900e2 0x143c40e86f70a55 0x132426388fe8a57 0x2b6427284eb0bca) (w 0x14ac40c8cf90a7a 0x60c09380cd11e2 0xc2401f88250f52 0x208c02c81d500e2))) (q (q (w 0x2062295ca6703d6 0x2d844f848ff81f6 0x299c5b6816b0a8a 0x6343c788ff0a56) (w 0x14ae533852b16da 0x6343c7850f11fd 0x207247fca6716da 0x299c47f89f1973e)) (q (w 0x23fc5ac87a891ff 0xec2295c1e70a56 0x2d6441482a315a6 0x60c18487c70e46) (w 0x8d4151890891ff 0x14ac03883090012 0xea456988289213 0x60c18482b70dee))))) (q (q (q (q (w 0x1f1c484834911fe 0x17dc49648ff8f52 0x23fc40f861d1213 0x187629580710612) (w 0x14ac03883091211 0x24264f8861c91ff 0x444093850901f9 0x2d0207ec0090022)) (q (w 0xc2447f80fd1212 0x3f630e813b00e2 0xc2407d892f1031 0x3f448c818d0f1e) (w 0xe0c038852b0c3a 0x14ae3588afe81fb 0x187626285651629 0x23fe15d86fb19ad))) (q (q (w 0x241210ac4a90429 0xaec05b49098ad2 0x262c3c74919831a 0x24be66f86de925b) (w 0x2ada4c5c249071d 0xc7c63249f18dee 0xd423983e494cf 0x206407687ae806b)) (q (w 0x1ba4361873c88e7 0x95463246c38cee 0x1a2457942558632 0xe1c17f473d8d1a) (w 0x33a255bc32503ba 0x9e40734af38baa 0x148c178864b0d7e 0x2c3a291c6b70aee)))) (q (q (q (w 0x1b12207c40f0926 0xcec3d844db89b6 0x1aac5c345779062 0xb6419b89be8d8b) (w 0x2bfe0b9879a937f 0x1722587c777196d 0x26dc3d943df87be 0x1eba58ac86f103a)) (q (w 0x1e9a5a0c85f136e 0xf7a4dbc803136e 0x14d42ee43df8d52 0x147449f45dd898e) (w 0x1b8436f826f090e 0x2d7c2328a730716 0x1b8619b88c50d6e 0x1b5c136845d1209))) (q (q (w 0x2e445508391071a 0xff4395886a96b3 0x1cae33f893687fb 0x214c2f681e906a5) (w 0x71401c84711752 0x185c18385ad0d56 0x258423288d090a7 0x147435b88c50da2)) (q (w 0xbc424386b70da6 0x1a14084446591d2 0x18144a186d090d7 0x234633e86390d02) (w 0x127c3c582bb17a5 0x2da4211806100d2 0x1f5c3e180a3079a 0x17dc30b83eb080e)))))) (q (q (q (q (q (w 0x28143278a011576 0x1b6405e87eb152e 0x68c009800d002e 0x185450241a386fa) (w 0x1f1c460840292c3 0xd6436c88f70342 0xdec009800d002e 0x2db650282dc9403)) (q (w 0x68c3ef80a70bee 0x68e1bd86d91402 0x57419b86ad0f8d 0x18142ff8a9682bb) (w 0x29ee0c48a7a9403 0x16742cf853315b5 0x13643e94adb8e0e 0x317c53480e68fa7))) (q (q (w 0xe2c12586d081cf 0x9e44704a698672 0x12625c3c2f1170b 0x1ab44854499850e) (w 0x2e4e1a68c9c9217 0x2da2259c6190965 0x9545314b698c0a 0x12e02583fc84ab)) (q (w 0xfea1fec6270935 0xf340ec43fb8bfa 0xa6c118829483b3 0xa561dd87628463) (w 0x32214dca7716b1 0x18d45f343bb8976 0xf1c27087e10fda 0xac005449b866e)))) (q (q (q (w 0x16b436281c5165a 0x139453b8b068017 0x1894682402b89c6 0x1d8e31a8a408bfb) (w 0xd1228fc3d90a3d 0x2b5a2c0c5811562 0x14d411d8bf5168a 0x21e2531c4c5087a)) (q (w 0x6400a800f0782 0x9f46844a6d94da 0x3282583c6730bda 0x16025a2c6f50d82) (w 0x2d6635b8ccd032a 0xe3a5d2c6350579 0x2b5a5ddc35902e6 0x14d45fa8a630b6e))) (q (q (w 0x2d9c0644ad7814e 0x25b413e85ec977b 0x2b3a13ec6af0d36 0x12dc5df8a6d0c0a) (w 0x193c5a282590962 0x8dc37a86d90bee 0x240178b4894db 0x70433c84b707ca)) (q (w 0x315c157863f0daa 0x17dc11a8a6d149a 0x28043eb46d58dea 0x2ff4592896c9403) (w 0x193c32e8bab0d26 0x197637a86d91402 0x2f2a536c4b10939 0x19bc33b863d0416))))) (q (q (q (q (w 0x542d18bde959f 0x1a545368acf096e 0x15418f86e90d12 0x90c4b6800900ba) (w 0x174c26e828303e2 0x26fa02ac6f50d26 0x5422d1c2c10a9e 0x4d447180cd030a)) (q (w 0x168c5ef831f06aa 0x2ae40d281c519f2 0xf9404886c10dd2 0x12c425b84bf002a) (w 0x197462b8a4d0bee 0x1bd434981a30ba6 0x29c28b86d515aa 0x46004801109ba))) (q (q (w 0x52209ac5a317bd 0x157c47180cd030a 0x6144df435589ba 0xb0409a83550b4a) (w 0x173c0d281c519f2 0x1a2434a83e50122 0x95431e82b914ce 0x4433786770d86)) (q (w 0x315c52685f70012 0x1a4c0d185d30cba 0x1b645008ad50dea 0x137405385170daa) (w 0x40c2ff8bbe8023 0xa1c15c809e8207 0x27e258849d0cee 0x4c209ac2c1137d)))) (q (q (q (w 0x33e422881350b46 0x29340d281c5038e 0x29c28b810318ae 0x299c1708bde8263) (w 0x173c1e383e51a26 0x1ba434486950262 0x215c04f81030d82 0x68c02a80110826)) (q (w 0x131427886930ba6 0x1bd436c8a010bee 0x2b5432e8c57149a 0x29c28b84dd0daa) (w 0x1ebc2ff87b88023 0x13140538a1700ab 0x173c01a814e813f 0x14b45ef86a10072))) (q (q (w 0x4c618c831f0a9e 0xe43508a6f17bd 0x33e435582ef019a 0x17dc2628131013e) (w 0x197432a810318ae 0xc7418c831f15aa 0x1b5400886570486 0x145c36c8a0109ba)) (q (w 0x6140a64131814e 0x27c2d18a7b0122 0x6940e281c719f2 0x68c18f83190262) (w 0x195c1218c57149a 0x195408186d91402 0x1b5456a865d0022 0x4c6053851709ba)))))))) (q (q (q (q (q (q (w 0x4ce28b8133013d 0x153c47180d900a9 0x71467c813317be 0x90c62b8a4d034a) (w 0x4432a81030cae 0x4c450d86970cba 0x280456a84dd0daa 0x1bd405385170db2)) (q (w 0x19940048b488207 0x2ae42e583e5005e 0x286c34486950206 0x1b6450085f70262) (w 0x197462b8a4d0dea 0x29c26e86d515aa 0x4600886570a2e 0x1d1c0c2809f19f1))) (q (q (w 0x1b6450085a50236 0x1bd425b89f5056e 0x1974526801118ae 0x29c26e86d515aa) (w 0x364471409f8a2e 0x6940e28cf90207 0x155423780550b9a 0x315c008863d013e)) (q (w 0x1b5456a865d149a 0x145c05385f709ba 0x20f444286868023 0x228c0e289c8813f) (w 0x1602098c5ad0d56 0x1adc66685d515ae 0x29c0088a31032a 0x18ea099c4c50a2e)))) (q (q (q (w 0x14e43bb895d184e 0x1adc06d80d3156a 0x1bfc1288560826b 0x35c068895d0da6) (w 0x20da0a7c6b70a96 0x53c3db8241138a 0x33345fe81351466 0x4451881950d6e)) (q (w 0x213c44a84c50a2e 0x4d605381330c0a 0x304c04f80c31255 0x243c27284190a6a) (w 0x29c3028ccd098a 0x181444a884f026a 0x1adc26281950266 0x442ea80a71462))) (q (q (w 0x131409981090a2e 0x21b45318b588213 0xec464588288267 0x644184800b056e) (w 0x199411341358df6 0x4c442985cb005e 0x16b435588a3038a 0x28042fb84dd11e6)) (q (w 0x20fc053860b1022 0xbc18388f2805f 0x17dc4088135107e 0x182c28b80110212) (w 0x131409989e5014e 0x16bc2ea85170022 0x279467b402f8212 0x145c00880a7005e))))) (q (q (q (q (w 0xaf4127894c8023 0x1474369402f867e 0x129429d41098d72 0x4ce12385be8263) (w 0x4d641880111065 0xff20a7ca990405 0x166c42482790902 0x173a0e3c2f111c2)) (q (w 0x1f3a120c61107ba 0x10ea12ac10f0222 0x10bc58342e181e2 0x1acc2f581cd038a) (w 0x183c5208b890b5a 0x175c32c431d8d56 0x2c624180b086ab 0x50609f81411189))) (q (q (w 0xf76240847f11c1 0x2bba209c33719b1 0x9e42f3442f8ada 0x182464c448384e2) (w 0xadc18483b0893b 0x12c4cf81d08a3b 0x2cc452c8c130bae 0x12e05384c5020a)) (q (w 0xf20e8cb4b19f9 0x4bc0a4452d8a26 0x253419688e28a77 0x153e37b8aaa865b) (w 0x312a2afc68b1631 0x132449545618d1e 0x160627584e5098e 0x722d1c3050fd1)))) (q (q (q (w 0x5ac22645d786c6 0x179e6588946889b 0x184629a85471519 0x18243408b3d0bcd) (w 0x19662a585808bcf 0x16742b5825d0c39 0x206c41285310c0e 0xa5c595461d903a)) (q (w 0x99423c86428cbb 0x18e44a182bc8ccb 0x1b0e2b68b868d1f 0x208a36ac50f1031) (w 0x1d1e322864f118e 0x6bc2d38c830409 0xbea41ec609195a 0x1a2c374484f9356))) (q (q (w 0x22162b9890490a7 0x2fd244ac735161d 0x228e3bb84410c76 0x372479c6a91711) (w 0x1a042df490f8992 0x26fe0338b009357 0x1a742618b650de5 0x19c1f5883c8d3b)) (q (w 0x1bdc026483d937e 0x31cc40f404d8db2 0x27262b18587137f 0x9ac1378c010d9d) (w 0xd9c552838f0c76 0x1dd45638b91120a 0xa6c2d043678ea6 0x27d62a2833b0537)))))) (q (q (q (q (q (w 0x15042cd845d0d9d 0x13445b8828942f 0x13640f87f91036 0x286e609817d07c1) (w 0x9c43c83eb0c3a 0x139427188231052 0x182c5da853d179e 0x207429884c50c02)) (q (w 0x14c63fc881b102a 0x2ed44118c491031 0x18763fc86010c16 0x1a0417e8b1d0bc9) (w 0x14c2519c6850986 0x2ada531c8130daa 0x106c2d0817d17f2 0x105e29e83f5082e))) (q (q (w 0x2d2c36784d31129 0x105c2f286830cf6 0x13944b784e30f3e 0x2a8441281dd1466) (w 0x290220bc81b0a7a 0x1bcc34586b512e6 0x183c2d68d090506 0x138c4108acd078e)) (q (w 0x208c327881b12de 0xd84381441b9052 0x2f143b982f9112b 0x29b61e783cd196e) (w 0x16b443c8a1d160d 0x241250ec64f0c1e 0xbe41b08385166e 0x20843ea883d178a)))) (q (q (q (w 0x134c31a8a6d143a 0x131c26489970d9e 0x193c20d86850cfa 0x187453184171046) (w 0x209441486b11392 0x14f45508531102a 0x22dc40987f91036 0x207a026c81f009a)) (q (w 0x15bc40e4385916e 0xfac43c8a26882f 0x20a420a8417191e 0x105e4108509103a) (w 0x105e20b84dd119d 0xfac41181d510a9 0x15bc27d8c97180a 0x142440e841b8216))) (q (q (w 0xdb44688bc489a7 0x1c3460284f718ea 0x1abc41e810b0ade 0x20643a384331046) (w 0x142440e841709a6 0x207c0268815104a 0x207c45b88290ff2 0x207420d8828882f)) (q (w 0x1fe430588190a12 0x106e026881f082e 0x15b434b84c30d8d 0x16b440e841b006e) (w 0x1424411881907b6 0x17dc300860b176a 0x207c3fc804d082e 0x129400f8946806f))))) (q (q (q (q (w 0x19ca026c4230852 0x1bdc28e43db8c7a 0x106e3f98812882f 0x106c219c6f70e45) (w 0xe1441480370f8e 0x134e40f85450f52 0x1f1c2198b9d0f51 0x207c1c28829006e)) (q (w 0x5f44fa44d389a6 0x207c269841a8a63 0x106c36a881c8837 0x26fc40d44d3882a) (w 0x187620d881d0a12 0x187440984331645 0xe1441480370f8e 0x2074284881f1036))) (q (q (w 0x10cc3d4461d8836 0x1f1c21946c782e2 0x1b561c28829006e 0x125c04d87d30a09) (w 0x158c1c288290d62 0x106c40e8a3d0c3a 0x15c13480a28137 0xa4c28d8b09120a)) (q (w 0x2dc51e808b0136 0x60415c89b500ee 0x2064254878f00fa 0x168424f847f09a6) (w 0x14f45508b9104ba 0x20943d486d51026 0x20a401b881f102a 0x142440d861d070a)))) (q (q (w 0x280a02bc41b103a 0x30dc584407784ca 0xe1441482930a1e 0x204a051c41b103a) (w 0x23429582659472 0x26c03b8b550146 0x158c1c288290f8e 0x207402b813b0c3a)) (w 0xae405b89b50836 0x3bc03700fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085292667578302660231172),(3,139649050722388),(5,8560329707622189408425),(7,119860593524869),(8,15100207189),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,35738288988177),(21,247615816471723975772100722760),(23,8523259949),(26,116561655931021),(27,123157383282740),(28,604184865318429938479321612437),(29,807168341448865030987638505513),(30,1008923427472842921),(33,1573027),(37,262472607989742590715272429587),(38,144297005506027318863797906692783925796870),(42,1035937875927834652),(43,1008905276067414044),(45,3837377657284981751813),(53,31435871731116695655612432),(59,4543774788681882409540109799424032),(60,62871559003799854209179781),(73,85771571437601),(74,468412297619251205),(78,139653009899607),(79,2474706541639984282934696663859250),(83,6980034645),(85,2988665306904222900233),(88,8523472967),(89,262463237486290336104581316612),(94,1335399),(98,1031430429688086685),(100,9408884439714115485872),(114,1008923424519667808),(115,314470321581150049457238581292),(116,959366236768223379),(121,47832111587335),(123,35738289086512),(124,64382089111547529435299997),(125,53331213131793),(126,869293695471509556),(129,46732801245213),(132,6376087612),(138,9076798001593970114721),(145,14647097636781151133702),(148,9076798001593164652694),(152,436895898267099168),(153,3984965149814423953453),(154,1013427578131185728),(158,12886237286),(160,69821203193877),(161,77077212224100530763669666),(162,7248511027),(163,995401083450130587),(167,3837147973154230288420),(173,53332488618047),(174,117108927635517),(175,1148545463832297670),(178,69826370871318),(195,9445602264933595324561),(197,77077322904561673680732317),(201,4021858626415561875464),(202,69824827506767),(203,38387305905897049524961308),(204,1819512527936544812),(205,8523265057948307865736),(208,117110941851811),(209,140200686117036),(219,10773132750418941878276),(220,10773348923201055662084),(221,722987209224468274106188791845),(227,2576106208444534874833731841376300),(231,810742502202318980),(232,17614360247760827948069403178936975364),(233,1026919682631049348),(236,3837377681477190885412),(239,73752887558569537844977832),(242,1182078345683406479799258878105598260983160838),(247,95668787273862),(248,126455515504774),(265,454899300049502253),(266,53332488560657),(269,3837386691974577856580),(278,9445881511201511907504),(280,17614096561584327188257083269163991089),(281,1769972931565568044),(285,6107603004),(286,67076987822125),(287,1040457421494181992),(288,73752998423703006441930885),(289,102266259734690),(297,1026918033095172228),(298,1008924524165496928),(300,1153052362061512877),(302,53332018831392),(304,77380661164109754017267869),(306,105565196288029),(313,3355828239),(315,9445602263833614033056),(318,631425288912419899384035377314),(322,3837314625581896466439),(326,1157548262489571424),(330,262468981064588178354757353476),(332,743151120033816644),(333,240188176235980160128348815392),(336,32038895664264827462058000),(344,869296994543485073),(350,8523710524),(366,1884323),(368,869298094323564677),(371,846777897163456660),(376,8523595838),(378,53332153114644),(384,53332488618063),(389,1008898681883779112),(391,4094124070),(392,32644391618763516815966236),(393,702640713217327196),(394,772460822341068900767429617575910729557109185769000714244),(398,71939794170730649237487797),(401,76775866442615785679896731),(402,56628070391816),(406,32038969428721474224758790),(408,59379332644893),(410,572010483352510493),(414,1026935627428962436),(418,2150187986168168849249794175631432),(420,869298643609600157),(425,851279847053607069),(426,17447882224784108490119921025115373572),(430,905303798443966548),(431,127007083225174),(435,17614380569792371797104262987611906080),(436,1062977070777933987),(440,8523595835),(445,1148524020670759074),(447,12886466733),(448,17047216301),(450,123157382946868),(459,9445881513400602067119),(461,495453140528209927),(462,56629010014249),(463,262470492037476332793661743148),(466,633902376256405123706484179104),(474,80273342496835),(475,262473514794756239832910438404),(476,1144000075715584093),(477,9408884439714115428528),(478,495453140528185385),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,1204384537726240838788763832915610642992709676),(488,11878801468),(491,11953940561512800755716),(493,8781695140107338227888),(494,8523489359),(495,71335183677961896652873934),(496,26296571781038489540403204),(497,123160269340877),(498,954875284611965060),(499,1026932878649892996),(500,1026937276696404100),(508,574473397053909698367259582633),(509,463926289976598566),(510,4095636594410358423596),(511,12027736550504854511622),(513,959346993972412502),(516,609136323133350497794323972231),(518,9408852905719624155286),(519,631424986976031819071848169606),(520,807170154911494033511581073480),(521,35738289086481),(523,1148524020603625632),(525,123157382619188),(533,7248552027),(535,572010484829167648),(537,1148524019194282141),(538,125908377215139),(541,869298094323564692),(544,15053020595190753755202),(545,51683154124822),(546,923326993851793540),(547,3099179116718851145732),(548,5192928280196888784582656652607656),(549,932334193106534532),(550,1144031963901599836),(551,3689691127350883926025),(552,986377388634980484),(553,564568365877355874538238672924),(554,50583239294995),(556,262462633392378466706752110620),(557,468425493705203782),(561,47834259169287),(562,38387305941911552959955004),(568,611612505554079163135789801636),(569,900801843922632732),(577,468430990793498671),(580,15089828512195668254741),(583,1153061706366836926),(584,8781695141207319584934),(586,9445746397714998100125),(588,122608365469839),(589,70126146529278156947759125),(590,3726571094802407170056),(597,101553347930352102320373776),(599,572010485164728352),(601,1153047412447191216),(602,7748474768760792842387),(613,117108927963239),(615,14647120165776485146642),(616,56631627399206),(617,123158792667188),(621,74357940935341589365407891),(630,9445881521099197178046),(633,4415991295129868275898312370162379153788649478),(634,127008962699471),(638,59380138156052),(639,9076901588234025877654),(654,1153027620230996128),(655,1099005318041018569),(656,8523620374),(657,314468810276252043934337310764),(659,1008927826794610843),(661,9408839394919600980130),(662,117110941851817),(664,3579073717151499558941),(667,4685941425714160476201),(668,262471398731841019023376564228),(669,56826413324833400558870668),(673,436891499951816733),(678,532373460936253588940776022109),(679,9408884439712974512304),(681,69826371133505),(685,123160135106716),(687,1130504673687797908),(688,950360688592978068),(699,954868684588482621),(700,77378373727307819205804189),(702,15905841244),(704,32039928803546089866297350),(716,46733270949908),(721,1148524019999588512),(725,1013390189500858454),(728,76774168810667520975085650),(729,4021845122763840700453),(730,981897982156013608),(732,53331481927712),(734,722988418740655753939327975428),(737,828761848178442340),(742,1062977070777794724),(745,1153061708313116883),(747,4362412049),(750,51683154108442),(751,12148039837),(752,633893310308999296356407574662),(755,262473816841766221850823958534),(756,64985740206965421769744479),(759,1071984270166769830),(761,125906229469331),(766,105565196861547),(776,262472305979648617592566333456),(782,123157382676532),(785,8412706195644597207197),(790,941309501624582152),(791,7248289851),(792,1112492474403037332),(793,7121168344774156394517),(797,1639370194458083372),(801,130307430383788),(805,13503588686185123004494),(806,1648386740299874350),(808,4362510372),(809,9076843046387410395302),(812,32039670517601108809121798),(814,35737148137504),(815,4362510356),(816,1144045712428351662),(818,15906668685),(822,1112492474403037348),(839,572014334059495469),(840,1040478),(841,1153061708313116862),(846,77078097870489597529219142),(862,454907547729051716),(863,69825297096763),(865,69825498636335),(866,1044961022799421613),(867,631407757347929409995648958497),(868,486445941139210300),(869,553989488914178068),(877,9408879935014238273736),(880,4685932398172464201781),(887,125355601207437),(888,9408879931166014644392),(895,1751936540138848260),(896,7121298997546894991409),(897,1751958533056086060),(898,1787965337157812228),(899,53332622811168),(900,1823994134176776196),(901,1842008532686258180),(902,51682885484566),(904,9261373541367915528358),(905,15089760920264280948740),(907,3252501),(908,10219973647878851231810),(909,3318043),(911,3219749),(912,3252517),(914,3350821),(915,262474118076930293647676858374),(916,76775239122697494245392486),(917,69827243286566),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(923,32038674262801896899411984),(925,3350833),(926,1148552610657673382),(927,17614137148688570892724093505833017390),(928,5192871331931180512407868379775136),(930,3252549),(933,2576128492272046993798201285656620),(934,3252551),(935,3318087),(937,14942340130748496445506),(938,218259904036963),(939,14610298737421724516418),(940,224307217989731),(941,6510092348),(942,106113677393948),(944,3318097),(945,1099005318040944749),(946,2028404386586195586886435954900998),(947,80273342496875),(948,77378373745327715944538272),(949,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(957,1148555359436914881),(958,1819515279198765102),(960,864771401797632064),(961,1143994578694602878),(962,963850593599782998),(963,702640713217089569),(964,60480052568102),(965,657604719426961424),(969,9408839381174900383916),(970,14315123785353289572356),(974,8486403073003550941265),(975,468396903785209861),(977,64383048409795003325096029),(982,1035908187637710950),(990,468400752277233669),(992,1040432680737775752),(994,990898033041580186),(996,60480052568105),(998,9408879931166014644374),(999,1008886589873487968),(1000,8043739796121383051355),(1002,6778691661),(1004,4362461201),(1006,1148545463630962895),(1008,59379802447925),(1010,9408879921819226218658),(1012,9408708773487171616928),(1014,50581561843748),(1015,1148555359436914878),(1016,990909030104334517),(1017,6510272577),(1018,57181383336013),(1023,5839003701),(1031,34088216305711),(1035,3984965149812410720297),(1043,105015239254048),(1046,3837377668281373466665),(1054,609138438937538357631559999493),(1056,125357748199465),(1058,571992889958408224),(1060,314470321470415540720478142508),(1062,5838979122),(1063,47833453936662),(1064,5839003698),(1065,9445881518900643741918),(1066,1148544912062988454),(1067,9445804950009323200717),(1068,8523538485),(1070,77078282130749907755303060),(1077,47833655173127),(1084,140203236565190),(1090,2150175607070007400802309141545004),(1095,14610298739071461736514),(1098,14352044306644888666156),(1099,3959857188),(1102,4501275802401721557015),(1105,1010191112280821755587106193452),(1106,4362567712),(1107,12684369985),(1108,463922444504809545),(1109,463924093772251215),(1110,51682885672982),(1111,59379802611780),(1112,1098984424098644125),(1113,468430990793293846),(1114,463922444504735766),(1115,1040481),(1116,8254898198),(1117,864790091011620897),(1118,51682885394454),(1119,4161183766),(1120,5838979125),(1121,16616688747296235092697038377055305734),(1122,8523579452),(1123,495452590638293065),(1124,67),(1125,67625804152854),(1126,495453140528439366),(1129,92365419872296),(1130,6443139144),(1131,15100182600),(1132,6443155528),(1133,123709420126280),(1134,2150098844510337037310529657520132),(1135,105558754000960),(1136,8523726942),(1137,3557064724),(1138,1153061707239112815),(1139,17282012711237326575327518455906025508),(1140,8523726910),(1141,46732801286149),(1142,69827176415297),(1143,1035953273654026336),(1144,81919253839900),(1145,1062976521022120100),(1146,869296994543542434),(1147,7822288786995836600404),(1148,1144000075715584094),(1149,69218419633349396719222920),(1150,900801844728102964),(1151,1071986468787331217),(1152,101709120962600),(1153,1143996227424780340),(1154,262470492037476332793191841836),(1155,6789194548878142374023),(1156,2150175607069564678944540112306220),(1157,959370087072440467),(1158,9445602264933595545769),(1159,83419017873729301931794436),(1160,4026966036),(1161,963872030854643752),(1162,105015844151461),(1163,69823350833184),(1164,936854835097075848),(1165,954851638131720256),(1166,963858837386477632),(1167,8560158546095726952584),(1168,468430992873914404),(1169,88521222914112),(1170,50583239622676),(1171,69825498669118),(1172,382843355748802580),(1173,262470492295739760873408970758),(1174,54406974981851287501832224),(1175,38387896273771601955930159),(1176,1040445326731427912),(1177,67076719288349),(1178,5756041750219114127413),(1179,69823350849574),(1180,7121289990348647751840),(1181,14610042008051426590736),(1182,12013199425),(1183,274854729019115366590001463342),(1184,4949482416688577983912224267509798),(1185,468429893160902701),(1186,35738289135648),(1187,32039670540121858879045636),(1188,56631627259945),(1189,9002970490152766119957),(1190,4026966052),(1191,77077322904563873509294228),(1192,490925348289396781),(1193,4161183782),(1194,5704917069),(1195,9002857885867424587923),(1196,747666814557536356),(1197,126455716831366),(1198,8523710556),(1199,69823350874150),(1200,127007083225214),(1201,50583239688243),(1202,8412616123095850721344),(1203,9445602264932790042685),(1204,12684009508),(1205,9445804950009255952588),(1206,1148555905367113890),(1207,454914145604223049),(1208,114905475416096),(1209,15905800284),(1210,414377898519330836),(1211,9445804950009255690412),(1212,16845873244),(1213,74357940935341591244529842),(1214,9445746397716005118112),(1215,50581897388052),(1216,67076383940677),(1217,1026937276696404133),(1218,81919790981188),(1219,959370087072440498),(1220,1026930671908069381),(1221,292768064733552672),(1222,7121298999747529801761),(1223,495453140528119846),(1224,59379802611732),(1225,108312969494662),(1226,869298644079460514),(1227,6174695484),(1228,50583239688252),(1229,126459138875433),(1230,69825297104947),(1231,436895898602676297),(1232,436900846605959197),(1233,122602056810528),(1234,5839003686),(1235,3557081110),(1236,6789217026188711108637),(1237,486445941139333156),(1238,454914143926263849),(1239,50581561843732),(1240,9003002017000365522965),(1241,797212457570738214),(1243,7822176177755712274472),(1244,4362510374),(1245,53332488675393),(1246,122602056810525),(1248,67626274054214),(1249,604172774658092074357392375956),(1250,8523538497),(1251,47834460299284),(1253,1153052362061488304),(1254,4058752127208035762198),(1255,633883637795502616463772221585),(1256,46734747344916),(1257,14905446628855839596585),(1258,3837377677628094578708),(1259,6789217066326187851933),(1260,495453140528439334),(1261,69824693108765),(1262,69825498677280),(1263,495453140528414767),(1264,17614360195767043513140630773060124676),(1265,3837386689776091471913),(1266,1040471),(1267,963850594338021462),(1268,9445602261634188107936),(1269,463926292795432998),(1270,963863238788849750),(1271,846777897163235461),(1272,1148544913472233662),(1273,126457259827241),(1274,29319771890905084386869277),(1275,463918595878494230),(1276,9076843046387410083975),(1277,77380661366797577248817318),(1278,1022420481855627428),(1279,1022418282630906004),(1280,109962102554729),(1282,127558852305022),(1283,1040457422433992870),(1284,3837283095438514528273),(1285,8449437547608159715461),(1286,69827176546369),(1287,103912372346909),(1288,8301827554674377588872),(1289,55528894308372),(1290,9408947493955041632418),(1291,67076719624269),(1292,8302034753246813757597),(1293,16118654228998587969906427055126519812),(1295,9445881521099733975103),(1296,1026926275203768384),(1297,69823350931488),(1298,314468809833471633322033012780),(1300,9445881513402145570985),(1301,59379802447901),(1302,9371972920119111884869),(1303,4362584093),(1304,1144039663100477545),(1305,74357129228999522687541286),(1306,139644487000149),(1307,1153061709118496863),(1308,532509),(1309,454896551270432809),(1310,968372886065676340),(1311,314473646016356425058098823212),(1312,1099008066954502340),(1313,486445941139406884),(1314,743151119899574340),(1315,465521072037195040879723323460),(1316,7121271971551084273725),(1317,10134478898),(1318,126457260343401),(1319,53332488708128),(1320,4685896383670572982345),(1321,454892702778236933),(1322,1153061709118496958),(1323,490942942623146004),(1324,5838979091),(1325,53332421550112),(1326,53332421550148),(1327,4362469408),(1328,468430992672604201),(1330,8523726945),(1331,860284847150874779),(1332,67074571878445),(1333,55529364168745),(1336,57181517258799),(1337,876604),(1338,53331616145440),(1339,876636),(1340,6577340475),(1342,6174507067),(1343,6174498845),(1344,140203236565158),(1345,69827176046639),(1346,6510256195),(1347,69825296998447),(1348,414377899123326996),(1349,3984965149810598518789),(1351,968354193227153504),(1352,1026879545892315177),(1353,20272877106370138091793196425368715270),(1354,468430990793490473),(1355,89618654216292),(1357,56628405936150),(1358,6174416941),(1359,5704687645),(1360,6174548027),(1361,468430992672440327),(1362,3837386693622905561120),(1363,51838968271814954476230931197766385580777506594726945182208802820),(1364,3837386691975785865248),(1366,905303798443966550),(1367,468429892825489444),(1368,17046528094),(1369,139652271947848),(1370,15089819494550180372486),(1372,1112516666678870180),(1373,1148544913740849353),(1374,4058752127208774099017),(1375,8560194582591139094664),(1376,262471398990104467996261335084),(1377,69823350923296),(1378,3837377682025805750308),(1379,4362559520),(1380,3837359656632179630088),(1381,4501446957881608257557),(1384,454910297112125460),(1385,12818833505),(1387,50033618231368),(1388,54432000286740),(1389,2150175606767148711559750597574688),(1390,436899745617936407),(1391,9408947493956987895931),(1392,32947139744644019507281964),(1393,1144032512986611838),(1394,1144031961552789569),(1395,269902968788186869195566759980),(1396,269902968788186869195566759997),(1397,262474118261451777580300820486),(1398,1153049061915754605),(1399,53332622876704),(1400,6174761020),(1401,2555838656236901012812690897838146),(1402,252559716987521837668862312452),(1403,807167736395659413864101257225),(1404,981902380337037398),(1405,69823149383703),(1406,9408947493957323702462),(1407,1008885487811174433),(1409,468430988847120392),(1410,56631627472937),(1413,463910897015136273),(1414,122408425186410819356295234),(1416,106115355779234),(1417,1044941228771451043),(1418,7896161325635206823986),(1419,7822068058931142991945),(1421,77378373745326615895974033),(1423,6789217026189180969033),(1424,77378373745322216774844438),(1427,9445602263833815416865),(1428,38387896246746154290192452),(1430,1031430430090764457),(1431,572010485164728400),(1432,5838782483),(1433,66498484090639526938181777),(1434,9445881521099733713071),(1436,15089670863666976956420),(1437,67075914219597),(1438,468429893161033801),(1439,1067478469435760772),(1440,7822320292945063223346),(1441,32946918275626545650696196),(1442,140203236532443),(1443,1918587496001439842308),(1445,56629211316271),(1446,807168341448901064183173947460),(1447,436900847076106313),(1448,797194311400980488),(1449,572010485164662857),(1451,15905554492),(1453,9408870925062982385760),(1454,9408947490108965724358),(1455,67077457584181),(1456,53332488675360),(1457,756684461185761320),(1459,1148544911525945506),(1460,454910296508121096),(1461,1044961020786016365),(1462,15570591870),(1463,633883637721715640168799756436),(1464,83019436843090),(1465,9408848375174713344096),(1466,6510272597),(1467,3837359656632179826705),(1468,7084198295983431950400),(1469,7121258456904314945672),(1470,572010484694515741),(1471,8412679160296561352741),(1472,139652338819167),(1473,53332488675408),(1474,69825297113135),(1476,1099008066954502308),(1477,685850821877394178768682688578),(1478,3837377684775725768740),(1479,454914145604149268),(1480,50581897322528),(1481,9002880402216092803241),(1482,631421661655170046654875451540),(1483,67076786634805),(1484,1153061707239112879),(1485,1108012517094449353),(1486,53332488675357),(1487,6510272541),(1488,12684107808),(1489,2150158272886700134584118252052486),(1490,15905841212),(1491,9408884439714182586569),(1492,1031427680908943508),(1493,1153061709118496990),(1494,4362510365),(1495,1026943871617933408),(1496,9445881514501254799550),(1497,1153061707440578750),(1499,8449437547607555735699),(1500,8449478083853298245780),(1501,105007722922001),(1502,77077581330138034060402850),(1505,8523595841),(1506,262463237744544753136515039236),(1507,53330676531248),(1508,6510092336),(1510,1076487319165960318),(1511,69825498636353),(1512,436900846203306001),(1514,118209647952019),(1516,9445804952206936891567),(1517,29140413947945),(1518,69823350931504),(1520,69823350849558),(1521,69823350874134),(1522,35737685082148),(1524,1049465172316979241),(1525,3837251556495415623687),(1526,9445881511201579065520),(1527,3837386693624247951396),(1528,53332018872388),(1529,53330676531260),(1530,7248502869),(1531,86321663098964),(1532,1918587497101152796676),(1533,959367887847833764),(1534,125357748715625),(1535,1008926177124515936),(1537,35738289086496),(1538,51682885287958),(1539,981901280825409620),(1540,262470492037476332790507159556),(1541,126459139391593),(1543,8523137046),(1545,47834460635158),(1546,9408911461862038323398),(1547,1035951070872674400),(1548,69825901010991),(1549,1148545463832068262),(1550,454892702778335252),(1551,604186074354943536044875022504),(1552,2495006284217980488453061087707180),(1553,53332018757692),(1554,69825498357789),(1556,53332622778385),(1557,554661822953447983370938253457),(1558,586853704731351957705168593062),(1559,50581092057133),(1560,47834259144711),(1562,1765472083670319150),(1564,55617081739906142700634246),(1565,572004986935435337),(1566,53332622712861),(1568,35738288914461),(1569,53332622876701),(1570,69825498677277),(1571,69825498619933),(1572,1148544913942175945),(1574,2251609936497483573855380341899308),(1575,8560329705974398263431),(1576,11207893057),(1577,73753182900152591254454440),(1579,126459139653737),(1581,631423777755100336306609701014),(1582,9445746381771073061040),(1584,69826371133527),(1585,14942322109752514502662),(1587,58830784634918),(1589,32989308690452),(1590,51682885386247),(1592,427877702889340951),(1593,53332622876737),(1594,6308945939),(1595,69822545518633),(1596,17614339982688731633137785590465757223),(1597,56630687735849),(1598,95668787273879),(1599,57181517570055),(1600,4685941425713019625513),(1602,6789217026189516513353),(1603,53332018872340),(1604,69825498636350),(1605,12818505781),(1606,9076870068535266394247),(1607,6308945990),(1608,74357719596932903822712958),(1609,110513871986854),(1610,1153027620231151785),(1613,900812291363815511),(1617,56631157776457),(1618,4161232934),(1619,572024229798355023),(1620,6107603012),(1621,55531444805705),(1622,454917443333464069),(1623,463922444773285961),(1624,3837377684775725506565),(1625,67076786634771),(1626,8264789916149677891593),(1627,1639370194458026028),(1629,56630687899713),(1631,144297005627674729323015748231728120111110),(1632,7248240693),(1633,1144000075715584033),(1634,77380034168461628520759328),(1635,7084252339178826293312),(1636,468426593351049284),(1637,28412966872730374338822148),(1638,67076048461901),(1641,56630687834153),(1642,6789122477538799657095),(1645,1787976885251268612),(1646,2398355985748044619813),(1648,6308945958),(1650,292768064666509353),(1651,968386083494076553),(1654,1026930679089012800),(1655,67076719550524),(1656,414377899861377029),(1657,1026906483994468380),(1658,1035937878343753792),(1663,4058752127208035762239),(1664,3099179117818564100100),(1665,1144006668691431464),(1668,74357719601440902301991080),(1669,3984965150914137202761),(1670,1026938374059794518),(1672,9408884439714182652111),(1674,140203236565127),(1675,123314344747336098625716290),(1677,963875880353570880),(1680,1472735356159115308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4242d0847f13e9 0x2054480808d8676 0x14fc30e803703e6 0x2074284881b00ae) (w 0x49a04dc81f0836 0x26c05b80770062 0xc601b82b900fa 0x15c018818d04c9)) (q (w 0x187440a808c8063 0x142440d80570a7e 0x1de40f841b103a 0x23615b86170a9d) (w 0x15c29f80311259 0x106c40e85091036 0x25c42698819103e 0x142440d80570a7e))) (q (q (w 0xc640f841b103a 0x28f403d81bf1871 0xadc29582350062 0x26c03b881301fa) (w 0xe1441480370f8e 0x18742b1841b103a 0x207c3e386c68063 0xc41c28829006e)) (q (w 0xc640f80311176 0x143440e40378a26 0xc401b881b0022 0x89c02781f08063) (w 0x186c0e08037843e 0x2e046214057855e 0x21f462187b280ef 0x236a051c5630137)))) (q (q (q (w 0x220c34885830cb2 0x21bc07687b3019a 0x3c43c2803f01ea 0x2e0417840fd81c6) (w 0x46c21d41bf910e 0x1f7c0df837b037a 0x9dc1c1891d06b2 0x28c0a141bf992a)) (q (w 0x151443789dd110e 0x64448e8395007a 0xd3c3d9838302d6 0x25da051c1bf0fbe) (w 0x9961a682b70e82 0x21fc4d4852d10dd 0x324c43082650c36 0x28c1d889e90512))) (q (q (w 0x6fc1a789950f66 0x28e15b83050fbe 0x220c5c08077032d 0x1bdc443838305a2) (w 0x21f401e886f0a7a 0x10b203bc0a30df6 0x1c24073801f0bfe 0x241439984eb12aa)) (q (w 0x2b0c48b8a831582 0x40408381591256 0x160c35b8a6911d2 0x28e1b582f10af6) (w 0xb1c13a8b3b1209 0x28c17d82ff0d0a 0x160c35b8a6911d2 0x28e1b582f10af6))))) (q (q (q (q (w 0x1c1c2cf82491899 0x154c543892706e2 0xdac0bb838f1446 0x53e0eb814e81cf) (w 0x25f20cbc5a30061 0xd0448841bf8b12 0x16b43078d088493 0xc2132c6af0c9e)) (q (w 0x18545de4277932a 0x2cb401842938976 0xe1622f898086d7 0x106e2c2858915f1) (w 0xd940ee872b0dbd 0x16b430786c488bf 0x134e43580f2892f 0x2ca296c85d0061))) (q (q (w 0x6541a240b38592 0x32dc27543458ada 0x7c614181f08aa7 0xbc1788a171449) (w 0x29c413d45858d6e 0xdd4139864903c2 0x19661978a7c8c3b 0x16ec363c4611685)) (q (w 0x138c61787ed0dae 0x33bc4d7867d01b6 0x2d0a36ac2c10a7a 0x264427580290b76) (w 0x20c47d470791c6 0x1cae23a86428e47 0x1d06443801110f5 0x1d1e3d980110f61)))) (q (q (q (w 0x1e3e57c8011180d 0x1ea6440801110e9 0x13ac1c284c715cd 0x25d412881ad09ca) (w 0x1f1e35b89910da6 0x17723e9cb7d10d9 0x167450b81c702aa 0x1adc2ba82f10d7e)) (q (w 0x71e29e895d04a2 0xcfc15e824f05bd 0x7260e482e08d7f 0xb861788a491189) (w 0x1ec23fcc53d1739 0x62409c53d0a8a 0x19fc5af44db89b6 0x206619c8734902b))) (q (q (w 0x52240dc81505b5 0x98c32145278a4e 0x110e2b2844284c7 0x13ea40ec5450dad) (w 0x1c221f9c10d07e6 0x84c0cc810d004a 0xbf459882d905b6 0x207e16088c912a6)) (q (w 0x232417d80b305fd 0x196e32d8bb08167 0xf2a213c3eb084d 0xcdc67243cb9286) (w 0x232419f88dc9043 0xc2412c2d91047 0x36c4114829948e 0xd94410485d81a6)))))) (q (q (q (q (q (w 0x22ee1938c2290d7 0x233e40083cd1005 0x2346419833b0f65 0x313c11185a71489) (w 0xfac4fd48db83d6 0x23ee194872691bb 0xbf2167c2cf09b5 0x2c6a26dc2c1104a)) (q (w 0x254436842b5856a 0x138436b4825867e 0x2fc2496c6c905b6 0xd6c44a4943898a) (w 0xd3e1a78030912b 0x1c143b286370ead 0x1ae406780d51862 0x1b4c48886d70cfa))) (q (q (w 0x25461608341185e 0x2544369847d1381 0x2e7c40249718682 0xc416089b692fb) (w 0x12a43c6818d0b46 0x137409d87c30b42 0x20024c0c1710a7e 0x26064be89810a1e)) (q (w 0x2604401850912f9 0x14f410a497d9022 0x200c400878d042b 0x544284850f0112) (w 0x1bdc1308183023e 0x14ac15987a706a2 0x14242ac411f8f86 0x25ca235c59108d6)))) (q (q (q (w 0x156637486750d6a 0x15cc25083ef0915 0x2ad439888a30132 0xc447188970246) (w 0x18840d285af0396 0xe6c33c82671006 0x115c320808f0aae 0x193c2da880b149a)) (q (w 0x11ac2ac86450caa 0x1ac440687fd1002 0x240204cc52f048a 0x5ac0ac83b3117e) (w 0xe0c2d0859b02b6 0x104453c8d208917 0x784245847d128e 0x1e2446683d503c6))) (q (q (w 0x302c0d285a91242 0x12cc13388031012 0x115c320808f0aae 0x203432286550b6a) (w 0xacc1a882450dee 0x23e40584150a5e 0x14bc358846b0ab1 0x13c404c86f1011e)) (q (w 0x14ac15983510dee 0x134271408f8f86 0x1414495858107d6 0x122c07f81010942) (w 0x200452688bf0736 0x1914130850f1202 0x1dec37483591016 0x154429288030dda))))) (q (q (q (q (w 0x14bc047851b09ae 0x14ac1a882b3023e 0x1e9c1c187c3101a 0x1602026c6f70d62) (w 0x1fc40084a11746 0x177415d808b016e 0x5d40a9849f0f1a 0x1ff429e859d0b36)) (q (w 0x41c0c18457101a 0x23c2848802811f 0x12845b1408f8b6a 0x1d4c15d808b016e) (w 0x127c399878d0bba 0x166c617817502aa 0x1424401853d0b3a 0x23c45f836d06e6))) (q (q (w 0x60c2d180310582 0x115c3e1880d0ffa 0x158c2c6858b0b6a 0xc2026c7a7009a) (w 0x56445f408f8f46 0x13204cc5a102b6 0x792026c81112fa 0x20343fe88011936)) (q (w 0xfdc4128904823f 0x21542d1880b0062 0xdcc50b811f0306 0x19f41f581d506da) (w 0x110c27d8c0505f6 0x42c45e8c6d09ee 0x1f0c40687fd0ade 0x1b3c2db802a823f)))) (q (q (q (w 0xbf20f2c4c5199a 0x9c0f2867f06aa 0x250c17a804b1826 0x2012025c53d014e) (w 0x25f43d3804d023e 0x1374469804d9022 0x442868804823f 0x201c08f81e59006)) (q (w 0x71c462404d809a 0x1454401411f8a7a 0xf742ee8904838f 0x285c128837902aa) (w 0xbc4369859d0b36 0xdc429e86b712ba 0x185424842678aea 0x1ff413381c686ab))) (q (q (w 0x13428b8807101a 0xdc62ba804c838f 0xde640180a71009 0x164c39787790c95) (w 0x15d4073439b8942 0xeee30a83ba81cf 0x1baa1fbc0111009 0xc2208c65717b2)) (q (w 0xb3401840ed81da 0x11ae299859c859b 0xc2245c1710f61 0x184c1fc4305860a) (w 0x6f60de803087f3 0xc2248c8b10061 0xbb401842e985d2 0xbae175803085db))))))) (q (q (q (q (q (q (w 0xc21a3c3470061 0x3d4018434d869a 0xbbe177803081eb 0xc2173c2e70061) (w 0x3c401840e381c6 0x135e356803081e3 0xc2292c6ab0061 0xc0c01842e585ca)) (q (w 0xc1e18380308607 0xc20e1c1c30061 0xb2c01842e385c6 0xd2e1a580308597) (w 0xc20e2c1c50061 0x73401841cb8396 0x73e16881ce839b 0xc20e9c2d103a5))) (q (q (w 0x27bc018435386a6 0x168e4e180308aa3 0xc2310ca0b0061 0x27f4018464b939e) (w 0x1aae4ff80308cab 0xc20efc1df0061 0x3e401846ad976e 0x1bc63f4803081f3)) (q (w 0xc23bccbb90061 0x2dbc018478d9752 0x1e9e5ea80308f47 0xc23e1cbfb0061) (w 0x3a401847c58f8a 0x17ce2f9803081d3 0xc201ec03d0061 0x19b401847e9963e)))) (q (q (q (w 0x22c664280308cdb 0xc2466c94f0061 0x2e5401846238c46 0x50e0a1803091a7) (w 0xc23c9c7930061 0x18c401840c5818a 0x170e2e180308c63 0xc24a7c9d70061)) (q (w 0x255c018447188e2 0x25ce1688c1e92af 0xc24bec2d118a5 0xb4461649819726) (w 0x26be5bd8030932b 0xc22a6c54d0061 0x10ec01841a18342 0x261e4c380308877))) (q (q (w 0xc23f8c7f10061 0x242c01845df8bbe 0x17f616885fc9217 0xc2005c00b0061) (w 0xb4458a46c58d8a 0xc7618e803085a3 0xc22afc55f0061 0x26a401845618ac2)) (q (w 0x3f607e80309353 0xc203bc0770061 0x1c8c01841c98392 0x125e24b80308e47) (w 0x208a018c3f90061 0x244447181010356 0x22021fcc8bf12a6 0x16b412049b584ca))))) (q (q (q (q (w 0x41c2438a928483 0x1b7c17883270202 0xadc1ac83b3117e 0x1d0435b86fb0a3a) (w 0x1dc16082d10316 0x211c3ef88830612 0xc143d1418b8322 0xfe41a780fd0f8a)) (q (w 0x1e643058a0909c2 0x145c24f84bf10c2 0xbc42b186fb1432 0x14bc2a5874706ee) (w 0x201443781911106 0x1fa443040fd8316 0x220c5738517060a 0x121c3698251108e))) (q (q (w 0x3f44ae86b70dbe 0x138643782f10af6 0x56405781fb0159 0x1a1417d82f902c2) (w 0x13844aa8b3b08ce 0x1e64178818b100a 0x1adc36f864511fe 0x21bc07e895d0c6a)) (q (w 0x254c42e87c6815b 0x1b7c1788487015a 0x62c40288471106 0x21bc35b80fd0da6) (w 0x217410240ad86ee 0xc141d640af91c6 0x16b42e881cb0346 0x218207ec6f90a4a)))) (q (q (q (w 0x3f443f83cd0526 0x64443787df078e 0x3f631a80ad0e82 0x13ac0b0c0cd1199) (w 0xc440ee888101fa 0x8bc53f832f061e 0x21bc3ef83830452 0x2b43a0818b100a)) (q (w 0x35c5e24229864e 0x3f427184eb0992 0x211c441838308b2 0x944114832710de) (w 0x20140ee888103ae 0x21741fc40fd8316 0x201443780fd0453 0x139207ec8830316))) (q (q (w 0x254c17c868502c2 0x1d0443787df01fa 0x233207ec327015a 0x51406682f910ba) (w 0x1f7c44180fd1322 0x1d040c5880510de 0x233207ec327015a 0x220c114816181da)) (q (w 0xc9c05687410fbe 0x21bc07e854b0e8e 0x582114c18b100a 0x152c3a3822912a6) (w 0x21bc3ef832701fa 0x166207ec0ad0e82 0x5844668747019a 0x2b43a0886f0fbe)))))) (q (q (q (q (q (w 0xa0427688808453 0xc1417c83b103ba 0x152c369867f0d6a 0xd3c13b874706fa) (w 0x21bc0c887df0452 0x1d0437c818b100a 0x1b4a114c0fd015a 0x1d6435d8a7909be)) (q (w 0x29ac0ed870b178a 0x244406d80d317b6 0x8be1608953073a 0x152c3a3834f02c1) (w 0x3f4117822882c3 0x201443788471106 0x1f7c0b040fd8316 0x586056874110de))) (q (q (w 0x33444088d309d9 0x19f417e84e503ba 0x584369867f0d6a 0x62c402886f0fbe) (w 0xd6405687410df2 0x1d64565416181fa 0x77435d8ab50da6 0x29ac17e8bc503b6)) (q (w 0x244406d80d317b6 0x211c44181610582 0x5860c5880510de 0x6ac14a86cb172d) (w 0x1cc450988e30eaa 0xc140ee833f10ba 0x2014437888304e2 0xc9c1d6830d0316)))) (q (q (q (w 0x64407e835902c2 0x8a605687410df2 0x8a417e82c10609 0x6440b08327075a) (w 0xd6405687410df2 0x1f7c0cb416181fa 0x8a605687410322 0x8be1d889b3024d)) (q (w 0x1c241b683730e65 0xc4608081608503 0x41c18888eb0501 0x584179822917b6) (w 0x220c0c5880501fa 0x2bea07ec86f108e 0xe841cb416182ae 0x11a42e6418b8692))) (q (q (w 0x2542114c63d0cf2 0x25c42cd42f38a8a 0x1b4c31582f30ad6 0xbce1a088c90a8a) (w 0xc46165834b05dd 0x20621a5c6ab0b9d 0x2fac38443978656 0x1adc51f43a1978a)) (q (w 0x4ce125813288cf 0x21ca234c18d032d 0xc9c0c58a3b0c7a 0x61c0c5c2610582) (w 0x127c3cb82bb08d2 0x1674409859f1852 0x143c37b87db10be 0x61c25c818a89c3))))) (q (q (q (q (w 0x1e5c3d882bb08d2 0x1f6c270817502e2 0x16344388c070dee 0x23dc2b185870b16) (w 0x61e43d87db0a56 0x1ac4360858b0dd1 0x1a2434c82ec8317 0x264452b870689c3)) (q (w 0xbe455182808a3b 0xef2365c6850992 0xef654a835911ca 0x54e0a9815505f5) (w 0x5560ed810705f9 0x16a374cac503b1 0x1ba202dc60900ce 0x18642e44067879a))) (q (q (w 0x29aa1ecc3d90c7a 0x220224ec49d0e02 0xec41478b67064a 0xd641bb88870dee) (w 0x182640280690fbe 0xeb41938ba512f9 0x1bec45b887c8dd3 0x1aa454088870dd2)) (q (w 0x1276402849d10fe 0x23a4660858307f9 0x25cc31a8bdb0d22 0x2a0430788870702) (w 0x75416086a90b5a 0xe74440895303ae 0x2ddc43e46e9900a 0xcb422380270a26)))) (q (q (q (w 0x220c43f8b7f1426 0x1374402860b108e 0x1c04374849c8e03 0x76c0ea80690202) (w 0x220445f895303ae 0x12764028609073a 0x218407d84690f31 0x144c3d9887d0a2a)) (q (w 0xea2304c7df069e 0xeaa154c2a9031a 0xdec12186f70556 0xb9c17581cb0596) (w 0x3d435487df0c12 0x3ec3d94609860a 0x1ba64198183123a 0x15d4380c51310f9))) (q (q (w 0x1824443837705e2 0x15a43a946099066 0x1c1e2d0859d094a 0x6342d084a90f31) (w 0x22543ca475582d6 0x1d6606d8bf3129a 0x308a3cac1a51719 0x14f44bf83370936)) (q (w 0x1f1e0d282ec8937 0xeca40cc7df0de1 0xa8410448958dee 0x7c430860b093a) (w 0x40443784470a2a 0x238c44b885d03ae 0x1fb44a988bf02aa 0x201416083831106)))))))) (q (q (q (q (q (q (q (w 0x2f144118a7c893b 0x6ac4a988bf0202 0x211c4418805093a 0x9141ac87df0866) (w 0xc5a24ec13b0346 0x225218bc32f0d76 0x1274297815104ae 0xb4212bc8190346)) (q (w 0x4ac18b449d8582 0x40419681ab178a 0x254c45f815503ae 0xd644238883100a) (w 0x4ae16081a3048a 0x1ecc09586f70749 0x95e3ef881904ae 0x201430089b51a19))) (q (q (w 0x3bc12487b2862f 0xe9612b80cd01ea 0xd6444183f91009 0xab44f6821c87f3) (w 0x6944a981d507f2 0xd6424e88e301c2 0xe9412b80cd0346 0x1eca12bc7df0de2)) (q (w 0x95c13b83510256 0x4ae0d187df06fa 0x144c3cc80fb10f9 0x254c0ea821d00fa) (w 0x1274095851510c2 0xd441c9825b0f66 0x68c1be825704ee 0x254a095c7df06b2)))) (q (q (q (w 0x105a12bc27504f2 0x8ba13cc8870256 0x77406689a701fe 0xc9c18b88811222) (w 0xec41d682ab16ce 0x201409587df0dee 0x1f7c3788279110e 0x2fcc43e412b910e)) (q (w 0xc9c117c3630a26 0x9e630480f50f1a 0x3352117c22f0c11 0x7417d879901fe) (w 0x73415f878506c6 0xc9c17382eb1216 0x149413c8805045e 0x1e3200ec60901ea))) (q (q (w 0x5ac30480f51742 0x175c3cc4279803a 0x201411788d10302 0x18241c1801d04f2) (w 0x49c0c78518803b 0xbec3cc80ff00de 0xb343c283630bae 0xbac40281cd057e)) (q (w 0x1054292878d05ce 0x3b4468422f803a 0xc9c1c1822f04f3 0x2d40298784845f) (w 0x6044ab8079024e 0x12f403f88d101da 0x1494147829d0f32 0x8bc43083270706))))) (q (q (q (q (w 0x1e616682ea80a7 0x297c05ac17711b1 0x9e43c6422f845e 0x14c1174279864e) (w 0x14e1c18279100a 0x5bc09380ed0f65 0x27b402988a502d6 0xf4410e422f8be6)) (q (w 0x27b4117811300b2 0x44e02981c50be6 0x2d454080a3110d 0x21bc4238883071a) (w 0x75400e805306c6 0x44c40281dd1102 0x28e1b180ff05fe 0x279c10282cd0f8d))) (q (q (w 0x229205ac12700c2 0x1194443422f80a6 0x82444083871502 0x2d40d281d503ba) (w 0x2184166860b05da 0x49c030807f13ce 0x201429288471106 0x28c0b580530226)) (q (w 0x3b40b787b280a7 0x1e62029c22f00a6 0x14e117805302e6 0x14fc0b889dd0255) (w 0x21bc61580ed0f66 0x63400e80fd10fa 0x4aa03fc0531066 0x63403f80ff0a42)))) (q (q (q (w 0x14c41980fd10fa 0x292c093407f803a 0x7343c2851900e6 0xd3c15f82cd0876) (w 0x3f429280ed0922 0x14c419812b003a 0x257457486d280e7 0x159c2d084a70d6e)) (q (w 0x26c29f817b0ae2 0x21f442388830f66 0x3f443785af00e6 0x4ac03f8799003a) (w 0x2b9a039c0531066 0x19f436986cf0686 0x296c2b984a70056 0x14fc04d87550b42))) (q (q (w 0x1cc0b581830f66 0x3f443e807f0f32 0x7443780531066 0x762d788471106) (w 0xb643cf81a70501 0xa02015c2c11222 0xc943cc8bdb00ca 0xc9c1d7828f0576)) (q (w 0x269c0aa81010056 0x220c0ee8601073a 0xae16086f7108e 0x1b445bf863512f9) (w 0x1a2c35a832705b2 0x2d9c32784ed075e 0x1bdc3ef802b1102 0x2182015c8050582)))))) (q (q (q (q (q (w 0x185424f85f5084e 0x170433886750b4e 0x7c54580270c6a 0x196441882280a7) (w 0x307403286af00a5 0x99443f8b7f14d6 0x220408081d50c9e 0xc5c1ce82fb05f2)) (q (w 0xac1ac839906fa 0x4ac1608309100a 0x1bdc36c87df032e 0x75c5bf832c8057) (w 0xd641be82f904ca 0xb0440288471106 0x13b435a893280a7 0x1bdc160815500a6))) (q (q (w 0x3422029c64f100a 0x98c12f82350caa 0x1f9430a867112ee 0xc1400e86e910c2) (w 0x2d9c357864f00a6 0x1ecc48e86f70fbe 0xac0c687990306 0x18d466240539066)) (q (w 0xeac1ac82f9028a 0x1a240ef4065860a 0x1f7c0328b11142a 0x196182801d0dee) (w 0x1b4c36b82691841 0x1914032832704ee 0xfec53f89d9160a 0xc1400e887f0a8a)))) (q (q (q (w 0x77442387df1106 0x6ac1404065900a 0xdcc080832d034e 0xb041ce89a702aa) (w 0x14c44081dd00ca 0x24740b588471106 0x20cc01581830f66 0x1b0457c4053900a)) (q (w 0x195c49884ed1396 0x220443c837d0556 0x180468683170c16 0x1bdc40280530bee) (w 0xd0440e40539066 0x28a4039c63500cb 0x1fe03b82b70dee 0x254c4d381010501))) (q (q (w 0x26542df81d50366 0x1a4a04dc6710c6a 0x1ba443040a38346 0x2a8c04d861f016b) (w 0x21fc2fc85a914a6 0x1e6437b88471106 0xb0415b8309031a 0x1ecc03f888100ee)) (q (w 0x26e419891d0306 0x26c30d80730ce1 0x60c3d9891d0dee 0x1ce4198077056e) (w 0x68c0d289691929 0x1bdc30d8057006e 0x1fc03b82b70612 0xde01581830f66))))) (q (q (q (q (w 0x1e240ea8c930169 0x191432b803710fe 0x14c03f888100e6 0x60c0c687b30f32) (w 0xae419802b123a 0x243201bc16b16c1 0x2bf2029c6f70346 0x2d5c2e640578d2a)) (q (w 0x1fe44180e680e7 0x2eca04dc37b0dd5 0x11438540b58dea 0x1fec45b804c8227) (w 0x201c3f98513100e 0x2e14493416f8a26 0x1dd45738703161a 0x1b3431d8b530ee6))) (q (q (w 0x69e12b86de82f7 0x5be0b785091009 0x30f2117c5571665 0x1ae42d0853108fe) (w 0x201a131c5450da6 0x14341bc42658a1a 0x5bc0e385d5149a 0x99a13ccbc30ff6)) (q (w 0x5bc40187fd101a 0xc34128817a855b 0x33bc29e895d142e 0x201a0bdc6b705e2) (w 0x9e613c82ad855a 0x9e40268c730ff5 0x2bc213cc16f1006 0x99215dc9051582)))) (q (q (q (w 0x9e440383f704f2 0x16d213cc16f1006 0x193c5a286f510ae 0x4440284f50c1e) (w 0x79218bc16f1006 0xab615681e582de 0x201c0b78c731005 0x204402683170ff6)) (q (w 0x9e613c880b055a 0x23a2156c2471299 0x191432788111a06 0x1b3c56f8810862f) (w 0x18d418e432d92ba 0x3424141849b065a 0x158c3fd83170bda 0x14f435985ad04f2))) (q (q (w 0x9e41b8816f1006 0xcb62ba8278862f 0xc5e307831704c9 0x108a1a8c4c91965) (w 0xe321b8c3c9094a 0xcb413243879316 0x15ec2c18440865b 0x93c4cf8ae68727)) (q (w 0x1f844cb87ed0212 0x16bc3fe880d066e 0x20040b788030a7a 0xd9e0bb83668733) (w 0x14f43fe880d0ad2 0x5bc401804d0ff6 0xfd400f8b46874b 0x14c421684eb0992))))))) (q (q (q (q (q (q (w 0xf244cf84a506e2 0xe641d2853d087a 0x202c13c87fd0bfe 0xcb402687fb062e) (w 0x5bc401850f1002 0xc5e13282790ae6 0x201413c80110615 0x9e60b78803062e)) (q (w 0x22fa185c03f0b01 0x1d62023c953008e 0xcdc4bf82c1185e 0xd42378526862f) (w 0x15cc1b3432d8ab6 0x48c2c043718ad2 0xe964c282ee8733 0x14f43fa837118e5))) (q (q (w 0x308c2dd87ec87a3 0xfde29e83370fc2 0x1c743968cc9169d 0x76419c8025036e) (w 0xfdc61187d509d6 0x1fec5fe8a5d0a7a 0x1ff440686d9009a 0x200413c8809119e)) (q (w 0x1360b788030a1e 0x110401282d71671 0x18e40ec8a5d09d6 0x23145a98bfd0c6e) (w 0x1ff4406853d12ba 0x200413c8809119e 0x134408816f1006 0x24a2026c2650a1e)))) (q (q (q (w 0x137c4cb41b7866e 0x9942d984e284cb 0x6dc16b82d504cb 0x10b423e8b68836f) (w 0xffc00180dc85ab 0xe44787170e9a 0xffa054c0a90155 0x2a45b480030002)) (q (w 0x1d343af8b4d095a 0xe654888f0e5e 0xf84456856b0095 0x26ec3fd404b85ea) (w 0x14f41bc8bfd038e 0x13440281e5100e 0x1360b7880304f2 0x7341f240a98612))) (q (q (w 0xc0c0e182e68157 0x23241d0873282df 0xbdc26689f6838f 0xa7a0e8c8c903a2) (w 0x336c223873902f2 0x213c1c6838b14b2 0x2d2c63f83f103a2 0xd6c0e341d19192)) (q (w 0xb0446141e586c2 0xdb446042799192 0x46608c85048607 0x19520d3c375034d) (w 0x29d43834375864e 0x2b6c53a890886f3 0x342a1f2cb3d0743 0x7c08943f98bf6))))) (q (q (q (q (w 0x2d1a089c42d0846 0x10b4211801f008a 0xffe1b286e0808b 0x54220bc309123d) (w 0x25c0b3432d865a 0xac44341678b06 0x7403b8d0c884f 0x232408f4077860a)) (q (w 0xbe40ee893e887b 0x2d4c1ac856711d2 0x53c43083a905c2 0xafc28a8b11034a) (w 0x18dc4c381df0876 0x2324462895d064e 0x21fc03b87df1106 0x3d426b8305003a))) (q (q (w 0x10f4437803d009a 0x1de2c88383084e 0x14bc2a286230f65 0x21bc01e8305003a) (w 0x16441c18427087a 0x77c226807683bf 0x1de1c184270db2 0x1dc43e85130159)) (q (w 0x142403bc383084e 0x77e113804c815b 0x65a226c8c51121 0x1ad459a446f801a) (w 0xe9c2a586b10da6 0xdec13b832708de 0xd3c3da800d069a 0x1d742a581d888fb)))) (q (q (q (w 0x7344448baf08de 0x11f421d816f034a 0x14bc229446f81e2 0x73444487e91352) (w 0xc141c1843b02de 0x276c3da445381e2 0x22442298327069e 0x1dc43888d908de)) (q (w 0xb542f34453815a 0x182c516889909c6 0x1434229446f9142 0x2c3b5445380ee) (w 0x182c30287ad009a 0x2222005c5f70bfe 0x182c302804d0d5a 0x14942d6832288fb))) (q (q (w 0x14141f58b691112 0x283c3da44918d66 0xc1429280c505d6 0x6941a782e6893b) (w 0xf344d489210f6a 0x1244445849d1112 0x136416686910ac6 0x11f409380610f4e)) (q (w 0xa3436c830501c6 0x1e9c43882550f46 0x14343e780e311b2 0xc1403b80ad08a6) (w 0x23140cb889084ab 0xc9c1a787b50a96 0x21c43f182550923 0x95605680770a1a)))))) (q (q (q (q (q (w 0x4dc294852b0899 0x1f8c193834d068e 0x22244d488d8826f 0x152c09b82eb0a4a) (w 0x9541c189230eba 0x38c16687a710e2 0x114c28683050f9e 0x2a5209bc077015a)) (q (w 0x2fbc44442558bfe 0xb9c0d288710ef2 0x2c0a229c305072a 0x114c24ec04d00d2) (w 0xb9c0d2818d0f36 0x1022229c305072a 0xa1c08a80a10d42 0x102c088805f0932))) (q (q (w 0x1340348204822b 0x45424cc1d503d6 0x6343cd84531116 0xe5417381a50c62) (w 0xc44444115860a 0x182c302888b009a 0x26a444444538bfe 0xe542298114895b)) (q (w 0x1dc2878137015a 0x456090811b11b2 0xb9c0d285ff17dd 0x71424e44bd860a) (w 0xb9c0d284bd1112 0x1baa24ec5ff060a 0x195c0d284bd8abe 0x17fc03481dd040a)))) (q (q (q (w 0x6940ec888889bf 0x137c0268907038a 0x152c46288910d62 0xc9c13b83a70746) (w 0xc1444585ff093a 0x6343cd875d0026 0xa2c4fd88908747 0x7b42a5805f118a)) (q (w 0x4c1938277074e 0x1a8c17541ed8eba 0xa2c05043a78d1a 0x126402f84090bea) (w 0x7b417381a5074e 0x2860c6879b060a 0x114c02687c104ed 0x1acc20580a10c16))) (q (q (w 0x46c09081150746 0x4c182850f11b2 0x4dc05688710222 0x6945a840a180ee) (w 0x182c24882e70752 0x49c0308071009a 0x4564318013060a 0x102c359866b0be1)) (q (w 0x149425641ed8caa 0x81c1588cb48517 0x7b417481d50596 0x13414788630026) (w 0x80c0ea8a0683db 0x1340f681a504a6 0x26147840b0012 0xf34174821711b5))))) (q (q (q (q (w 0xc447a88890596 0xea408e828b0012 0x218c0098453075a 0x143c08a80ed0f6a) (w 0x12440888871060a 0x132004c8710026 0xaa4151879b1616 0xa2c1744031851e)) (q (w 0x253c15887b50596 0x80c03481a50f36 0xa3c18281dd064a 0xadc02640698bfe) (w 0xea40188069022b 0x4c004888b0922 0x21c4182850f10c6 0xba41e682988013))) (q (q (w 0xc61b582cb1112 0x17428286e50701 0x260433689af0d4a 0xa2c0188243037a) (w 0x3b43da82b70766 0x4440098071024e 0xc6182850f10c6 0x139c1028549089d)) (q (w 0x3340d2858115a2 0x223414582eb05d2 0x253c3ca888880d3 0x1a1403487b5018a) (w 0xbe406182bf0d06 0x77412a83ef05fe 0xfc0098031009a 0xd64182850f10c6)))) (q (q (q (w 0xa3c33385788063 0x13c4fc82090bea 0x49c1d381a500c2 0x4c18280ed129e) (w 0x1a620586b30222 0x17d414786670765 0x18402789f90412 0x4441828127074e)) (q (w 0x2742061c40b0d66 0x90c19086a70986 0x275444485ad0396 0x30c06682e505c6) (w 0x1ed43598013034a 0x30e287886300d2 0x1954292860f0071 0x251c0fb82d483db))) (q (q (w 0x1a140d7854905f2 0xf3456889d51052 0x10ec06681ed1112 0xfc03487b50186) (w 0xc44458359111a 0xc14287886308a6 0x66a034c8710012 0x1a4026807103d6)) (q (w 0x114c00480311116 0x21c4182850f10c6 0x17c08e83a68063 0x444359840b0bea) (w 0x1c4581804c80d3 0x71402640c380c2 0x275412a88890337 0x49c02f80cd07d6))))))))) (q (q (q (q (q (q (q (q (w 0xba202fc1a50186 0x77414582f9057e 0x241c076804d0f6a 0x1a4445805f0876) (w 0x24e4144828704fe 0x241ac81110062 0xc14287886308a6 0x2b409b80a110e2)) (q (w 0x152c226403180ee 0xd3c1a687b506f6 0x2840048031064e 0x4c056807710e2) (w 0x2603b850d026e 0x1e0a018c8b710f5 0x3ec3df405f916e 0x2314034c86d0f42))) (q (q (w 0x1d4193834f1026 0xa82050c3050aa2 0x1efc13b8a7f04d2 0x226429280c505d6) (w 0xb3429e88b1153a 0x21ec43688a10fee 0x22dc18283830f06 0x28408e8085014a)) (q (w 0x1a6409440a18a12 0x1efc2cd80c50ac6 0x14f407d84a908de 0x22dc43d886d0f42) (w 0x28401f806f00a2 0x1340308509022e 0x2963eb81968143 0x1b4c193811d05cd)))) (q (q (q (w 0x81417c81a50cfe 0x184182826b04da 0x30e3d28196815b 0x30c53f80fb0541) (w 0x2b454e8a770706 0x204a052c121014a 0x65a052c0a50a12 0x28409080a50bbe)) (q (w 0x60c0cb40a1809a 0x2b645b87a0814b 0x2403b850f0141 0x6bc49288728143) (w 0x1aec1278bc50f7a 0x29cc40986d30dae 0xbb4193834f0a4a 0x38c16685090876))) (q (q (w 0x69418288c90172 0x65c45887e68173 0x17c0c6876f1502 0x214284876d0f5a) (w 0xaec0c340c3860a 0x1aec127847f08ba 0x1b4c36b859d0b42 0x29cc4098093118a)) (q (w 0xc9c1a7834d0a12 0xc14464855100ea 0x1d405c80c280eb 0x75c19281d50a1e) (w 0x1340308209040e 0x141408e856080eb 0x16743ce85630d66 0x14403781110b42))))) (q (q (q (q (w 0x3b41a7843a80a3 0x204c04980508173 0xc1403a850900de 0x69405c83250a1e) (w 0x284030804d0412 0x339a028c00900ee 0x16b45c485cf0c7a 0x17dc42089f30a4a)) (q (w 0x38c16682ec80df 0x134287806e80eb 0x136419187a680df 0x2143b68469059a) (w 0x14942d686b313f2 0xb4287884113e6 0x17dc305806f033a 0xb6026807700a2))) (q (q (w 0x1da028c34d0391 0x2e3c65b406f8a1e 0x5c4239408589d6 0x204c4de88f08143) (w 0x30e00480ed01ea 0x4765c784a115cd 0x94427284c70142 0x23244c8862508ba)) (q (w 0x24942b1859b0b3a 0x117408e40a1819a 0x284061411d8b36 0x3b407a881300de) (w 0x298443340a18012 0x1ac428283eb0816 0x15cc2c040c390da 0xfc08880c3023a)))) (q (q (q (w 0x1a0426186251192 0x30e12884e5098e 0x26a457385730239 0x10f4061801b0eda) (w 0x189403b83051192 0x94426384eb08c2 0x2644272867d0da6 0x149452040c38012)) (q (w 0xf1c061884113e6 0x3344c8863509d6 0x3d440980e301e2 0x240a061c00901da) (w 0x6343ed8197188a 0x23c442f80fb0f2e 0x30c07680f51026 0x1bc02680090142))) (q (q (w 0x63458b85a08143 0x1440c340c382d6 0x43c088876f116e 0x47618280c3024e) (w 0x73408880c70edd 0x60c05c8623024e 0x47429788130f8a 0x134182850910be)) (q (w 0x4760cb805e818f 0xc1445885c3032d 0x4de13388988253 0x23140ea81dd0e51) (w 0x10ec15f832705fa 0x4a409b81cd0c42 0x232445885c3023a 0x14f40268a77060a)))))) (q (q (q (q (q (w 0x99c0cb886c823b 0x444281811d0fae 0x232409380ff021e 0x31c29e8a77060a) (w 0x12a4133886c823b 0x4a629e8a77015a 0x15640e5825f0891 0x1bdc1a682b305ce)) (q (w 0x2f44f887ea826f 0x1ac409b852b0346 0x16842b1849f0252 0x4740b5818d0b3a) (w 0x31c29e83051192 0x1dc016806f0142 0x311c3db402d8012 0x1f4c3d7406f9132))) (q (q (w 0x31e62287ae8143 0x14ac40985630625 0x6f408ec4690866 0x4a62c8803d033a) (w 0x50c1ca811b05cd 0x65c0b5859d0ac6 0x2e410e8813033e 0x1dc15b83050252)) (q (w 0x242c8802d007a 0x1dbc10a878a8237 0x4840cb41298eda 0x1c403e8129002e) (w 0x164401e850f0236 0x46e03b802d0012 0x46c00680510239 0x1644016803d00ee)))) (q (q (q (w 0x16c443d40518012 0x46e46289971132 0x2e4193861b1026 0x3c40e1816f082e) (w 0x212208ec591007a 0xf242f18a7f0686 0x1edc44c8893098e 0x1fa427284eb15b2)) (q (w 0x19243a582e08253 0x29fc1a187890c6e 0x21cc43a80c312ba 0x2324094887b0f62) (w 0x30e4098a77060a 0x329c01f8989128d 0x139427586b70fea 0x21b443288670eda))) (q (q (w 0x33407180c311fa 0x29dc08d832705ce 0x87430b861b03aa 0x47415b8305082e) (w 0x204c02880770a1e 0x242c8802d007a 0x31e063886c8187 0x31c01887e900dd)) (q (w 0x714037c813060a 0x164401e850f0186 0x24016805100ee 0x311467987ae8187) (w 0x17dc11381c51462 0x14418288130186 0xf403b850f056e 0x30e0048591005a))))) (q (q (q (q (w 0x1db43b587e90edd 0x260c08781110a9a 0x60c05c8779024e 0x47406180ed069e) (w 0xf42878051060a 0x1dc01680090b22 0xf4287806e8187 0xc1407186ad0b22)) (q (w 0x1e0c08f876e80df 0x190c23c8150818f 0x168424f86730e56 0x6f410c82430512) (w 0xd3c05c812f0752 0x38c3d386ad00de 0xc1446480c7002e 0x1ec038803d056e))) (q (q (w 0x1dc01680c30242 0x1be004859100a2 0x1f403781750159 0x2401680510186) (w 0x21ec56983a880df 0x204c29e834f0306 0xf418282b700de 0x1440048591005a)) (q (w 0xeb416589148013 0x60c05c80c50766 0x38c03c402d860a 0x1be0128200807b) (w 0x1dac3b78607014d 0x10ec0ce80a480ef 0x14e0de805280f3 0x240ce8037032d)))) (q (q (q (w 0x14c5d740379026 0xc1401b8871014e 0x67446680790012 0xbac29289870876) (w 0xafc4264037860a 0x1bdc58883ab06b2 0x67401b83050596 0xc4a01bc0090876)) (q (w 0x21c2029c8711026 0xad404840798ade 0x52401986ef08ee 0x1da43d182390f8a) (w 0x60c21d8305005a 0x13c44f28740805b 0xc1401b89870012 0x2964f280088067))) (q (q (w 0x1a04ec09d0011 0x10ec04e80a5146a 0xca01bc0370012 0x64437d87690596) (w 0xce182843b006e 0x1f6c4f2819710f5 0x2400880090322 0x279443d40378a26)) (q (w 0x19dc24784c0815b 0x11a458886571396 0x68c50082770bee 0xd1c1a68009014e) (w 0x2e636c80370066 0x13b460b88130dad 0x163c39186350d82 0x195c5cc89770ce2))))))) (q (q (q (q (q (q (w 0x13c41a7832704ee 0x68c2fb822d0012 0x258416e40c3869a 0x31458880c2818b) (w 0x2426e80b9014e 0x1b6401b8033068e 0x130428a80528173 0x272c33b8563091e)) (q (w 0xdec23486571732 0xcc1a6834f04ee 0x2db458880b9006e 0x14e36c8033068e) (w 0xf8c24784370981 0x171427084bc8187 0xf8c06186750c86 0xdec23486571732))) (q (q (w 0xd3400484f104ee 0xc1402980370066 0x30e0d087da80a7 0xcc1a38b1100a5) (w 0x1e6a029c0b90186 0x24e04987b502da 0xd645c082f111f1 0xc14061864b013a)) (q (w 0xcc1a7800909e2 0x2e60c68053006e 0x279444887f90f7d 0x14c01b8033069e) (w 0x167205cc0090172 0x13c45c080a50772 0x14c04e834f0012 0xd3c01b80b90126)))) (q (q (q (w 0x1b6404e40538066 0x15fc27b4093806e 0xdc049828c813b 0x1bdc029409380a6) (w 0x27945cf87be80a7 0xd3c004809300a6 0x180405340338066 0x24e5cf887080a7)) (q (w 0x33417a89d10f69 0x44262803301da 0x1c402640a58012 0x1e5c23480ac80e3) (w 0x23f401b887101f6 0x3d400480c311e2 0x24a01bc0a50066 0x29447880370a2e))) (q (q (w 0xce01980f50012 0x19da01bc2230099 0x193c36d8b67091a 0x24e30786f710f2) (w 0x13d430789cb17fd 0x1d740808b20814b 0xd04381871501be 0x6b4446889700ce)) (q (w 0x29ac19382c1183a 0xb0441e814f17b6 0x1dea056c1ad0c16 0x2e62c68d110d36) (w 0x23430b846d17fe 0x62c3f18b671452 0x17d2046c64f0dee 0xdf434d850518fa))))) (q (q (q (q (w 0x101c4f8877b0ba6 0x1bdc357864f0b1a 0x1abc05680088187 0x29444484f1009a) (w 0x2ffc3f2886316ce 0x1bdc0c5808d0186 0xca004c7e30c9e 0x2443e83591182)) (q (w 0x2960ea8ce0811b 0x27c42b1849313f6 0x21f437b864f011a 0x1b044f8858f0012) (w 0x193c357808d0dd6 0x272a046c0090dee 0xff2056c6eb104e 0x31e50680c3890e))) (q (q (w 0x340206fc67f133a 0x46e02380e3804a 0x5dc57f411d917e 0x1e6400887968243) (w 0x4de0bb87ce8253 0xb720a1c0e10a75 0x1dba0b6c3bf06be 0x14343c285130022)) (q (w 0x5b60b683e882df 0x5bc3e783c71285 0x11aa0b6c16d0ede 0xc24589418d8212) (w 0x64616e80430c2e 0x1e2a0cbc40302d9 0x1db41f38b77045e 0x60c26e8bf7064e)))) (q (q (q (w 0x1f3c41683410036 0x644026860702de 0x5b40d083c70ed6 0x148a0e2c3bf0086) (w 0x10540628345032a 0x94431b8681038a 0x6b441688170b82 0x6440d0804d0c0e)) (q (w 0xf1c3b380bd0086 0x1dac0b787cf077e 0x2412062c19702da 0x1840d384250162) (w 0xadc660833f0442 0xe6c0ae87810016 0x25742a08533057a 0x1d9c265860b009a))) (q (q (w 0x1f3c0cf83c7076a 0x1db44c986b702de 0xefc1b48635086a 0xd7a005c5f7018a) (w 0x182c3f587d71286 0x644026415d8c02 0x2c3b7815d02db 0x5bc3e783bf078e)) (q (w 0x2e1df85f716da 0x14f461183270749 0x18d45c482dc82bb 0xcb20cac53d115e) (w 0xb740c1823f006a 0xd0406687810036 0x308c2758327066e 0x1dbc29e81950a4a)))))) (q (q (q (q (q (w 0x5bc3e78993078e 0x6561df80c50016 0x110404f80bf0225 0x1504299839b05a6) (w 0x2ca431a895d057a 0x68454b88f30d6e 0x16bc05e804305ba 0x264c1e383b50ece)) (q (w 0x1f3c0ca84350eda 0x2c1df80c502de 0x1b0c3a68af6813f 0x24143ab842d0846) (w 0x33042a085330736 0x1afc594863512ba 0x2a5c479804d0d6e 0x10c16e81910342))) (q (q (w 0xed43b3809f017a 0x16bc0058993078e 0xefc0ca84350eda 0x2e0b787cf018a) (w 0x106a04fc61f0099 0x18cc01940c58b0e 0x5be31585fc8227 0x2b820c8c6f5037d)) (q (w 0x14941a541958c4a 0x686005854c832f 0x24fa0dfc60313c5 0x189457341c58c4e) (w 0x72e19b881a8393 0x18420e6c51b0fa1 0x1a5c34e41ed8a7a 0x85630282d4840b)))) (q (q (q (w 0x2b9a002c1ab0009 0x232414042178496 0x87621f85228433 0x132111c2af0099) (w 0x186c02641bd837a 0x8be309804c844f 0x13211cc6170099 0x82c026423f8572)) (q (w 0x92e153804c8417 0x132129c2a50099 0x1f402642118422 0x206040804c80fb) (w 0x132041c0830099 0x70c026407b80f6 0x79e0f3804c8387 0x1320f4c1e90099))) (q (q (w 0x70402641eb83d6 0x836106804c8383 0x132107c20f0099 0x87c0264277860e) (w 0x896112804c843f 0x7ba026c2210099 0x7cc0e741ef83e6 0x10345e18782839f)) (q (w 0xf0c1e08c730f9e 0x58c1b98ada83e7 0x2f6c0b1c15706da 0x774160839d134e) (w 0x4dc09883708443 0x884028878118e6 0x14345ff853d00be 0x114422283b50ece))))) (q (q (q (q (w 0x1db43d684f10896 0x1864113860f0ede 0x25743c140518bee 0x4de2998a4e80bf) (w 0x9fe1da87670441 0x173a028c50900a1 0x238a140c5250336 0x1eb2143c52f1362)) (q (w 0x128452d887906ce 0x25742d08783094a 0x5dc0d085090ede 0x18d41e083b50ece) (w 0xf1400585250b92 0x1e020d0ca8f00a2 0x73a0d0c1a10066 0x8845ff41cf84be))) (q (q (w 0x11141da87670a1a 0x8860d0844b08a2 0x73e2e781cf0b91 0x1e0c32285e911c1) (w 0x8843d688790bd6 0xf140d081cf0d12 0x68602883c10016 0x1e04110c1150449)) (q (w 0x1dbc4d3849b03aa 0x142408c80ff022e 0xa041e183c10a0a 0x4661e2800b00a2) (w 0x1e0405486f704c1 0x1dbc54f81f30036 0x8fc2b185090a02 0x4642b18c290f16)))) (q (q (q (w 0xf1400582810d62 0x1440d0850d17fe 0x17fc222844b08a2 0x1e0c1e088790f5a) (w 0x1d9c284876f04ce 0x143c3b64051876a 0x4640288a8e8233 0x27c0408abe80a3)) (q (w 0x2ffc1e68ac88103 0x1114284850d0ede 0x464302844b08a2 0x68603080510ed6) (w 0x173a0f9c649125d 0x87a12fc2270d52 0x4f416e80a90472 0x4f60ce819f017a))) (q (q (w 0x1e2c0d081d10f09 0x134041807d0eda 0x25340da89e103aa 0x17e44888aa30426) (w 0x137412f876b0b52 0xf140058767076a 0x2a43c08337027a 0x24b20cfc2770582)) (q (w 0x25343b583cd036e 0x29c3c280510232 0x1f3a144c2c1066e 0x17fc3b686d50a2e) (w 0xcdc0cf876f0512 0x4f405482770f02 0xc9c4c68780833f 0x1b5432881f10b42)))))))) (q (q (q (q (q (q (w 0x127c3e781a50a7a 0x10e428b81df044a 0x1dac3b682810106 0x2c2fb85f90bfe) (w 0x175409e83c1078a 0x27ac3c2413d8ede 0x1dac28485150eda 0x3e42ae41f183aa)) (q (w 0x144c32887f10596 0x11141e181a50016 0xa260ce824308a2 0x18d43c1828712b9) (w 0x74c35483df10f2 0x2c14487810066 0xf041e181a5078a 0xa1e0ce844b08a2))) (q (q (w 0xea44a681831269 0x1e04144c95306b2 0x69412d81bd0ca2 0x96e105820d03aa) (w 0x83410781e9050d 0x25a4144420f84b6 0x7c212dc6510f02 0x83c3d6825b0336)) (q (w 0x82c10681d5034a 0x83640a8be483e3 0x1e12107c6af16b9 0x17e412dc119014e) (w 0x45409e42878ed6 0x180424d87810152 0x14430c8785014e 0x14543b78415050e)))) (q (q (q (w 0x66c0298784850f 0x29c556405380a2 0x14c3b585f90513 0x1eb428a876f050e) (w 0x14e1e283c1041e 0x17e430082810ed5 0x1eb400582890bee 0xa1e1e283c1041e)) (q (w 0x18fc33486630135 0x2ae421c87810d16 0x20c24d85cf0b9a 0x17dc2fc86010ed6) (w 0xf0410787ad0016 0x96c1438053078a 0x1cc2029c35d082a 0x2ec2a2870514fe))) (q (q (w 0x24440da81b301c6 0x2a4130409b929a 0x1bdc12dc1150367 0xd043c0801b050f) (w 0x27dc2014289866e 0xa362a284468517 0xa2a14cc0bf132e 0xa643b383b50136)) (q (w 0x2a8c488894d036a 0x13742ff85a90582 0x26c12b89de8137 0x1db42ff89490512) (w 0x6d62d487cf00a6 0x14243c089bb0f09 0x6d404780330517 0x6d63e783c30016))))) (q (q (q (q (w 0xa8e3f6894b05bd 0xea40a4831f0271 0x13bc29786d7064e 0x19400d80ef0306) (w 0x1f404885130f9e 0x1e040548115044a 0x18f41e18451041a 0x6940f881c10c6a)) (q (w 0x89c12f85c9033a 0x1961e2800b0d52 0x4540c1857505c1 0x1e0400d87830152) (w 0x24619b83410512 0xf140da815f0f59 0x14bc59741398782 0x1a2435984ef0f0a))) (q (q (w 0x17a43c2415f8016 0x17ac3228c610dba 0xf041e183c502be 0x6840ef415f8d6e) (w 0x92c3c281d3033e 0x191433088c7046a 0x67e3d6844b0ed6 0x10ac66083cb0579)) (q (w 0x1bf408a86730c6a 0x329c0f9819f12d6 0x3bc0af87ad0b52 0x1e0c35b80fb0036) (w 0x18143b383b50272 0x111426080650ed6 0x12a420a844b0b22 0x734482419f8f16)))) (q (q (q (w 0x1d9c1da832f0122 0x7cc347844b088a 0x329c2d48605167a 0x1dac0da87830d6e) (w 0x7cc04d859100ca 0x16a40da87830d6e 0x1dac30285910f5a 0x2a437e409180ca)) (q (w 0x19940e9867903be 0x57c24f80b70112 0x309400d80ef0302 0x67c3c1823f00fa) (w 0x1dac04882390272 0x1f3a032c59100ca 0x1db403280898a26 0x1db2032c16d0a2a))) (q (q (w 0x1f3a048c60b0a2a 0x144c0138285051a 0x26b416f8685058a 0x13740d68a3b105a) (w 0x1f844a581ca8137 0xa8c0d285d10c6a 0xf0c04d876b0d52 0x2c3c08043066e)) (q (w 0x100c0328091078a 0x183c13f87ac81df 0xf1400586a9039e 0x22403285150eda) (w 0x2244a4876a8113 0x127c597413980ca 0xa0c0f7415f8f06 0x2d9c2fa83af033f)))))) (q (q (w 0x1e0c5e686f70d5e 0x114422283c1078a 0x18dc5a981c48343 0x26ac61d41b59486) (w 0x8740da83fd0d9a 0x28a0dac6c318c2 0x1abc32782371922 0x6d43c181a10dee)) (q (w 0x4e43d685150eda 0xd0419f801b0306 0x1f3c04d8897064e 0x2443b383b50a26) (w 0x6b4077840309e2 0x6e03280890ed6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,357262081580970544754699716893816150919339007162410165617930998611989),(2,262469584605138265085242023954),(3,139649050722388),(4,9408879932265526206560),(5,108311694327940),(7,119860593524869),(8,15100207189),(10,119860593524871),(12,119860593524883),(13,959346993972412469),(14,1031441974760751156),(21,140202094542912),(22,9445602263832003248180),(23,8523259949),(24,139652204601428),(25,1581108),(26,116561655931021),(27,8560118003803140194344),(28,604184865318429938479321612437),(29,807168341448865030987638505513),(30,1098981675520647220),(33,1573027),(34,257515709381282297887949234194),(35,4161183751),(37,144295842289559092201246081758410215489540),(38,8560081975006121230376),(40,8449577148749100138628),(41,77076437321213654103785569),(42,1035937875927834652),(43,1148548762098712766),(45,454903697760395269),(47,9371603588666186629212),(51,3837377677628094783524),(52,9371846795141497995361),(53,31435871731116695655612432),(55,1771072099552969424901),(56,9195020328),(57,8560320682279045922876),(58,1098979475155214388),(59,68916593795120337542373417),(60,1008922871139590228),(61,9195003944),(62,9731907624),(63,7895778474032449994817),(64,905332389907144744),(65,13490004008),(66,110016271389517223442087956),(70,1148544913606451296),(71,64383048409769162318782516),(73,77077544427636639535734946),(74,468412297619251205),(76,436901396831928373),(78,47834259382294),(79,15638011944),(80,76774168945773310303076384),(82,11207950423),(83,6980034645),(84,12953526312),(85,69218825511269061469970484),(86,5192928283521803768453551821955104),(87,262474723536031839884859965448),(88,8523472967),(89,3910988990995329368068),(90,140202833731774),(92,9408884439713444389057),(94,1335399),(97,4095636603756207259692),(98,1148541615004549206),(99,314473645979548504753575411756),(100,9408884439714115485872),(111,314467599985242747516731375660),(113,3099219652964123844614),(114,1008923424519667808),(115,572015433302425665),(116,959351393092788276),(118,10537312308),(120,10000310324),(121,47832111587335),(122,14295408692),(123,35738289086512),(124,64382089098034530724585524),(125,53331213131793),(126,1013427578131193942),(129,46732801245213),(132,6376087612),(137,869283245211688981),(138,12953460776),(140,968354193227153480),(141,25389729846883475748216853),(142,3099332256699643035669),(143,69825498619970),(144,123154966519841),(145,14647097636781151133702),(148,1013427578130792464),(149,7896075759441578803286),(152,436895898267099168),(153,468429893160804397),(154,1013427578131185728),(155,6510305312),(158,4300326451106734265686111908847656),(160,69821203193877),(161,6936818032816577208460),(162,7248511027),(163,995401083450130587),(167,468401852191678500),(169,3355713563),(170,3355779079),(173,53332488618047),(174,73751042776026291164971060),(175,628936711718100868470667968599),(176,8523096087),(177,32040113216937033692708887),(178,69826370871318),(179,4685828813179796537361),(182,1335336),(183,12885778485),(189,314468810202492093086023884866),(195,64987585093062865529241641),(197,1153061708313092311),(198,53332421345312),(200,1148541614803247264),(201,4021858626415561875464),(202,4021840609816753848364),(203,70126147029240944149037108),(204,1819512527936544812),(205,125905154768936),(207,105014568730665),(209,140200686117036),(211,69827176079407),(217,77380661164105355031191592),(219,32946955209644890424516645),(220,10773348923201055662084),(221,722987209224468274106188791845),(222,95118829191208),(223,463922444504735785),(225,90718635196456),(226,33551455035463848864268334),(227,17614380495505692020844087172137107460),(228,32946918338680239438708780),(232,79328117770472223992109018159989589984336611633176580),(236,3837377681477190885412),(239,8560118009300698333224),(242,17614380495507808194439742183734132740),(243,96218475716648),(244,127005338427432),(245,127004801294376),(246,32039965697035886888763408),(247,95668719894569),(258,9408911450314413629510),(261,97317987590184),(263,1148544913740734662),(264,101716705206312),(265,454899300049502253),(266,3726625152293264719880),(267,269902968788186869195566759985),(268,3910993494593413103620),(269,3837386691974577856580),(271,8560118009300832780328),(272,8560158546095525396520),(273,11879686184),(274,8560118009300832550952),(275,15638241320),(276,9445777926760680521892),(278,9445881511201511907504),(279,128108608659496),(280,17614096561584327188257083269163991089),(281,1769972931565568044),(284,15638257704),(285,6107603004),(286,67076987822125),(287,11879456808),(288,9003051565391755378821),(289,102266259734690),(292,3557007380),(293,11879702568),(297,97318524297256),(298,463910898491703337),(299,7449518127),(300,1153052362061512877),(301,9445881489758014906408),(302,53332018831392),(304,77380661164109754017267869),(305,3578965623613214162973),(306,269901457077410939608659959829),(307,572015433302581314),(313,3355828239),(315,12415565864),(316,247607655189311302961283088390),(318,631425288912419899384035377314),(320,8560320698773867495464),(323,1148524018724479016),(325,64382384101802529755242588),(329,9408879932814342496418),(330,262468981064588178354757353476),(332,29319550552490896521216004),(333,240188176235980160128348815392),(336,32038895664264827462058000),(342,32988906004525),(349,2150145891370613264440178894028844),(357,12550823988),(358,12013690932),(359,74357940935334443680751763),(360,7896161312436369399858),(366,1884323),(368,58337459990946486665592924),(371,846777896022474804),(372,9002857885867223318580),(374,9002839868169239298100),(375,9002857882567748780084),(376,8523595838),(377,436896996167843869),(378,53332153114644),(384,53332488618063),(385,5838954549),(389,40805157536115261268631572),(391,4094124070),(392,9002853371271070253108),(394,772460822341068900767429617575910729557109185769000714244),(395,262473515053073712206959779880),(398,71939794170730649237487668),(402,56628070391816),(408,59379332644893),(410,572010483352510493),(414,1026935627428962436),(420,869298643609600157),(423,106115556941876),(424,67076786659347),(425,851275997957562420),(426,1071983719337238694),(440,2150192940648667375355135791743041),(442,1022418281489211444),(444,122407650382624576653246496),(447,12886466733),(450,8187912261),(451,35738289020960),(457,15053115179580162408514),(459,1842030526073380910),(460,8052379083746471807875246555832326),(462,56629010014249),(463,262470492037476332793661743148),(464,2150175601326982523293919311396896),(466,604171565252566992884712636468),(467,1022420481855356980),(474,80273342496835),(475,262473514794756239832910438404),(477,1148544913673625776),(478,77380661294670157846200361),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(488,262474724200294794715707490369),(491,11953940561512800755716),(492,1099004218328064201),(493,8781695140107338227888),(494,8523489359),(496,26296571781038489540403204),(498,144297005587189147950481877954389386559520),(505,51682885574663),(507,454916894383153205),(508,486445391383535689),(509,463926289976598566),(510,4095636594410358423596),(511,572013232198787125),(518,9408852905719624155286),(519,631424986976031819071848169606),(520,77380661420849021664755887),(521,35738289086481),(531,117656200593472),(535,572010484829167648),(542,8523620437),(544,15053020595190753755202),(545,53332421566486),(546,923326993851793540),(547,3099179116718851145732),(549,932334193106534532),(551,3689691127350883926025),(552,986377388634980484),(554,50583239294995),(556,262462633392378466706752110620),(557,468425493705203782),(559,572017632728326185),(561,47834259169287),(562,38387305941911552959955004),(563,38387195144353520189653036),(568,611612505554079163135789662260),(574,554652753648450968790898384948),(577,468430990793498671),(580,15089828512195668254741),(581,954848889419759649),(586,9445746397714998100125),(587,127008962355252),(589,8560320627847918526517),(597,101553347930352102320373776),(599,572010485164728352),(601,1153047412447191216),(602,7748474768760792842387),(615,14647120165776485146642),(616,56631627399206),(617,47833655091207),(619,16443416628),(621,32038489759326863750217732),(624,1112490274037334068),(630,9445881521099197178046),(633,4415991295129868275898312370162379153788649478),(634,127008962699471),(638,59380138156052),(639,9076901588234025877654),(654,3394583755116859719700),(655,1099005318041018569),(658,16443547700),(661,9408839394919600980130),(662,77078282130749906077515828),(667,4685941425714160476201),(668,262471398731841019023376564228),(673,436891499951816733),(679,9408884439712974512304),(681,110016271425549869557055508),(687,1130504672546816052),(699,954868684588482621),(702,15905841244),(704,32039928803546089866297350),(706,314468810091798115645391388725),(716,46733270949908),(721,604172774658092072706648473652),(725,1013390189500858454),(732,53331481927712),(734,722988418740655753939327975428),(742,1062977070777794724),(745,1153061708313116883),(747,4362412049),(750,51683154108442),(752,633893310308999296356407574662),(759,1071984270166769830),(782,572014334193319983),(790,941309501624582152),(791,7248289851),(806,1648386740299874350),(808,4362510372),(809,9076843046387410395302),(812,6174498869),(813,9445881510652964102334),(814,35737148137504),(815,4362510356),(818,15906668685),(840,1040478),(841,1153061708313116862),(853,1022418281489924148),(862,454907547729051716),(866,1044961022799355956),(867,4021840607618468773892),(868,486445941139210300),(869,17614380569794185001388756693380546564),(874,436895897931448373),(877,9408879935014238273736),(895,1751936540138848260),(896,117662039146582),(897,1751958533056086060),(898,1787965337157812228),(900,1823994134176776196),(901,1842008532686258180),(902,51682885484566),(904,9261373541367915528358),(905,15089760920264280948740),(908,10219973647878851231810),(909,3318043),(911,3219749),(912,3252517),(914,3350821),(915,262474118076930293647676858374),(917,130307430523052),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(923,32038674262801896899411984),(925,3350833),(926,1148552610657673382),(927,17614137148688570892724093505833017390),(928,1144038014773264510),(930,3252549),(931,1013427578130890780),(935,3318087),(937,14942340130748496445506),(939,14610298737421724516418),(941,6510092348),(944,3318097),(945,1099005318040944749),(946,2028404386586195586886435954900998),(947,80273342496875),(949,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(957,1148555359436914881),(958,1819515279198765102),(960,864771401797632064),(961,1143994578694602878),(962,963850593599782998),(963,702640713217089569),(965,657604719426961424),(967,8302016735550037934284),(969,9408839381174766108724),(975,468396903785209861),(979,118207835955252),(980,1035951623716372582),(982,1035908187637710950),(990,468400752277233669),(993,959367887646392372),(996,60480052568105),(998,9408879931166014644374),(999,1008886589873487968),(1002,6778691661),(1004,4362461201),(1006,1148545463630962895),(1008,59379802447925),(1010,9408879921819226218658),(1012,6788856733270719143988),(1014,50581561843748),(1015,1148555359436914878),(1016,990909030104334388),(1017,6510272577),(1018,57181383336013),(1023,5839003701),(1031,34088216305711),(1033,116558702321757),(1039,32040260853939468195242022),(1040,35738289086505),(1041,32038784961277988551409668),(1042,67073766473773),(1056,125357748199465),(1058,571992889958408224),(1060,314470321470415540720478142508),(1063,47833453936662),(1064,5839003698),(1065,9445881518900643741918),(1066,1148544912062988454),(1067,9445804950009323200717),(1068,8523538485),(1070,32039670441028920833007637),(1077,69823350874153),(1084,140203236565190),(1090,2150175607070007400802309141545004),(1095,14610298739071461736514),(1099,3959857188),(1102,4501275802401721557015),(1105,1010191112280821755587106193452),(1107,12684369985),(1108,463922444504809545),(1109,463924093772251215),(1111,59379802611780),(1112,6788856736019498213428),(1113,468430990793293846),(1114,463922444504735766),(1115,1040481),(1116,8254898198),(1117,103910359081028),(1118,51682885394454),(1119,4161183766),(1120,5838979125),(1124,67),(1125,67625804152854),(1128,963875883843239997),(1130,6443139144),(1131,15100182600),(1132,6443155528),(1134,77380661366797576711749703),(1135,105558754000960),(1137,3557064724),(1139,17282012711237326575327518455906025508),(1140,8523726910),(1141,46732801286149),(1142,69827176415297),(1143,1035953273654026336),(1149,17614339910880350967769306588158156806),(1152,101709120962600),(1154,262470492037476332793191841836),(1157,959370087072161844),(1159,83419017873729301931794436),(1160,4026966036),(1161,963872030854643752),(1163,69823350833184),(1164,936854835097075848),(1165,954851638131720256),(1168,468430992873914404),(1170,50583239622676),(1173,262470492295739760873408970758),(1174,32644834507272614939369522),(1179,69823350849574),(1181,14610042008051426590736),(1182,12013199425),(1184,4949482416688577983912224267509798),(1185,53332153114692),(1186,35738289135648),(1190,4026966052),(1191,6789185535631103860788),(1193,4161183782),(1194,5704917069),(1196,747666814557536356),(1197,126455716831366),(1198,8523710556),(1199,69823350874150),(1201,50583239688243),(1202,8412616123095850721344),(1203,9445602264932790042685),(1206,1148555905367113890),(1207,454914145604223049),(1210,414377898519330836),(1212,16845873244),(1213,74357940935341591244529842),(1220,1026930671908069381),(1223,495453140528119846),(1224,59379802611732),(1227,6174695484),(1228,50583239688252),(1229,126459138875433),(1232,436900846605959197),(1233,122602056810528),(1234,5839003686),(1235,3557081110),(1236,6788856729421622968349),(1244,4362510374),(1250,8523538497),(1251,47834460299284),(1253,1153052362061488304),(1254,4058752127208035762198),(1256,46734747344916),(1257,14905446628855839596585),(1258,3837377677628094578708),(1266,1040471),(1272,1148544913472233662),(1273,126457259827241),(1275,463918595878494230),(1282,127558852305022),(1286,69827176546369),(1288,8301827554674377588872),(1289,55528894308372),(1290,9408947493955041632418),(1291,67076719624269),(1293,16118654228998587969906427055126519812),(1295,9445881521099733975103),(1296,1026926275203768384),(1298,314468809833471633322033012780),(1301,59379802447901),(1302,9371972920119111884869),(1303,4362584093),(1305,74357129228999522687541286),(1306,139644487000149),(1307,1153061709118496863),(1308,532509),(1312,1099008066954502340),(1313,486445941139406884),(1320,4685896383670572982345),(1322,1153061709118496958),(1324,5838979091),(1325,53332421550112),(1327,4362469408),(1330,8523726945),(1331,860284847150874779),(1332,67074571878445),(1333,55529364168745),(1336,57181517258799),(1338,53331616145440),(1339,876636),(1343,6174498845),(1344,140203236565158),(1345,69827176046639),(1346,6510256195),(1348,414377899123326996),(1352,1026879545892315177),(1353,20272877106370138091793196425368715270),(1354,468430990793490473),(1355,89618654216292),(1357,56628405936150),(1358,6174416941),(1359,5704687645),(1360,6174548027),(1361,468430992672440327),(1362,3837386693622905561120),(1363,51838968271814954476230931197766385580777506594726945182208802820),(1364,3837386691975785865248),(1367,468429892825489444),(1368,17046528094),(1369,139652271947848),(1370,15089819494550180372486),(1373,1148544913740849353),(1374,4058752127208774099017),(1376,262471398990104467996261335084),(1377,69823350923296),(1379,4362559520),(1387,50033618231368),(1390,436899745617936407),(1393,1144032512986611838),(1394,1144031961552789569),(1397,262474118261451777580300820486),(1398,1153049061915754605),(1399,53332622876704),(1401,2555838656236901012812690897838146),(1402,252559716987521837668862312452),(1410,56631627472937),(1427,9445602263833815416865),(1432,5838782483),(1433,66498484090639526938181777),(1437,67075914219597),(1438,468429893161033801),(1439,1067478469435760772),(1440,7822320292945063223346),(1442,140203236532443),(1443,1918587496001439842308),(1445,56629211316271),(1449,572010485164662857),(1453,9408870925062982385760),(1459,1148544911525945506),(1460,454910296508121096),(1461,1044961020786016365),(1464,83019436843090),(1465,9408848375174713344096),(1466,6510272597),(1467,3837359656632179826705),(1468,7084198295983431950400),(1472,139652338819167),(1473,53332488675408),(1476,1099008066954502308),(1477,685850821877394178768682688578),(1478,3837377684775725768740),(1479,454914145604149268),(1480,50581897322528),(1485,1108012517094449353),(1487,6510272541),(1491,9408884439714182586569),(1493,1153061709118496990),(1494,4362510365),(1501,105007722922001),(1505,8523595841),(1506,262463237744544753136515039236),(1507,53330676531248),(1508,6510092336),(1511,69825498636353),(1512,436900846203306001),(1517,29140413947945),(1518,69823350931504),(1520,69823350849558),(1521,69823350874134),(1522,35737685082148),(1524,1049465172316979241),(1526,9445881511201579065520),(1530,7248502869),(1532,1918587497101152796676),(1537,35738289086496),(1540,262470492037476332790507159556),(1543,8523137046),(1545,47834460635158),(1546,9408911461862038323398),(1548,69825901010991),(1549,1148545463832068262),(1553,53332018757692),(1554,69825498357789),(1556,53332622778385),(1559,50581092057133),(1560,47834259144711),(1562,1765472083670319150),(1568,35738288914461),(1572,1148544913942175945),(1576,11207893057),(1579,126459139653737),(1581,631423777755100336306609701014),(1582,9445746381771073061040),(1584,69826371133527),(1585,14942322109752514502662),(1587,58830784634918),(1589,32989308690452),(1590,51682885386247),(1592,427877702889340951),(1593,53332622876737),(1594,6308945939),(1595,69822545518633),(1596,17614339982688731633137785590465757223),(1597,56630687735849),(1599,57181517570055),(1600,4685941425713019625513),(1603,53332018872340),(1604,69825498636350),(1605,12818505781),(1606,9076870068535266394247),(1607,6308945990),(1617,56631157776457),(1618,4161232934),(1620,6107603012),(1621,55531444805705),(1622,454917443333464069),(1623,463922444773285961),(1624,3837377684775725506565),(1627,1639370194458026028),(1629,56630687899713),(1631,144297005627674729323015748231728120111110),(1633,1144000075715584033),(1635,7084252339178826293312),(1637,28412966872730374338822148),(1641,56630687834153),(1646,2398355985748044619813),(1648,6308945958),(1654,1026930679089012800),(1655,67076719550524),(1656,414377899861377029),(1658,1035937878343753792),(1663,4058752127208035762239),(1672,9408884439714182652111),(1674,140203236565127),(1675,123314344747336098625716290),(1677,963875880353570880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc43e7852f0515 0xcc02183c30a26 0x12ba00dc00b0036 0x1e2c3c1878502fe) (w 0x105404080530232 0x10c1e087810016 0x226113828080cb 0x1f3c03288b10ed9)) (q (w 0x9dc019801b0ede 0x2c1e280890ed6 0x1e3c3f4811880cb 0x111400d876f00ca) (w 0xcc021844b08a2 0xf14044876b04ee 0x14343c740658016 0x19429e80898f9e))) (q (q (w 0x1144222801b0ede 0x19601980430896 0x2462d780770b55 0x11204dc0650036) (w 0x2fc19d80dd1716 0x2e3c4b78c23035e 0x14f41e681d91956 0x1f3c08c80a38faa)) (q (w 0x181c03b87850136 0x1dbc3b383b50b5e 0xcc3c080650036 0x18d443c805e80ef) (w 0x17dc30085c90f5a 0x1e143e780a70a7a 0x1dac29280510f1e 0x1144225806500ee)))) (q (q (q (w 0xcc02183c1088a 0x6c3b783c50016 0x1e0c54b80528087 0x1804305876d04ce) (w 0x6c3b78767076a 0x183c5b5895c80bf 0x67405e82dd152e 0x17c053878500a2)) (q (w 0x6c3b7800b0a7a 0x442d5405f8ed6 0x6c3b7805f0f9e 0x19600d809100bf) (w 0x254c03bc0410431 0x944057885d09b6 0x36c0698a430fda 0x1943e7853d12ea))) (q (q (w 0x1d9c02f8607035a 0x17e021801b0ede 0x76461182d7171d 0x1814032c3cd0a7a) (w 0x464028876b0123 0x14c0af843880a3 0x2c302876d0106 0x29c2fb853d0782)) (q (w 0x17c0b680510f0a 0x14e00d876f0086 0x2c04081750f15 0x1db2005c16d0782) (w 0x15b4217800b14a2 0x4f43d688790f06 0x126c3c080a9022a 0x29c2fb80530ed6))))) (q (q (q (q (w 0x1dbc29e80510f0a 0x5b41e080430036 0x1144225808900be 0x6c02f816d088a) (w 0x28141e085ea8017 0x8e43c183c50c9e 0x2a0c39b401b8d5e 0xb1c13a80de8087)) (q (w 0xa6a028c2fb05fe 0x14e2d0847f0212 0x6c3c1405f8b3a 0x283411e80508037) (w 0x2842028c6b706ca 0x135c17740818312 0x17d40f782388113 0x2eac327869b0bd6))) (q (q (w 0x88c12582428137 0xb6c01281b8815f 0x8cc19782c3112e 0x4bc25a40bd8e3e) (w 0x10140f585ee817f 0x37e11f81de81bb 0x3be07881c305cd 0x3c60ef895b006d)) (q (w 0x1ed2084c22303bd 0x3d40768871138e 0x2344484119819a 0x9c471413993ca) (w 0xcbc002413d8052 0x31aa0afc8e31222 0x31ec019417f865e 0x67609c888b0313)))) (q (q (q (w 0x19142b186f70d25 0xbec1ac8cff09f6 0xcc16089e51122 0x42c09c888b07e2) (w 0x29c438851510c6 0x218c04182208343 0x7540d085f70bfe 0x67405481391116)) (q (w 0x1ed40d281028343 0x454438826103be 0x1f8c2fb86f70a2a 0x2a401989e51122) (w 0x2352081c19d0106 0x40e4318103014e 0x1794340810b13ed 0x40c0d085ff07e2))) (q (q (w 0x11f2081c1391116 0x218c00586510232 0x1c4041807b034a 0x40c41a8225043e) (w 0x18145b941198bee 0x13404188630bfe 0x46413b8651034a 0x20d44f288910bee)) (q (w 0x49402641198206 0x20d413b8651034a 0x84c0e8404d8206 0x218c444888b103e) (w 0x13404f82270472 0xb04328865f004a 0x20d44468277066e 0x13608c80a70206)))))) (q (q (q (q (q (w 0x8e44318cbb1115 0x4960818835013e 0x2cfc19e86570ce5 0x51c18d87f10486) (w 0x66c0de81170196 0x194426a82cd1216 0x1ec0d280e50016 0x89410f80710106)) (q (w 0x29c438804d024a 0x279444887e30232 0x20d46288103106a 0x269441a404d8206) (w 0x48452f40cb8206 0xa3c081883501cb 0x2a02026c04d047e 0x1804444888b18a2))) (q (q (w 0x1344f288910c0e 0x218a08bc103106a 0x17b41f586150852 0x7542e085a70bea) (w 0x6bc3cf8027003e 0x2f1465688d48233 0xbf417d823d06b6 0x1a1433e8681099a)) (q (w 0x40c41a888d1096 0x32b43844125814e 0xbf417f86830332 0x218c0ea84d31662) (w 0x1ad410785f5047a 0x134446884b0d36 0x193c3578103106a 0x218a09cc9e51122)))) (q (q (q (w 0x8f45e28855195a 0x22e434182c703aa 0xd6452c82fb05fe 0xfac2b181390fde) (w 0x212c09284f909ee 0x1344f28891111a 0x45e08b8103106a 0xa5c4e981991949)) (q (w 0x222c0858116824b 0x40c41a804d19a6 0x7540ee8b5a8207 0x40c44480cb022f) (w 0x32e02689e51122 0x224441a80091115 0xe740aa82188013 0xdf41d880a917b6))) (q (q (w 0x34c3da83490556 0x142443880d90226 0xb0448882d9004a 0x23444587e3111a) (w 0x238a06cc033064e 0x40e10c81ab0f3e 0xb040ee839d17b6 0x223412d8101020e)) (q (w 0x44e046888b0fc6 0x1ed454f850910e1 0x2a41d541138226 0x22fc54d8359022a) (w 0xcc046888b0226 0x193c06e40d981b2 0x6f40ef40dd813e 0x13e0f3804f0486))))) (q (q (q (q (w 0x323a089c56f19c1 0x51e1f881398ade 0x67611c81e90ca5 0x2a0d0c1dd131d) (w 0x3e00780150032 0x2404077803d0f01 0x89c0cd85cc802b 0xf634488528033)) (q (w 0x9f20d6c60f10ad 0x193c06481af84b2 0x6e60548c5c836b 0x191407f85d30819) (w 0xef40d082ff07d6 0x87a0e0c58703ba 0x12c4007404f809e 0x8e408a854f1396))) (q (q (w 0x10320e5c64f168a 0x1abc04d85f500b2 0x2eac34d864f0ba6 0x190433a40598b0e) (w 0x101c00784b70137 0x4c005405980b2 0x2a006c017001a 0x346c418401380f6)) (q (w 0x736065887c802f 0x73e1fb853d062d 0x24120e8c3370eb5 0x1f40ef41d39552) (w 0x17a0f9c23f03e3 0x84e19b820d8a7a 0x84a10ec37110cd 0x66c4a742139192)))) (q (q (q (w 0xe3c53887b91126 0x228c39a826906c2 0x87210fc2771192 0x14c19d821f1162) (w 0x16745508a7708fe 0x14f412e8b910b42 0x23240b6821304ee 0xb9c1e388ba80a7)) (q (w 0x65e113819b032e 0x6631a83c70031 0x14a109c7e910fd 0x64275405382ee) (w 0x9dc0cb80cd09fa 0x17dc62b853d0936 0x4c0ef401980a6 0x253c188824b009e))) (q (q (w 0x149403a822701da 0x17a009c19b04ee 0x13e42188130aee 0xe441c681330331) (w 0x14e2208753072e 0x14cc5508b9107c9 0x16a45528aa900a6 0x16e4027801310e6)) (q (w 0x17fc42188770fb6 0x217c43a81d102ee 0x1fcc43740198032 0x1b3c33d8aa28267) (w 0x17fc3ab81c90732 0x296c0e8c2c1185e 0x20ac09885a10942 0x17fc032853d1076))))))) (q (q (q (q (q (q (w 0x87e2508300843b 0x166a110c5690bb9 0x7444aa82238132 0xb040a9821f0442) (w 0x20ec4158065043a 0x14f441788390bfe 0x16620e8c0191062 0x1eac066803906ea)) (q (w 0x66c2928013032e 0x9dc4588837044e 0x20bc41887cb03a2 0x78c13c40198032) (w 0xcdc2d789b906c6 0xfe20cbc65f01a6 0x65c44483cd036e 0x6520cbc8350ca2))) (q (q (w 0x1b5c5c883610792 0x152c53f8c411332 0x16bc00987b50676 0x86c02941b78fc6) (w 0x1f5465585a9154a 0x212c0db8889079a 0x1ed2029c5ff111a 0x6de3f180131472)) (q (w 0x9a41c58173053d 0x1d4c4a7873b0332 0x18e40d286cd0882 0x2e343f487b50436) (w 0x1f5465585a907f2 0x6dc44489a9079a 0x212c0cb827700a6 0x17fc41a87e3111a)))) (q (q (q (w 0x6443888631116 0x7613b801c8033 0x143400c405390fe 0x48c209893a832f) (w 0xcdc1c58047048e 0x24445a583630ca2 0x4442383370582 0x74600c81970f52)) (q (w 0x8a400784b117d9 0x87637a82270336 0x16f420880210c59 0x1c844a784e10abe) (w 0x1d1c44781a501da 0x1fa4490821b0c6a 0xf342d483f91352 0x1bd413b801d10fe))) (q (q (w 0x17fc42388830fbe 0x65c3d488610022 0x8600c801103a2 0x21d40cb8cbb10dd) (w 0x4d2010c02110be 0x6601080190a1a 0xfd408381e31165 0xc9c593825c8043)) (q (w 0x34c55a87651146 0x87c03280210b02 0x30bc02a87b90f76 0x14f41608a9f1682) (w 0x2a413088c90066 0x6437b811502da 0x218c2ff80d880cb 0x6437b80651116))))) (q (q (q (q (w 0x33c60440658a1a 0xd04124818d01aa 0x5c40108a750a86 0x21dc3ed81b30f62) (w 0x1bdc08a85ff1086 0x21c442f88750032 0x143400c803300ca 0x6cc179805480cb)) (q (w 0x1bdc08a800d009a 0x641c1802b014e 0x1e4647404d80ca 0x21d4437885f07e2) (w 0x6e2026c065009a 0x3f408a86f91916 0xcc0328019009a 0x30bc28e40198032))) (q (q (w 0x143c00c404d8582 0x5dc464820c80ab 0x19602a81cd066e 0x19603285170031) (w 0x9c1db89551705 0x2b5c4a182f51156 0x14f4262883b082a 0x5c41988350bf2)) (q (w 0x640328839026a 0x5f4027406580aa 0x21ba027c8310f62 0x15441880cf8ffe) (w 0x6f4084406580ca 0x75418788e681ab 0xe340ef8225034a 0x2f241b18a5b051e)))) (q (q (q (w 0x2a9455480a7108e 0x21fc2d4827710fa 0x29c44080a7003a 0x21f4032808302ee) (w 0x29c02a809f002e 0x1a8c1d241098032 0x14942e685cb078e 0x2344198416d8c6a)) (q (w 0x145c084418d8e8e 0x265c64341098032 0xf1c03941978a7a 0x6e619d80739332) (w 0x4a0e8c5f910fd 0x9c0254013801a 0x78e56b894305ea 0x29dc0f181d11101))) (q (q (w 0x74646488ef0a7a 0x6409d84150026 0x86e02a810900ca 0xb2c174832700e5) (w 0x9dc0ef8813015e 0x66c0068083039a 0x17a114c5f70a4a 0x744409833b02fa)) (q (w 0x1054464822911de 0x42403280190436 0x20ac0f1405f80aa 0x331c20a813b1076) (w 0x17c41988350a7a 0x17e02a80650032 0x14a0e8c54b00e5 0x17c00887a90bf2)))))) (q (q (q (q (q (w 0x14e032810900aa 0x14c43881331061 0x174078405380aa 0x145c0294037806e) (w 0x4407e40538032 0x17e193816c80bb 0xe0c0158b750399 0x172032c05300aa)) (q (w 0x14c00c80650a16 0x89403c80a480bb 0x15443780830152 0x14c08a8019013e) (w 0x6600c851700ba 0x9ac023838711f5 0x5dc1b18bc90eb6 0x99436440539372))) (q (q (w 0x2a040ea89b880ab 0x181402a405d8032 0x73c4318889079a 0xb04328865f02de) (w 0xbe202ac05d066e 0x14f461789a702c6 0x6454081d50582 0x176417883b1056)) (q (w 0x20d402e8091106d 0x1762878055105e 0x105419b86d50399 0x228a02ac05d00aa) (w 0xf240828c2f0e16 0x118c2718c13079e 0x1b6c1f5847b0582 0x20bc302883710f2)))) (q (q (q (w 0x20cc262883b1056 0x18341e984f280cb 0x122409187510ee2 0x105423184e3009a) (w 0x20cc262853d00ca 0x20ac41d8835002e 0x642ea805d00aa 0x344425b800e80ab)) (q (w 0x161c5d5869b036a 0x178202ecb450dea 0x345443c80730a5e 0x99449640658dea) (w 0x19443f83cd0c0a 0x194432f81a5030a 0x4443082d1066e 0x196160800d00ba))) (q (q (w 0x8fc3758bbb0f31 0x12ec1dd81b5051e 0x1bd432786af00ca 0x8e402a805d0022) (w 0x17409a800d0032 0x64006823900aa 0x1960ab8adc80ab 0x1bdc0c580b9001d)) (q (w 0x158c3bd40738c9e 0x14f4367859b0d6a 0x153c338849f0c6a 0x1bdc3278239011a) (w 0x1e602a8019022a 0x15403c86f90395 0xf1c45740558032 0x14942e585cf0c6a))))) (q (q (q (q (w 0xbb203cc5ad0336 0x67401c82430596 0x16b424b819b0a4a 0x1e2046c239001a) (w 0x5144074079845e 0x9745c882170e66 0x296c5e4837914ea 0x2324432817706c6)) (q (w 0x1682048c53d1542 0x296c5e485730462 0x1f54458817718e6 0x14f455088c90122) (w 0x14f453b807904ee 0x240445840918a1e 0x14f44178079106e 0x6402a80910a1e))) (q (q (w 0x27e02a81b68123 0x30540f48353074d 0x29611c864f1836 0x8e412581e90449) (w 0x6c09787a68173 0x2e44a782430386 0x102c5b4806101aa 0x1ed407680a507d6)) (q (w 0x8e436c82771352 0x154431809f1112 0x24441a800d0032 0x110c02540918a1e) (w 0xcec106409f87c2 0x6a084c1e302fa 0x6745d38243059e 0x66c292851f0482)))) (q (q (q (w 0x1abc36c85ad092e 0x2182091c0dd0472 0x286c2d0412f8426 0x29c464841f0832) (w 0x27c2db8a2a82af 0xbd44c4815710ca 0x29dc46480a71286 0x244c097409f8a7a)) (q (w 0x27e29e8079013e 0xd641c78a5b0461 0x16842b1847f0fde 0x21fc0bb87d50b3a) (w 0x14f45508a771192 0x2324084412f882a 0x4ba084c53d14ee 0x20c06a80b912da))) (q (q (w 0x27c20a810904ee 0x24402a800d00f2 0x27e29e80190472 0x1e641780791441) (w 0x10c40a186650ce5 0x16740b5813f0f56 0x6c39e820f0416 0x3bc00a82e7074e)) (q (w 0x16dc06686d7064e 0x8e436c894305ea 0x9dc41b80dd0a7a 0x2e4121864f0ade) (w 0x8e413b808301aa 0x20cc00b80790246 0x64006853d013e 0x2440e6809100aa)))))))) (q (q (q (q (q (q (q (w 0x8e44e5807280f3 0x20e08a86f70c9e 0x1e602a803300f1 0x87409182110119) (w 0x2d14357800d1502 0x5ac0a6818c8123 0x18d40088135015a 0xc6437a84b70cde)) (q (w 0x1cac52a8665063e 0x9640da866f015e 0x1f7400784b71396 0x2d1437a805d0122) (w 0x1abc006864f0472 0xcc03c80550032 0x31d457a405580aa 0x15bc670837307e6))) (q (q (w 0xd8c08e40799182 0x13c09d865f0ca2 0x20c02a883110e2 0x2144437409f8032) (w 0x2b602a82c1013e 0x1bdc0d982f30f61 0x340568831022a 0x15404f886f10e2)) (q (w 0x8e402e80ce813f 0x27c37a81cb1062 0x27e02a800d0032 0x90a056c0331061) (w 0x67426c810f017e 0xb9c1d3801b037a 0x229c076827701de 0x9dc07680a50816)))) (q (q (q (w 0x17443880831062 0x64357809f0472 0x13c02a86d9001a 0x8e402e88710106) (w 0x6e02a800d0032 0x13e02a88710266 0xbec0da8a371179 0x1e3c0858363096e)) (q (w 0x2d1437a80910fba 0x6c4378239009e 0x1540068019013e 0x6e02a809f015a) (w 0x2cca027c0d308a9 0x1aec67740558302 0x19643984083865e 0x246464804f0e0a))) (q (q (w 0x321a04fcbc505f1 0xdcc39840a597f2 0xbba056c0b306da 0xb2c4bd40bf89fe) (w 0x34e3de8cf0819f 0x16e41d040dd83ca 0x774080810281df 0xb040aa839d1536)) (q (w 0x3cc223815e8207 0x29d43a941098582 0x3a087ca5b0262 0x25e41d7411d87b2) (w 0x1b5a091cb6714aa 0x4be29e8c23196e 0x13441fd8cb10629 0x7743e48b050b52))))) (q (q (q (q (w 0x13c47580768267 0x13203bc2c117b6 0x80430586d505ae 0x2f144d38077040e) (w 0xb04041804f17b6 0x14f453b88c911d6 0x1c940dd814e809b 0x1dcc3bb86c70e06)) (q (w 0x265c3de867f0d76 0x1b4c611812f0dae 0x1de29e8a77124a 0x5c4271810f07ad) (w 0x116414a89550e86 0x1940ad87030e66 0x14f453b88c906e6 0x154c27e410f861a))) (q (q (w 0x43c03b413f8a7a 0x2543de84ea80ef 0x1c3c251806c812b 0x1c0c15d81db02b6) (w 0x16ec0a782030412 0x1b5c33f86bb079a 0x29dc46486d31846 0x1b63fa853d012a)) (q (w 0x5c409b88851341 0xc34464837308b2 0xb2405d82fc821f 0x1fd4087806c8177) (w 0x2540268a7700ee 0x128c389406d8a7a 0x10841eb83b70e92 0x1de29e8a7702b6)))) (q (q (q (w 0x93c101820903b6 0x308c11d86d708c2 0x1da087c53d012a 0x76c29e815b12aa) (w 0x80c1048bf5115e 0x254087824d04a2 0x18e452140778a7a 0x14f403680770352)) (q (w 0x1b5c01386c680db 0x1de29e81971846 0x5c4271825d07ad 0x2b422c82950e8a) (w 0x14f453b837300ca 0x181c03b804d061a 0x4fa056c06d0c16 0x1c0c22c877301ae))) (q (q (w 0xa4011820081af 0x13ac00f806e8047 0x2b406b81d70046 0x14f453b8077061a) (w 0x1b4303860b009a 0x1bdc1a7802c8047 0x2102014c8390f72 0x193c016ca8106aa)) (q (w 0x1bfc0ea80d10052 0x1d0c032815505fa 0x19fc066846107ae 0x1b4c0cb8c230dae) (w 0x182c300853d1192 0xb2037c01b0c0e 0xa417e864f03aa 0x6c300853d00ca)))))) (q (q (q (q (q (w 0x94427e8145019a 0xa629e806f0686 0xb60cb80271845 0x94427e8027115d) (w 0x1b40118029005a 0x14f41b1801b009a 0xa65ba802a8047 0x732011c3630046)) (q (w 0xb643188891892 0x180430586071116 0x1bdc06c404d8036 0x1be1b1883480db) (w 0x134053887d00da 0x243c27540238046 0x6ba03bc3cd12de 0x193c52a83bb0c2a))) (q (q (w 0xaa056c4bb0dea 0x36600880d78a1a 0x472011c02306c6 0x27cc345869b0d82) (w 0x161c02e86ed1336 0x1bd400d800d0d62 0x218205ac5f7016a 0x182c05a87a9015a)) (q (w 0x2b600d800d0c02 0x7740208a330149 0x10629e8095064a 0x19141f580ff18b5) (w 0x7740d08a9505fe 0x45c44440a58d62 0xbba05ac20300ce 0x2d4087c1a501da)))) (q (q (q (w 0x1a2c34f8abb10c6 0x222c32787ef00ae 0xc9c5e487b5014a 0x6c1c5833b066e) (w 0x2f1454440578046 0x2cc083810117f2 0x3b402a852f012a 0x3c5e4888d0f6a)) (q (w 0x15c2c6858b0242 0xc9c19b833b0656 0x6c011838f0716 0x13c5e240579192) (w 0x29dc46489530106 0xcc41c40b58a7a 0x19c0d2815c822f 0x18d418e883712ca))) (q (q (w 0x1ad441786d30d9e 0x1fbc3e6868b0d3e 0x2d408b864f13e2 0x29dc04a80b301fe) (w 0x1b6405280090a7a 0x29601180570036 0x23ac1ce80b50011 0x176420e8aa6823b)) (q (w 0x7740d08a950902 0x48646480a7064a 0x21409fc50f105d 0x1c245a387751322) (w 0x2324080810702e2 0x2162b1853d0b3a 0x45c04286f70245 0x166c059816b0242))))) (q (q (q (q (w 0x14f453b80950b3a 0x6c011800d0db2 0x163400784570ac6 0x1b441a41218b16) (w 0x29408e81210247 0x8c00d86d900ae 0x2a0468a819e80af 0xafc0d280be814b)) (q (w 0xbe410183eb01fe 0x2fe0ee8a9505fe 0x16c0e381010165 0x143c121886304d2) (w 0x2234193814b063e 0x2d1c5c7886280b7 0x2cc08081070a1e 0x222402d852f012a))) (q (q (w 0x3b405f888b014a 0x15c358800d06fe 0x2234193838f02d6 0xcec3da832b066e) (w 0x8c00d838b0706 0x299c33a405b9792 0x22c02a814908ea 0xdfc00780ed0972)) (q (w 0x16342c586e701ca 0xcec3da805b0dca 0x5ac1938bc9066e 0x341c1838f0716) (w 0x113a02dc0570046 0x51459d84e30b76 0x28cc4e880d10cfe 0x2a5402082f90406)))) (q (q (q (w 0x10629e832503ba 0x32a410f87d51811 0x20bc41b8101020e 0x22e29e88c912ca) (w 0x45c05287cd0066 0x25453b86b10082 0x3fc00d80230a7a 0x285424f809a8083)) (q (w 0x2142cd800f0346 0x1b942c6858b0dce 0x25405980410ac6 0x1b6429e811d14ee) (w 0x15c3588023001a 0x16c091805b0036 0xac5e3887c80af 0x15e053802300ae))) (q (q (w 0x15c01183390715 0x2161608bda80b7 0x26e36982510d9d 0x22a059c7ef022d) (w 0x295454083550dee 0x2fe01581170c9e 0x1b9c05283550115 0x2fc02081170346)) (q (w 0x22e417c81d503ba 0x21404d867f0d6a 0x914011853d012a 0x16c01580570456) (w 0xac091801b014e 0x1434020c0a700b6 0x193c0d087a880af 0x43a02dc01b0c8a))))))) (q (q (q (q (q (q (w 0x77417c8203057e 0x1dc65587188117 0x2e6c2978861012a 0x1a6c23d81910faa) (w 0x2945d5878f10fe 0x22c3d486af168a 0x1bd424a8693007a 0x3dc441816b1192)) (q (w 0xe3c19388d10676 0x16c1c180a70716 0x8c020801b00ae 0x4a40768054807b) (w 0xf406285550bae 0x15c19388d101ee 0x8c00d80410716 0x10406c8383014e))) (q (q (w 0x51459d8194807b 0xf45e4804c8083 0x253442e88e280ab 0x226c4a981f900af) (w 0x20e401980778c02 0x6c01e86010046 0x256402b408b80aa 0x1b644a981d503f2)) (q (w 0xf430386010046 0x18f403940238036 0x193c624831d105e 0x1ce019883680af) (w 0x181c30585f700ae 0x8c02bc0290036 0xf402680550116 0x1ea428789f28047)))) (q (q (q (w 0x8c01e801b0c02 0x174052887e80ab 0x8c00880ad00aa 0x3401e85f70c0e) (w 0x128445140238036 0xe2412e85a10956 0x1cd43b08773025e 0x14f455087330e06)) (q (w 0x5dc255403d950a 0x17603289a680ab 0x20c02780b5178a 0x2a7453b88c911d6) (w 0x28c02a40658a7a 0x274c01e87610faa 0x232414e82911542 0x15629e8a9d14ee))) (q (q (w 0x6c011808380ca 0x129c25188a28117 0xdb40ad82a10e6a 0x14f454e8a771192) (w 0x1a141638040812b 0x25417c40418cfe 0x2a740ee8a710082 0x1b2c4b740958a7a)) (q (w 0x1f542d481331962 0x45c0ee8a71012a 0x29dc54e80650116 0x232401186d90a7a) (w 0x2b04020408b8036 0x2a5417c8485058e 0x2234464806f0342 0x20d414b8a7103ba))))) (q (q (q (q (w 0x4cc6558752812b 0x49404a87d5160a 0x1b40ee8a71106a 0x22c446888b10fa) (w 0x232401186d9014e 0xa4401e408b8036 0xf629e8a9d053a 0x45c2c58a1f00ed)) (q (w 0x12cc00786c10d62 0xf441c86f7045a 0x1804303889b1336 0x27cc2fb8023051e) (w 0x226c01e80290036 0x22c3008607009a 0xf6a014c0230036 0x162c2cd800f093e))) (q (q (w 0x1ad4367404d8ac6 0xc7402686350166 0xa3c30784f5014a 0x14f4014864f0baa) (w 0x8c03280550056 0xa82026c0a70036 0x1a1418782f904da 0x25bc6118b7703ea)) (q (w 0x1de29e83cd03b2 0x1cc03b8033027d 0x2a7402a802b009a 0x6c29e806514ee) (w 0x852015c0a70046 0x764655873f03fe 0x1363ea8291079a 0x194419b806f19b9)))) (q (q (q (w 0x175436c800900da 0x6c053887d0052 0x162c3f740658056 0xc7431e800f0d82) (w 0x1b632784f5014a 0x7fc09282150ea5 0xbe2037c3cd03ea 0x7ec03180bb0432)) (q (w 0x1a0c08c8003042a 0x1bc03385c113aa 0x212c05385d5079a 0x14d43ea8297111a) (w 0x143c43140038a96 0x193c357800300c7 0x175436c80090046 0x21f4032806d1112))) (q (q (w 0xac00d8029014e 0xc02680628007 0x24032806d1112 0xac425888d10fa) (w 0x8c00d86d9014e 0x254a001c0290baa 0x29dc01e805700ba 0x7f430380290a7a)) (q (w 0xb400d80230006 0xa4001860b0c0e 0x2fa457640038036 0x262d7841507f2) (w 0x162014c50d0005 0x8d437a864f168a 0x10465f85808057 0xef429783f507de)))))) (q (q (q (q (q (w 0x19d2016c1dd0b4a 0x31431e836300b6 0xa3c004887f005a 0x220c14b82910dea) (w 0x4a425f8011108e 0x1ea400d8023053a 0x63c46c80290006 0x6c14e81290022)) (q (w 0xa400185910046 0x241403082148013 0x18bc04087d5079a 0x199443f818d17ea) (w 0x19d4430860f0c6a 0x2432783bb0192 0xa441c186f5051e 0x444238883052e))) (q (q (w 0xa740148129097e 0x2600180230036 0x17dc30080c90f51 0xa409484bf0012) (w 0x8c147801b053a 0xc00880d70006 0x161c015852a8007 0x197414880ee8013)) (q (w 0x8e0bb8bc9158e 0x210c43b850f10be 0xc00d887110de 0xc014c8710fe6) (w 0x26940e0886e8057 0x1bd400181dd06c6 0x2eaa016c01b0056 0x213c2b183eb0e22)))) (q (q (q (w 0x214408581d5117a 0xd8c286886f134a 0x193c357802b0dea 0xae001802d10ea) (w 0x1bd45a281ad001d 0x21e420080290c9e 0x181c43a885f10e6 0x6c01586010c16)) (q (w 0x40c01940298006 0x61c122860110ee 0xa4418801b0db2 0x624418402b8006) (w 0x21bc00d80030052 0xae00188750056 0x7c1f5813d0851 0x29ac50985f51046))) (q (q (w 0x22fc43981d50202 0xd64052885f12a6 0x2eac349850f0d36 0x1abc00d86f710ee) (w 0xa441880330c9e 0x12e43cb401f8006 0x190442f86751852 0x158c2c6800f0fca)) (q (w 0x193c0c5800d16ce 0x294420402d8dee 0xb4349850f003e 0x1bdc00d86d9030e) (w 0x20c4015864f10e2 0x241200fc0030052 0x163c221827108f6 0x42c460830319c2))))) (q (q (q (q (w 0x1b040428a170ac6 0x27c427685630d6a 0x210c43b80331916 0x6c01488310dee) (w 0x21bc015864f10e2 0x29aa00fc003003e 0x246c0198c8b12ce 0x21bc2c886f71062)) (q (w 0x2d9c004809310e6 0x3400f802b0526 0x6c00180291062 0x98a004c5090007) (w 0xa1a00dc17d0676 0xd8c410401f801a 0xae060812c8053 0xb607080eb0f05))) (q (q (w 0xf6004857510d9 0x1682020c0a110bd 0xd8c023404d8a7a 0xb409380a9107e) (w 0x15a43ab8399007e 0x2dc0438ae31142 0x1e8403e8181047e 0x127c25484a10b26)) (q (w 0xfe0988009009a 0x167425484a103d9 0x21ec01f804d8b3e 0xfe46480091142) (w 0x39a026cab10099 0x22dc01f405790ee 0x217c01e8aee807f 0x2a7c3df403f807e)))) (q (q (q (w 0x13401f85750012 0x21ea026c0091192 0x1343d88009184a 0x2401f8041007e) (w 0x334185802c807f 0x165c2ca8098805b 0xb6450802c8083 0x2464093808715c5)) (q (w 0x12843d0802d00fa 0x14f42cd849f0952 0x1040bb883f0152 0x2832016c16b0012) (w 0xb2020c62b0c4e 0xb82016c03f087a 0x2a429e803d022a 0xb44368177105e))) (q (q (w 0xc401f816b0012 0x24661402d8012 0x122c01f802d087a 0x39a016c03f005a) (w 0x15a018c8c90082 0x2324073403d9086 0x296c0a98220807f 0x88c38584a50882)) (q (w 0x23ac1608155043e 0x47c00488a1009e 0x13601688c90a7a 0x1c241ce84810ef9) (w 0x55453283770446 0x14f40278c770582 0x2324004804d10da 0x21ea026c02d11d6))))))))) (q (q (q (q (q (q (q (q (w 0xac0b4403d807a 0x13e13783fc8057 0x20c402bc53d1069 0xcbc19f873080b3) (w 0x131c1e481c880b7 0x17627284eb0d9e 0x3e2030c00d0485 0x3413e4063801a)) (q (w 0x19e006809280cb 0x6d2036c00d015d 0x404382400d801a 0x110c1cf406f820e) (w 0x15ac579407785f6 0x11c39340818aca 0x136026887a810f 0x22e438802d10dd))) (q (q (w 0x24e44f80091101 0x2563138c611119 0x26641f80091065 0x28643e80091121) (w 0x28e44180091141 0x2b6488824d11c5 0xd945f18c7111d9 0xccc1568bdc815f)) (q (w 0x225c08d82fa8167 0x2ba05ac2c106de 0x22a2057c3370d6e 0x19f429c8abd090e) (w 0x20940d8845b0cf6 0x2b44a68105185e 0x17fc1f882c118fe 0x232c41240ad867e)))) (q (q (q (w 0x2b61f882c1015a 0x1bd436d80a50cb5 0xd94043895e816f 0x2264004887e810f) (w 0x2184004886c8177 0x1efc00487b2817f 0x316001887a8183 0x20ca064c5411a2d)) (q (w 0x31e446040cd81fa 0x346160856f19c2 0x35e44383ff0199 0x35a006c00d1755) (w 0x23240e685130006 0x2f42c18c3481af 0x33205ec69111d2 0x143406b40d98a26))) (q (q (w 0x2c41ee86bc81c3 0x28940e288e881cb 0x1f5465583cd01ca 0x143c43185090116) (w 0x232435b802f034e 0x38444480a1111a 0x1624006408b81ae 0x221c36d86f50962)) (q (w 0x8bc28b80d907fe 0x3604588c91102 0xbc35b81a70179 0x143400640bd86ee) (w 0x2842d780bc801b 0x36006808b111a 0x144c062408b93ca 0x34065808b0022))))) (q (q (q (q (w 0x2f628980ca8117 0x175406bc7f30115 0x28c029808a81b3 0xb6a029c5d501b2) (w 0x2e0206cc2d901c6 0x21c13a86e30a12 0x11c02080d90652 0x22fc19a80b3126e)) (q (w 0xb0426e85d50116 0x10602983650db2 0x8e408a81f100d1 0x1fb40d284270012) (w 0x2a409d85450682 0x175404580410132 0x60c284812a80a7 0x141c21340698152))) (q (q (w 0x26403480c100a6 0x232403c40538082 0x43406c40698116 0x31b466540798582) (w 0xb0416d82d9004a 0x22c179856f004b 0x14c034882e810f 0x269a034c0410baa)) (q (w 0x408588c115d6 0xcbc19f883b00d2 0x13740208053010e 0x34404540018baa) (w 0x14c043832f067e 0x1eea020c5d509ba 0x402088a1003e 0x1754045805305e6)))) (q (q (q (w 0x22dc04540018a2a 0x600080418baa 0x221a016c50f0059 0xc029c87b16ea) (w 0x10400085d50116 0x42ea808b005a 0x406b88388003 0x42c45a882e8083)) (q (w 0xb0402088510ade 0x95c241827a8083 0xb040f0827314e2 0x27343bf864c80d3) (w 0xc0c085857f0e6a 0xfc4034816f015a 0x33d441783f1191e 0x10404580010ffe))) (q (q (w 0xbcc00f87b88083 0x1a60a38001113e 0x1a4436801f0f5d 0x73200fc04105e6) (w 0x7e00f80418a26 0xd8c01080d905f5 0xcdc2ff82c1175a 0x24c05f84dd1066)) (q (w 0x109a034c001003e 0x7e00f80690706 0x7a034c4dd11bd 0x21e4f2801f8a2a) (w 0xfa045c51510c1 0x22dc00f403f9106 0x73200fc0870e02 0x6443d8741146a)))))) (q (q (q (q (q (w 0x21e4f28001003e 0xaec601889d17c5 0x1b4c47485470c8e 0x306416088c9005e) (w 0x220c1b283370d6e 0x400c88871102 0x2a6043801f10de 0x2a406682670399)) (q (w 0x221c441886f1192 0x400f8019010e 0x401685090003 0x7e28680a08033) (w 0x13aa016c5ff11b1 0x133c2a3838501b6 0xcbc02d846700de 0x176c08086871526))) (q (q (w 0x11c2c1857b0c4e 0x1a44474895305f6 0x187427888c906ee 0x401786b70582) (w 0xb400084f1001a 0x7c00084f1001a 0x600084f10032 0x360008a9b1071)) (q (w 0x2428788b70099 0x1bc44740198a12 0x1a4445f80910b06 0x31dc475837702aa) (w 0x23244488871111a 0x143400080850582 0x6600485090032 0x400c80291065)))) (q (q (q (w 0x11740c9803a8053 0x7d40fb84f90fc2 0x269c14c80c900ee 0x1cd43a7856b1536) (w 0x66401280e30356 0x2f9400d836106b6 0x232441083370cbe 0x416080f3010a)) (q (w 0x20dc09e85c0804b 0x21e408480050d02 0x341f58c7509ee 0xc0c2b78b9f06e6) (w 0x20fc460810b0272 0x40b78029004a 0x102002c8b709ba 0x109a002c0050032))) (q (q (w 0x5fa006c019116e 0xe0c0064025816a 0x13ec0588584801b 0x1c143cf82f70886) (w 0x9463a873102be 0x3094644856d012a 0x164404288c918ee 0x9600082c101e6)) (q (w 0xa84482817517a1 0x19f40af87bd142e 0x110c27b8c75178a 0xc0c2b78373134e) (w 0x21446488c10216 0xa600683830002 0x21a455e80671135 0x18a44508a910a2a))))) (q (q (q (q (w 0x3401280290c4e 0x10426e80010032 0x14a002c019000a 0x360018019116e) (w 0x9600c8005039a 0x943a080af0199 0x216400c80050006 0x1400180250e82)) (q (w 0xfc0e640058032 0x182c00c808a804b 0x269a014c001000a 0x75419b801b00f2) (w 0x2acc0338a8111be 0x232428a89f3116e 0x182c01484dd0032 0xa2016c001000a))) (q (q (w 0x1bdc46e402f93ca 0x237c27d835903aa 0x42c460856f19c2 0x193c01484dd10a2) (w 0x266c305802f1566 0xb040008005005a 0x2dc4f28ab2805b 0x14305851513e6)) (q (w 0xb40e680290002 0x144442040298032 0x73400080050052 0x34002c019005a) (w 0x21ac4f280cc801b 0x6400681cd0e82 0x600280030002 0x400e4005819e)))) (q (q (q (w 0x4c3628356801b 0x1c0200cc001044e 0x764f288b70a12 0x20ba014c0010065) (w 0xb2c00c402d8fe6 0x9dc3e186ab05ce 0x401980f50336 0xbe46480228033)) (q (w 0x2fc01980990146 0x28201dc0010a2a 0xb201dc03b0a26 0x6401d85150066) (w 0xea01fc001003a 0x15bc0df40418fe6 0x23c2e38088808f 0x18d436886cf064e))) (q (q (w 0x1e4c35a80650ce6 0x124c246840f040a 0x294357864f07d6 0x183c36d88791a2a) (w 0x20fc0238839092e 0x145401980f50082 0xfc000803b09e2 0xec05e801d0032)) (q (w 0x2f0a00cc019003a 0x1adc4228ac3018e 0xfe02f895c8077 0x1412020c00104ed) (w 0xbb401c86a11346 0x8fc03687870596 0x1c408881df006e 0x11c404688130a4a))))))) (q (q (q (q (q (q (w 0x4c28782270336 0x3c201bc0010032 0x1efa01cc00b00f6 0xe2023c87b0372) (w 0x143c238808d006e 0x66c00c852500ea 0x340208001044e 0xf402a8bc8806f)) (q (w 0xf6000801913e6 0xec18e85950af9 0x2f0c5068a690c8a 0x175400c86b706ca) (w 0x2284011404d8002 0x232401e804d017e 0xf626480448047 0xc01b850f0045))) (q (q (w 0x39c44340238032 0x6401188830006 0xfc67740239192 0x164400c883100b2) (w 0x1e4201bc0010d6e 0xe407d807101be 0x4c03a882f0f56 0x11c404685250066)) (q (w 0x400c82270336 0xfe28780011202 0x11600080330131 0xf201fc03f0019) (w 0xf242528b3b0282 0x159c02e81c904ba 0x5ec5a9895d0136 0x20bc41d80590c16)))) (q (q (q (w 0x1adc2c885af1062 0x401980010032 0x2324022803f0a1e 0x40198832807b) (w 0x8e011803d007f 0x4c4098bcf008d 0x64001819b044e 0x66201ec0010046)) (q (w 0x30c445c809d18c6 0x5141f088cb0672 0x18d401386cf0dae 0xf1c44f8a4105ea) (w 0x6c271860b0c02 0x228429e84c5014e 0x149401e8bcf10f6 0x8c00c80031192))) (q (q (w 0x66c01b40278002 0x20fc27880170bee 0x400c80330006 0x20e41e38762806f) (w 0xdc30084e312ba 0xc41f80170a4a 0x16444188057098a 0x400c84f10066)) (q (w 0x21ba00bc0270046 0x4c30085370a1a 0x640198831018a 0xd9451740238002) (w 0x21c406280230f62 0x640198831002e 0x7cc3cb40238002 0x1ec42bb838d02f2))))) (q (q (q (q (w 0x20c40cd82770026 0x9e00080190066 0x5440eb80351281 0xcac19c804f07fa) (w 0x11941788487064e 0x235420a860b11d2 0xd9443b88c90a4a 0x16b40198831018a)) (q (w 0x21c40c288750c1e 0x40768019002e 0x2e240558a40806b 0x155428b895d0c6a) (w 0x21c429280350a5e 0x6443a80c5002e 0x15dc23240358002 0x21d43078027006a))) (q (q (w 0x20c4062802306ca 0x232400c88770066 0x417440238002 0xce00082ee804f) (w 0xb3201ac00105cd 0x426b40378002 0x1160008524807b 0x168a023c0010595)) (q (w 0x4296404d8002 0x14e0008062809f 0x3a202ac0010f85 0x43f440578002) (w 0x16e00088b080b3 0x3d202ec0011215 0x418e405f8002 0x196000849680c7)))) (q (q (q (w 0x66a033c00101d9 0x4025406f8002 0x1de00083a68097 0x6f203cc0010385) (w 0x403a407b8002 0x4e000801280eb 0x52042c00101a9 0x403940158002)) (q (w 0x1bc0e887b48003 0x1434008800c80e7 0x11c013832700e6 0xe403881df00da) (w 0x114020801300ea 0x89c03785d5002e 0x25c01581668027 0x1ccc56083930e36))) (q (q (w 0xcac3ec8173072e 0x9e29a85470672 0x258a009c0130045 0x2b1c49b892b1582) (w 0x15ec0b0810114d2 0x19243238021181e 0x117c35b836505e2 0x180c44681dd0142)) (q (w 0x32c41a850f10c6 0x8c00b88c9039a 0x13a2010c0290026 0x119c38283850f3e) (w 0xb1c0248ac10e62 0xbfc53483510d0a 0x192432385d9126e 0x1adc1b2845f1902)))))) (q (q (q (q (q (w 0x18046338741026a 0xa4015c1dd0006 0x8428680191192 0x139a009c0230026) (w 0xe4c495870b0f3e 0x1a141648b3b0af6 0xbc417c80b107ea 0x180435b81dd04aa)) (q (w 0x1413480608043 0x18f4317800f07fa 0x191424380630c6a 0x1adc4748bc314d2) (w 0x1acc41a80a106ca 0x16b4032802909ea 0x11444581cd0196 0x1600980170032))) (q (q (w 0x23a419583390185 0x7ba007c46505e2 0x17b4646800f04d2 0x232447486450c4e) (w 0xe62868004802f 0xc9c10181a50065 0x3c232829103ae 0x145c002400f86ca)) (q (w 0x2344033800e8067 0x182c00b84650d32 0x183c1b2803310c2 0x1d0409a88830b5a) (w 0x4401c800d1102 0x232400c80450006 0xa40118013000a 0x5945348848800b)))) (q (q (q (w 0x182006c6b706ca 0xc443400f808e 0xc00888908027 0x5e06580a08023) (w 0x20ca00cc0e710e1 0x8e464850900fe 0x8e011850910f9 0x8c43b80191061)) (q (w 0x9c02140199192 0x1adc48b838d158e 0x144163800c8047 0x164011815917c2) (w 0x1a44655823d0faa 0x361b286b71472 0x2224020850f10c6 0x142011c005111a))) (q (q (w 0x84013c03b02b2 0xd9435b8691047a 0x2324011850f10c6 0xc4002888d1112) (w 0x47c41a40218032 0x6601080191192 0x6600c80251065 0x17c00580790069)) (q (w 0xa400c402180ba 0x21400780528033 0x62007c2390172 0x94c112401993ca) (w 0x6a4557809a8047 0x9630387310eae 0x21fc018c50d0031 0x27140004033800a))))) (q (q (q (q (w 0x2182019c033000a 0xcc00c8517001a 0xc443788830082 0x2f0a006c01d1192) (w 0x232400c802b004e 0x3435b823d0706 0x74018886f0066 0x34018803e801b)) (q (w 0x66014883a801b 0x2222006c9e50019 0x226400187f30a26 0x7600680050176) (w 0x232428a83d10189 0x3400e85f90146 0xe1c53881d2804f 0x2f240bb8137128a))) (q (q (w 0x9c05f8b3d06c6 0x17e405185a91192 0x4a013c00d003a 0x284289802b8a1a) (w 0x5a013c00d004e 0x29c06285130fe6 0x34013801d0bf2 0x2bcc0408cae803b)) (q (w 0x2fc02d801e804f 0x226428480c50a1e 0x140068041110e 0x1c49e8054803f) (w 0x1e0068041018a 0x2b5c27183d50095 0x44302853d0036 0x228426e84c5014e)))) (q (q (q (w 0x1c002800d1132 0x3232003c8c9003e 0x8e4327802100ee 0x1abc020875b064e) (w 0x144c00b800300be 0x1c001801d0126 0x5a008c7f3001a 0x1c00180110a26)) (q (w 0x79c0114007801a 0x1ec03c80610016 0x20fa008c047006e 0x34003801b8052) (w 0x3140038068803b 0x2de200fc029001a 0x1c007807d0ade 0x2cf40408ca2801f))) (q (q (w 0x109c00788390b52 0x1c67688370012 0x104002800d082a 0x9a007c01d1192) (w 0x16a40358b3d0942 0x158c5b84021801a 0xc6c379899700ae 0x54005804d064e)) (q (w 0x1840f580790022 0x193c042822503be 0x20e405c82390d5e 0x17c03e804f0042) (w 0x20dc0048427007a 0x1eac2a2841519da 0x140038791047e 0x1eac07d8041001a)))))))) (q (q (q (q (w 0x1c00e88c9001e 0x34062801f0052 0x1c28988348017 0x3400580c50052) (w 0x1c26e8002800f 0x145443d4007803a 0x312005c00d10da 0x24045400f801a)) (q (w 0x4428a802c8023 0x3400b800b001e 0x2b92005c8d70052 0x6c00688910a12) (w 0x220c0174011801a 0x5c3f980070012 0x56008800b001a 0x1a040128cad0e09))) (q (q (w 0x31d41b683ed0cfa 0x110c38684fb09ee 0x44c085856f03ae 0x5c213800709a6) (w 0x400c88c90012 0x440058005001a 0x600680c5002a 0x60008513001d)) (q (w 0x37404f400989ba 0x2a8431c86850992 0x20c457896f01a6 0x400386070a7a) (w 0x28b4436885b1142 0x3444c883f0a1e 0x4c05080050002 0x444c8607014e)))) (q (q (w 0x14003800d0012 0x181c053802a8017 0x14003800d1132 0xc00580090002) (w 0x290012 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h64 h76 h91 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1010 u28 28) u148 148),Z1797,(R u60 Z2656 60)⟩,⟨⟨Z186,Z4126,Z186,Z186⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u108 Z2203 108),Z3318⟩,⟨(R u76 Z814 76),(R (R Z1605 u79 79) u91 91),(R u15 Z2401 15),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z1831,(R Z2697 u124 124)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4160,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1206 u56 56),Z2016,(R u121 Z2942 121)⟩,⟨(R u108 (R u76 Z609 76) 108),(R u85 Z1488 85),(R Z2299 u173 173),Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4080,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨(R u1 Z417 1),(R u57 (R u27 Z1239 27) 57),Z2059,(R u121 Z3143 121)⟩,⟨Z684,(R u62 Z1519 62),(R u62 Z2343 62),Z3613⟩,⟨Z922,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3981⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2858⟩,⟨(R u76 Z486 76),Z1319,Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z742 15),(R u27 Z1558 27),(R Z2381 u126 126),Z3694⟩,⟨(R u27 Z954 27),Z1756,(R (R Z2615 u59 59) u179 179),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u148 148),Z1810,Z2663⟩,⟨⟨Z287,Z4133,Z287,Z287⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u121 Z2930 121)⟩,⟨(R u15 Z530 15),(R u76 Z1437 76),(R u108 (R u76 Z2253 76) 108),Z3325⟩,⟨Z818,Z1620,Z2416,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R (R Z1842 u44 44) u164 164),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z371,Z1216,Z2029,(R u121 Z2980 121)⟩,⟨Z618,Z1501,(R u101 Z2317 101),Z3501⟩,⟨Z896,Z1653,(R u57 Z2490 57),Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),Z2824⟩,⟨(R u65 Z449 65),(R u57 (R u27 Z1251 27) 57),(R u57 Z2074 57),(R u62 Z3166 62)⟩,⟨Z718,Z1529,Z2347,Z3641⟩,⟨Z926,Z1723,Z2588,Z3987⟩⟩,⟨⟨⟨Z160,Z4108,Z160,Z160⟩,Z1129,(R u101 Z1932 101),(R u120 Z2899 120)⟩,⟨Z495,Z1336,(R (R Z2142 u58 58) u170 170),Z3258⟩,⟨(R (R u15 Z749 15) u143 143),Z1562,(R u15 Z2386 15),Z3765⟩,⟨Z969,Z1762,Z2626,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,Z1814,Z2676⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨(R u76 Z547 76),(R u21 Z1456 21),(R u108 Z2260 108),Z3352⟩,⟨(R u76 Z822 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),(R u108 Z1849 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z400,Z1222,(R u120 Z2045 120),(R u121 Z3037 121)⟩,⟨Z651,(R u62 Z1510 62),Z2330,Z3521⟩,⟨Z900,Z1657,Z2547,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨Z466,Z1288,(R u121 Z2093 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z723,Z1540,Z2362,Z3651⟩,⟨Z932,Z1728,Z2592,Z3991⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4115,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u120 Z2907 120)⟩,⟨(R u76 Z499 76),Z1340,Z2170,Z3262⟩,⟨(R u15 Z781 15),(R u15 Z1569 15),Z2390,Z3800⟩,⟨(R Z988 u91 91),Z1773,Z2644,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z1821,(R u120 Z2685 120)⟩,⟨⟨(R u15 Z320 15),Z4147,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1194,(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨(R u108 (R u76 Z601 76) 108),(R u85 Z1475 85),(R (R u108 Z2270 108) u124 124),Z3420⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,Z2450,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z1867,(R u62 Z2771 62)⟩,⟨Z406,(R u120 Z1227 120),(R u120 Z2053 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1515 62),(R u62 Z2339 62),Z3547⟩,⟨Z906,(R u37 (R u1 Z1672 1) 37),Z2554,Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1906 37),(R u120 Z2842 120)⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3211⟩,⟨(R u15 Z731 15),Z1553,(R Z2376 u126 126),Z3668⟩,⟨Z943,Z1750,Z2606,Z3995⟩⟩,⟨⟨⟨Z180,Z4119,Z180,Z180⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R u120 Z2911 120)⟩,⟨Z504,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z791,(R u15 Z1573 15),(R u15 Z2395 15),Z3820⟩,⟨Z993,Z1785,(R u60 Z2649 60),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4023,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1011 u28 28) u148 148),Z1799,Z2657⟩,⟨⟨(R u76 Z187 76),Z4127,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R u15 Z525 15),Z1431,(R u108 Z2205 108),Z3319⟩,⟨(R u76 Z815 76),Z1606,(R u15 Z2402 15),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,(R (R Z1839 u44 44) u164 164),Z2700⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4161,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,Z2020,(R u121 Z2943 121)⟩,⟨(R u108 (R u76 Z610 76) 108),(R u85 Z1490 85),(R u101 Z2304 101),Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),Z1646,(R u108 Z2472 108),Z3941⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R Z2804 u126 126)⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),Z2064,(R u121 Z3144 121)⟩,⟨Z688,(R u62 Z1520 62),Z2344,Z3632⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3982⟩⟩,⟨⟨⟨Z151,Z4105,Z151,Z151⟩,(R u85 Z1111 85),(R u37 Z1912 37),(R u120 Z2888 120)⟩,⟨(R u76 Z488 76),Z1322,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z743 15),(R u27 (R u15 Z1559 15) 27),Z2382,Z3701⟩,⟨(R u27 Z956 27),Z1758,(R (R Z2616 u59 59) u179 179),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,Z1811,(R u60 Z2667 60)⟩,⟨⟨Z288,Z4134,Z288,Z288⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u121 Z2931 121)⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R Z1442 u91 91) u124 124),(R u108 Z2254 108),Z3327⟩,⟨Z819,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2420,Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1048 21),(R (R Z1843 u44 44) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z372,(R u120 Z1217 120),(R Z2034 u56 56),(R u121 Z2981 121)⟩,⟨(R u15 Z621 15),(R u62 Z1504 62),(R u101 Z2322 101),Z3505⟩,⟨Z897,Z1654,Z2511,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4085,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨Z455,(R u121 Z1268 121),(R u57 Z2076 57),(R u62 Z3168 62)⟩,⟨Z720,Z1532,(R u62 Z2348 62),Z3644⟩,⟨Z927,Z1724,Z2589,Z3988⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4109,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R u120 Z2903 120)⟩,⟨(R u76 Z496 76),Z1337,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3259⟩,⟨Z777,(R u15 Z1563 15),Z2387,Z3769⟩,⟨Z972,Z1765,Z2641,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1815,Z2677⟩,⟨⟨(R Z297 u69 69),Z4141,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1188,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨(R (R Z564 u79 79) u91 91),(R u21 Z1461 21),(R u108 (R u76 Z2262 76) 108),Z3359⟩,⟨Z830,Z1634,Z2437,Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1852 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z403,(R u120 Z1223 120),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨Z654,Z1511,(R u62 Z2332 62),Z3524⟩,⟨Z901,Z1658,Z2548,Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨Z469,Z1294,(R u121 Z2096 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z725 15),Z1543,Z2368,Z3661⟩,⟨Z934,Z1729,Z2593,Z3992⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4116,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1141 21),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨(R u76 Z500 76),(R u27 Z1353 27),Z2188,Z3263⟩,⟨(R u15 Z785 15),(R u27 (R u15 Z1570 15) 27),(R u15 Z2391 15),Z3810⟩,⟨Z989,Z1774,Z2645,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1033,Z1822,(R u120 Z2686 120)⟩,⟨⟨Z333,Z4148,Z333,Z333⟩,Z1196,(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R u85 Z1481 85),Z2276,Z3447⟩,⟨(R u21 (R u1 Z849 1) 21),Z1639,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R Z2776 u56 56)⟩,⟨(R u1 Z408 1),(R u120 Z1228 120),(R u120 Z2054 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z671,(R u62 Z1516 62),Z2340,Z3551⟩,⟨Z908,(R u37 (R u1 Z1677 1) 37),Z2560,Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2849⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3227⟩,⟨(R u15 Z734 15),(R u27 Z1554 27),(R Z2378 u126 126),Z3670⟩,⟨(R u27 Z944 27),Z1752,Z2607,Z3996⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4123,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1154 u151 151),Z1958,(R u57 Z2923 57)⟩,⟨Z505,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3310 120)⟩,⟨Z792,Z1583,(R u15 Z2398 15),Z3821⟩,⟨Z995,Z1787,Z2650,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4024,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1013 u28 28) u148 148),Z1801,(R u60 Z2661 60)⟩,⟨⟨Z190,Z4128,Z190,Z190⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R u27 Z528 27),(R u76 Z1432 76),Z2222,Z3321⟩,⟨(R u76 Z816 76),Z1609,Z2411,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R (R Z1840 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z353,Z1214,Z2022,(R u121 Z2944 121)⟩,⟨(R u108 (R u76 Z611 76) 108),(R u85 Z1493 85),(R u101 Z2310 101),Z3496⟩,⟨Z883,Z1647,Z2485,Z3942⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1890 101),Z2806⟩,⟨(R Z429 u137 137),(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨(R Z695 u142 142),Z1521,(R u62 Z2345 62),Z3635⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),Z2580,Z3983⟩⟩,⟨⟨⟨Z153,Z4106,Z153,Z153⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u120 Z2889 120)⟩,⟨(R u76 Z489 76),Z1334,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u15 Z744 15),(R u27 Z1560 27),Z2383,Z3742⟩,⟨Z959,Z1760,(R (R Z2618 u59 59) u179 179),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1017,Z1812,(R Z2670 u56 56)⟩,⟨⟨Z289,Z4135,Z289,Z289⟩,Z1180,(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨(R u27 Z532 27),(R u21 Z1449 21),(R u108 (R u76 Z2256 76) 108),Z3328⟩,⟨(R u76 Z820 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2425,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1049 21),(R (R Z1844 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨(R Z375 u136 136),Z1219,(R Z2035 u56 56),(R u121 Z2982 121)⟩,⟨(R Z643 u5 5),Z1506,Z2325,Z3517⟩,⟨Z898,Z1655,(R u121 Z2516 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4086,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨Z459,(R u121 Z1271 121),(R u57 Z2080 57),(R u62 Z3178 62)⟩,⟨Z721,Z1537,Z2351,Z3645⟩,⟨Z929,Z1726,Z2590,Z3989⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4113,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨(R u76 Z497 76),Z1338,(R u108 Z2154 108),Z3260⟩,⟨(R u15 Z779 15),(R u27 (R u15 Z1565 15) 27),Z2388,Z3773⟩,⟨Z981,Z1770,Z2642,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z1818,(R u120 Z2679 120)⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨(R u108 (R u76 Z598 76) 108),(R u21 Z1462 21),(R u108 (R u76 Z2264 76) 108),Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),Z1635,Z2439,Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u108 Z1855 108),Z2753⟩,⟨Z404,Z1225,(R u120 Z2049 120),Z3105⟩,⟨(R (R Z665 u69 69) u79 79),Z1512,(R u62 Z2335 62),Z3525⟩,⟨Z903,Z1659,Z2551,Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨Z476,Z1296,(R u121 Z2100 121),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u15 Z727 15),(R Z1548 u126 126),Z2370,Z3663⟩,⟨Z936,Z1732,Z2594,Z3993⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4117,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1142 21),(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨(R u76 Z501 76),(R u27 Z1355 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨(R u15 Z786 15),(R u27 Z1571 27),(R u15 Z2392 15),Z3816⟩,⟨Z990,Z1775,Z2646,Z4015⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z1036,Z1825,Z2689⟩,⟨⟨Z345,Z4149,Z345,Z345⟩,Z1199,Z2009,(R u121 Z2940 121)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u85 Z1484 85),(R u37 Z2278 37),Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R u120 Z2791 120)⟩,⟨(R u1 Z414 1),Z1229,(R u120 Z2056 120),(R u57 Z3117 57)⟩,⟨Z675,Z1517,(R u62 Z2341 62),Z3598⟩,⟨Z920,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2850⟩,⟨(R Z480 u12 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z736 15),(R u15 Z1556 15),(R Z2379 u126 126),Z3689⟩,⟨(R u27 Z945 27),Z1754,Z2610,Z3997⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4124,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z510,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u108 Z2198 108),(R (R Z3313 u124 124) u126 126)⟩,⟨Z793,Z1588,Z2399,Z3824⟩,⟨Z996,Z1788,Z2651,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u148 148),Z1808,(R u60 Z2662 60)⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u76 Z1434 76),(R u108 Z2251 108),Z3322⟩,⟨Z817,Z1614,Z2414,Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R Z1841 u164 164),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z370,(R u120 Z1215 120),Z2026,(R u121 Z2945 121)⟩,⟨(R u76 Z612 76),Z1500,(R u101 Z2311 101),Z3500⟩,⟨Z894,Z1648,Z2488,Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),Z2823⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1248 27) 57),(R u57 Z2070 57),(R Z3155 u126 126)⟩,⟨Z707,Z1527,(R u62 Z2346 62),Z3639⟩,⟨Z925,Z1712,Z2586,Z3984⟩⟩,⟨⟨⟨Z157,Z4107,Z157,Z157⟩,Z1128,(R u37 Z1915 37),(R u120 Z2890 120)⟩,⟨Z491,Z1335,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1561 15),Z2385,Z3756⟩,⟨Z968,Z1761,(R (R Z2619 u59 59) u179 179),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,Z1813,(R u120 Z2674 120)⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,Z1182,(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨(R u76 Z542 76),(R u21 Z1452 21),(R u108 (R u76 Z2258 76) 108),Z3351⟩,⟨(R u76 Z821 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨(R Z377 u136 136),(R u120 Z1221 120),(R u120 Z2043 120),(R u121 Z3036 121)⟩,⟨Z650,(R u62 Z1507 62),Z2329,Z3519⟩,⟨Z899,Z1656,Z2541,Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨Z465,(R u121 Z1280 121),Z2086,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z722,Z1538,Z2359,Z3649⟩,⟨Z930,Z1727,Z2591,Z3990⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4114,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R u120 Z2906 120)⟩,⟨(R u76 Z498 76),Z1339,Z2168,Z3261⟩,⟨(R u15 Z780 15),(R u27 Z1566 27),(R u15 Z2389 15),Z3774⟩,⟨(R Z983 u91 91),Z1771,Z2643,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z1819,(R u120 Z2680 120)⟩,⟨⟨(R u15 Z309 15),Z4143,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1193,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨(R u108 (R u76 Z600 76) 108),(R Z1470 u157 157),(R u108 (R u76 Z2267 76) 108),Z3415⟩,⟨(R u21 (R u1 Z842 1) 21),Z1636,Z2444,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u108 Z1861 108),(R u62 Z2770 62)⟩,⟨Z405,(R u120 Z1226 120),(R u120 Z2051 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1513 62),Z2336,Z3545⟩,⟨Z904,(R u37 (R u1 Z1666 1) 37),Z2553,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),Z1905,(R u120 Z2841 120)⟩,⟨Z477,Z1305,(R u121 Z2102 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z730 15),(R Z1550 u126 126),Z2373,Z3665⟩,⟨(R u27 Z941 27),Z1735,Z2604,Z3994⟩⟩,⟨⟨⟨Z179,Z4118,Z179,Z179⟩,(R u21 Z1143 21),(R u101 Z1940 101),(R u120 Z2910 120)⟩,⟨Z502,(R u27 Z1358 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨(R u15 Z787 15),(R u27 (R u15 Z1572 15) 27),Z2394,Z3817⟩,⟨Z992,Z1782,Z2647,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,Z1830,(R u120 Z2692 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4153,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R Z1205 u56 56),Z2011,(R u121 Z2941 121)⟩,⟨(R u108 (R u76 Z607 76) 108),(R u85 Z1487 85),(R u37 Z2287 37),Z3489⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u120 Z2792 120)⟩,⟨(R u1 Z415 1),Z1235,(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨Z683,(R u62 Z1518 62),Z2342,Z3601⟩,⟨Z921,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2852⟩,⟨(R Z481 u12 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z740 15),Z1557,(R Z2380 u126 126),Z3690⟩,⟨Z946,Z1755,Z2613,Z3998⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4125,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z512,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u108 Z2201 108),Z3317⟩,⟨Z797,(R (R Z1600 u79 79) u91 91),(R u15 Z2400 15),Z3825⟩,⟨Z1001,Z1791,(R u60 Z2655 60),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
