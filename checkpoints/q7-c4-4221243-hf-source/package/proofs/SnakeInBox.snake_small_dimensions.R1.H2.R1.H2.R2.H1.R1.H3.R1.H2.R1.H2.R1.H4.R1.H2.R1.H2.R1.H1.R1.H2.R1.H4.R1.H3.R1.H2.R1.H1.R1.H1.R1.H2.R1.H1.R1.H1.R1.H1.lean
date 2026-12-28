import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1463903 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107765832) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 57729259987013) (lf 140204578824383)) (node (lf 92918464454789) (lf 16040452263) (lf 1531287651155116100) (lf 3326251)) (node (lf 47832447000599) (lf 7010591510958326464662) (lf 13208364209916567371846) (lf 3457383)) (node (lf 35736342749213) (lf 69823350956091) (lf 9372026984762365821102) (lf 13087522846))) (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 3252619)) (node (lf 44531361898505) (lf 132503030833321) (lf 15101272265) (lf 3408193)) (node (lf 1253401) (lf 35737953443865) (lf 1621353596925313064) (lf 3252619)) (node (lf 88521357631633) (lf 140200551833759) (lf 2056439) (lf 98967321215016))) (node (node (lf 1543626759) (lf 1433763) (lf 6241755205) (lf 3326223)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 139103053766813) (lf 3244363)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 16175145129) (lf 16107307024)) (node (lf 1351717) (lf 1614019) (lf 2023607) (lf 109963377180726))) (node (node (lf 40134925950983) (lf 12684992653) (lf 16040714439) (lf 3178789)) (node (lf 3556941829) (lf 828761849185206420) (lf 1876069) (lf 3539287)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 139104127590605) (lf 139648178307096)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 9372081034554964132026) (lf 16913006656)))) (node (node (node (node (lf 1335429) (lf 2064470) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 57729796874309) (lf 2089153)) (node (lf 92919001391241) (lf 1450033) (lf 1540279456911376406) (lf 3473717)) (node (lf 47832447049751) (lf 9076653869361651826838) (lf 127008828350631) (lf 3342697)) (node (lf 53328528793617) (lf 69823350956079) (lf 16175194289) (lf 12080930868))) (node (node (node (lf 10000343173) (lf 1966187) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 647245) (lf 3350935)) (node (lf 7674566190327676371080) (lf 8855301943827497320592) (lf 123159866572952) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 12416639157) (lf 16175145191) (lf 3416479)) (node (lf 88521223381137) (lf 35738356260897) (lf 2056419) (lf 15771959336))) (node (node (lf 4764917767) (lf 1417261) (lf 14832738501) (lf 3211543)) (node (lf 1220629) (lf 33538661720085) (lf 1843297) (lf 3178833)) (node (lf 7969822190145161560200) (lf 12819341499) (lf 893035) (lf 10939990040)) (node (lf 55528894308389) (lf 1613893) (lf 1908953) (lf 15772074038))) (node (node (lf 40134925950981) (lf 3288719399) (lf 1712209) (lf 3326247)) (node (lf 99516339626131) (lf 34638441930775) (lf 107598678058756990325784612) (lf 3408225)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 9298240007368015970476) (lf 100066027552796)) (node (lf 30239724216359) (lf 47833655336967) (lf 16980484285) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 16107962464) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 99135754527523827993837576) (lf 1974497)) (node (lf 9887797121271134814221) (lf 35737416605737) (lf 6510288983) (lf 3408183)) (node (lf 87421443301523) (lf 31339772813353) (lf 9076843046387410583718) (lf 3244399)) (node (lf 35736342732817) (lf 69823216672815) (lf 8892402629997261095088) (lf 15033720928))) (node (node (node (lf 13221601413) (lf 2064624) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 1679555) (lf 3482023)) (node (lf 1543675923) (lf 3557187603) (lf 14698569883) (lf 3342663)) (node (lf 84122774184073) (lf 12416639129) (lf 15638257833) (lf 3441023)) (node (lf 303139) (lf 11806208975238511067168) (lf 1859763) (lf 105565196386356))) (node (node (lf 11208351879) (lf 7315234853) (lf 5436465223) (lf 3522841)) (node (lf 3556941843) (lf 93091568007182266614972436) (lf 1585320401054597152) (lf 3473749)) (node (lf 10404369013426366930962) (lf 16845889723) (lf 1941739) (lf 13087473688)) (node (lf 55528894275589) (lf 6778626117) (lf 8523833435) (lf 13087801408))) (node (node (lf 79791760533807327459983364) (lf 7449468967) (lf 53331750363153) (lf 3457321)) (node (lf 99516339626117) (lf 11437233557518980268054) (lf 1062977070778040484) (lf 3539297)) (node (lf 10551816850933027127318) (lf 103915996946589) (lf 13503516619794991923246) (lf 123155772080156)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 1720444884832075838) (lf 2064451)))) (node (node (node (node (lf 1089541) (lf 15301697636) (lf 1089541) (lf 1089541)) (lf 89462576903014139050622984) (lf 119310502125705) (lf 3162371)) (node (lf 918828891648401540) (lf 11215841098488869093392) (lf 53332287348761) (lf 3522871)) (node (lf 100615582834823) (lf 31339772715033) (lf 57731273498665) (lf 3482023)) (node (lf 53328528744465) (lf 105015911309471) (lf 1007715) (lf 1966243))) (node (node (lf 7231862348606289805445) (lf 10994736881380318609442) (lf 1925327) (lf 3178761)) (node (lf 10109040946669330530323) (lf 12550840499) (lf 6510321741) (lf 3457353)) (node (lf 119307817394325) (lf 12416622761) (lf 15638241481) (lf 83572547584016)) (node (lf 1351843) (lf 7121298999747529801888) (lf 7852564533) (lf 16107601972))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 7449731087) (lf 3326235)) (node (lf 3556974613) (lf 101716973625493) (lf 6913040483) (lf 3408215)) (node (lf 102814874558611) (lf 1548349) (lf 1639370194860736556) (lf 126454038577176)) (node (lf 99517145063557) (lf 125907571875973) (lf 16980599003) (lf 125357211287616))) (node (node (lf 92919001325703) (lf 12819243183) (lf 132505178546321) (lf 3195179)) (node (lf 1237015) (lf 101717107859607) (lf 61029942616135) (lf 3457381)) (node (lf 8191075032088930599054) (lf 9298023808194401697964) (lf 132507192058031) (lf 16912711708)) (node (lf 88859811084653856798556166) (lf 927851487757353094) (lf 17114816751) (lf 123158724870216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913072200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 40136939708425) (lf 2089213)) (node (lf 92919001325701) (lf 12819226767) (lf 1531287651155116052) (lf 3211569)) (node (lf 47830836371475) (lf 9076653869361651925158) (lf 13208364209916567371814) (lf 3506535)) (node (lf 53328528793629) (lf 35738356211759) (lf 9372022478413690945710) (lf 123155906297886))) (node (node (node (lf 4630814725) (lf 16108011622) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 8560262138234951729288) (lf 3260675)) (node (lf 114910844559501) (lf 132503030833297) (lf 123709622395033) (lf 3440961)) (node (lf 18143619768341) (lf 106115288719541) (lf 132506789404901) (lf 3449251)) (node (lf 88521357598865) (lf 9371810785588751548590) (lf 2023651) (lf 100066832859176))) (node (node (lf 2617368583) (lf 1532079) (lf 7315497029) (lf 3391763)) (node (lf 12013756563) (lf 1482805) (lf 139103053652125) (lf 3260747)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 132506789159081) (lf 16912613392)) (node (lf 29140078370853) (lf 1630403) (lf 17114783975) (lf 12214517814))) (node (node (lf 13745036271621) (lf 15906349229) (lf 13893165199) (lf 3309861)) (node (lf 83417800140907063963435012) (lf 846776247694688404) (lf 57731139018789) (lf 3277149)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 139104127590573) (lf 86871887822876)) (node (lf 6641602578041397330052) (lf 1630279) (lf 16980599021) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 44535120437257) (lf 2072817)) (node (lf 110511187435657) (lf 35737416622121) (lf 188022394642454) (lf 3506485)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 9076870068535266394310) (lf 3178861)) (node (lf 53330676293663) (lf 69823350956063) (lf 16175177937) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 1966315) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 745551) (lf 3375365)) (node (lf 7674638247921714299016) (lf 1466419) (lf 6241869851) (lf 3178821)) (node (lf 84628054252196339615170568) (lf 12953526455) (lf 132506789404873) (lf 3359103)) (node (lf 106113677893785) (lf 11806208975238779568176) (lf 2056403) (lf 16107503656))) (node (node (lf 10134560903) (lf 3288703013) (lf 15906480325) (lf 3375385)) (node (lf 1677893651) (lf 93089501971846011145191444) (lf 1585320401323098192) (lf 3211601)) (node (lf 1269787) (lf 12685107355) (lf 909419) (lf 98966247473176)) (node (lf 55528088969221) (lf 5167980613) (lf 1777849) (lf 16107618358))) (node (node (lf 22541666230281) (lf 4228259887) (lf 53331750412361) (lf 3375401)) (node (lf 86321931657349) (lf 34638307581975) (lf 107598678076771388835266596) (lf 3440993)) (node (lf 8117414155484147122316) (lf 106115557138605) (lf 1957999) (lf 105563585773596)) (node (lf 56628003282983) (lf 56629748359175) (lf 1139548160517701820) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 16913268832) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 99135754527527676485877768) (lf 1974465)) (node (lf 86321394720901) (lf 26941055115281) (lf 5973401673) (lf 3424567)) (node (lf 100615582834835) (lf 31339772813337) (lf 9076870068535266164902) (lf 3260783)) (node (lf 53328528777233) (lf 69823216672799) (lf 1007733) (lf 15302156388))) (node (node (node (lf 11074183301) (lf 17047617662) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 1794253) (lf 3514795)) (node (lf 1812111379) (lf 3959873587) (lf 1810525) (lf 3375433)) (node (lf 119307280507029) (lf 106115288703129) (lf 128108608430249) (lf 3473791)) (node (lf 319523) (lf 11806208974138999439392) (lf 1728691) (lf 12080300084))) (node (node (lf 11208417415) (lf 7315365933) (lf 7449747535) (lf 3162395)) (node (lf 1946361877) (lf 93091568025196665124454420) (lf 12986944727638820388896) (lf 3490133)) (node (lf 87421711769747) (lf 12550824091) (lf 1958123) (lf 109961363914776)) (node (lf 88255274378863047984037892) (lf 6778560517) (lf 8523833403) (lf 109964048269376))) (node (node (lf 79791760605864921497911300) (lf 7449600047) (lf 12396576851988690042896) (lf 3506473)) (node (lf 702645114753925252) (lf 11437260579666835849238) (lf 1044961022799544484) (lf 3342691)) (node (lf 10551816850933027127310) (lf 139100905971885) (lf 13503584176538449985582) (lf 125354795368476)) (node (lf 56628540203047) (lf 127007486189767) (lf 210015244730430) (lf 2064579)))) (node (node (node (node (lf 1409359877) (lf 16107995236) (lf 1409359877) (lf 1409359877)) (lf 89464347826477860678582308) (lf 119310502109321) (lf 3187075)) (node (lf 9961593105863934074886) (lf 106114751783081) (lf 6510288969) (lf 3277117)) (node (lf 100615985488019) (lf 35737953542185) (lf 57731273269289) (lf 3359091)) (node (lf 53330676293657) (lf 140200551866551) (lf 1007667) (lf 2064419))) (node (node (lf 1105927) (lf 1433773) (lf 1794243) (lf 3326217)) (node (lf 10134659219) (lf 12148170899) (lf 6510321693) (lf 3490121)) (node (lf 119307280490633) (lf 12416622745) (lf 15638241449) (lf 85771570872336)) (node (lf 1368227) (lf 565315) (lf 958517) (lf 16912908340))) (node (node (lf 1122313) (lf 12684992677) (lf 14027448519) (lf 3359007)) (node (lf 29139004465157) (lf 103915996881045) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 120407060603027) (lf 35738222026805) (lf 139104396091621) (lf 10201423896)) (node (lf 125906229469349) (lf 125907840311429) (lf 16980598971) (lf 126456722931776))) (node (node (lf 110511187370119) (lf 16040468655) (lf 14698569875) (lf 3244331)) (node (lf 47830433718291) (lf 105015642841255) (lf 61029942616103) (lf 3506533)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 140203773452463) (lf 139648446742556)) (node (lf 100617059377319) (lf 1035941177349128326) (lf 17114816703) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 57729796874311) (lf 2089201)) (node (lf 110511187370117) (lf 16040583343) (lf 1531287650886516756) (lf 3375413)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 13208337187768711561254) (lf 3260777)) (node (lf 35736342749209) (lf 35738356211743) (lf 16175194349) (lf 16107421726))) (node (node (node (lf 78582687194285503361908741) (lf 16913317990) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 92919941079177) (lf 8560262142083443769480) (lf 3293443)) (node (lf 114910844690577) (lf 106114751733905) (lf 15101272217) (lf 3506497)) (node (lf 31338296188949) (lf 101717107974313) (lf 15638257893) (lf 3187075)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 2023635) (lf 105564391079976))) (node (node (lf 4764852231) (lf 1532067) (lf 7315628109) (lf 3522835)) (node (lf 14161240211) (lf 33538661834789) (lf 1135030266232520908) (lf 3293515)) (node (lf 7969822186296669536392) (lf 4094124059) (lf 15638012073) (lf 85772107743256)) (node (lf 55528357437477) (lf 1728707) (lf 17114783927) (lf 123157516910646))) (node (node (lf 22541666164741) (lf 15906218125) (lf 16040845519) (lf 3211559)) (node (lf 86321931657363) (lf 846777897163456660) (lf 107598678076773038304280644) (lf 3318163)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 139104127393965) (lf 10940022812)) (node (lf 8412490009117514285188) (lf 47834058006599) (lf 16980599005) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 99135754527527676485877828) (lf 2072801)) (node (lf 110512261177481) (lf 26941189333009) (lf 1540279456911376406) (lf 3522869)) (node (lf 84022336846697872777953286) (lf 1515577) (lf 9076870068535266394278) (lf 3244397)) (node (lf 35736342732825) (lf 69823216705591) (lf 16175177905) (lf 13423108168))) (node (node (node (lf 10000375941) (lf 2064491) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 3416479)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 16846151899) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 132506789404841) (lf 3383707)) (node (lf 123705863938201) (lf 11806208975238779568160) (lf 2056371) (lf 16912810024))) (node (node (lf 11208302727) (lf 4094042157) (lf 13758931085) (lf 3408153)) (node (lf 29139004465171) (lf 93091568025198314593337380) (lf 12986944727638820388896) (lf 3375445)) (node (lf 17044376608787) (lf 16845873339) (lf 876643) (lf 100065759117336)) (node (lf 55528894341157) (lf 6778593349) (lf 135255501242552) (lf 16912924726))) (node (node (lf 40134926016521) (lf 7449485359) (lf 53331750412305) (lf 3408169)) (node (lf 99516339658901) (lf 11437260579666835947558) (lf 128108474179749) (lf 3490145)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 69826438291535) (lf 13087506460)) (node (lf 30239321546759) (lf 56630687948871) (lf 2089087) (lf 1966147)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 99135754527527676485861384) (lf 1843393)) (node (lf 95118293082253) (lf 35737416605713) (lf 5973401625) (lf 3473719)) (node (lf 87421443301511) (lf 35737953558569) (lf 1908841) (lf 3285391)) (node (lf 53330676293661) (lf 106115691405495) (lf 958563) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 17047715966) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 1695939) (lf 3547567)) (node (lf 1812127763) (lf 3691405331) (lf 6510321755) (lf 3408201)) (node (lf 119307817394327) (lf 12953526453) (lf 16175145189) (lf 3506559)) (node (lf 417827) (lf 12953575613) (lf 1126035161941164210) (lf 123157382692916))) (node (node (lf 13355901063) (lf 11879686309) (lf 5436465167) (lf 3244315)) (node (lf 29138736029701) (lf 93091568025198314593222676) (lf 15101206689) (lf 3539285)) (node (lf 102815008792731) (lf 16845856923) (lf 1925347) (lf 123155503644696)) (node (lf 99517413531813) (lf 97926681079912863791333380) (lf 8255135803) (lf 12885606464))) (node (node (lf 84122371432583) (lf 7449468943) (lf 132505178595529) (lf 3522857)) (node (lf 810731505810817156) (lf 101717107957927) (lf 1062977070777794724) (lf 3375461)) (node (lf 10551816850933027094542) (lf 139100905971869) (lf 140203907735783) (lf 126454307012636)) (node (lf 56628540137479) (lf 127007083520135) (lf 210015244632126) (lf 17047249022)))) (node (node (node (node (lf 4630585349) (lf 16913301604) (lf 4630585349) (lf 4630585349)) (lf 89464347826474012186542088) (lf 8560262142083443769540) (lf 3195139)) (node (lf 87420906365063) (lf 132503030849705) (lf 6510288921) (lf 3350935)) (node (lf 100615985488007) (lf 35737953542169) (lf 57731139051561) (lf 3391859)) (node (lf 53330676293649) (lf 105015642808479) (lf 811059) (lf 2064547))) (node (node (lf 1543577607) (lf 1417379) (lf 1053962173398220994) (lf 3293453)) (node (lf 10403094675) (lf 12550856883) (lf 6241755165) (lf 3162443)) (node (lf 119307817394313) (lf 12953526441) (lf 128108474212521) (lf 86871082516496)) (node (lf 1466531) (lf 581699) (lf 2089207) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 11611185293) (lf 16040730831) (lf 3440927)) (node (lf 1946329093) (lf 846777897163571364) (lf 15504023779) (lf 3473751)) (node (lf 981886983952621714) (lf 35738221977645) (lf 132507057823949) (lf 16107372568)) (node (lf 125905424130181) (lf 1026932878649893058) (lf 17114816699) (lf 15772155968))) (node (node (lf 110512261111943) (lf 12819226791) (lf 119860928987282) (lf 3260715)) (node (lf 47830836387863) (lf 100617327796375) (lf 57731273252903) (lf 3539301)) (node (lf 8191210140627843072142) (lf 1564735) (lf 131407143362735) (lf 10940039198)) (node (lf 96218610196615) (lf 1646665) (lf 17114718431) (lf 126457259802696))))) (node (node (node (node (node (lf 1204357) (lf 1966166) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 57729259986953) (lf 2089185)) (node (lf 110512261111941) (lf 16040452239) (lf 188022394642502) (lf 3391797)) (node (lf 47830836371463) (lf 9076626847213796245654) (lf 128108608413863) (lf 3309929)) (node (lf 53328528793625) (lf 69823350956087) (lf 16175194321) (lf 16912728094))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 8560262142083443753096) (lf 3326211)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 14564270233) (lf 3522881)) (node (lf 84628054144109948558278664) (lf 101717107974297) (lf 128108608659625) (lf 3219847)) (node (lf 123705863954585) (lf 1581121) (lf 2023603) (lf 11274993704))) (node (node (lf 2617434119) (lf 1053944579064430754) (lf 14027432133) (lf 3178773)) (node (lf 7748434236364146507923) (lf 31339638464533) (lf 1144037465621479630) (lf 3342667)) (node (lf 7969822190145161576584) (lf 8254890043) (lf 8855486620552901755048) (lf 86871619387416)) (node (lf 29139809902597) (lf 1859779) (lf 16577781943) (lf 126456051843126))) (node (node (lf 40133852209157) (lf 1433647) (lf 16040714383) (lf 3309863)) (node (lf 99516071190675) (lf 1499191) (lf 107598678076773038304280612) (lf 3375457)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 1368103) (lf 56630687899719) (lf 16980598973) (lf 1597526)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 99135164195684672269221896) (lf 2072769)) (node (lf 110512261243017) (lf 35737416622097) (lf 1777753) (lf 3359031)) (node (lf 84023517546404981246148614) (lf 35737953558581) (lf 8781695141208057757862) (lf 3211631)) (node (lf 53328528777241) (lf 69823216705567) (lf 16174948529) (lf 1335382))) (node (node (node (lf 11074117765) (lf 2064619) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 1695949) (lf 3449251)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 14967070875) (lf 3227975)) (node (lf 84628054252200188107194376) (lf 12416639145) (lf 15638257865) (lf 3408255)) (node (lf 8265006124671624741008) (lf 11806208975238779502624) (lf 1859795) (lf 100067638165556))) (node (node (lf 13355786375) (lf 7315267629) (lf 1695823) (lf 3424537)) (node (lf 1946329107) (lf 93091568025198314593337364) (lf 1585320401323098144) (lf 3391829)) (node (lf 10404369013426501156891) (lf 12819325083) (lf 1007723) (lf 105563317338136)) (node (lf 55528357404677) (lf 4899512325) (lf 2056315) (lf 139650191573046))) (node (node (lf 40134926082057) (lf 4228243495) (lf 53331750395977) (lf 3424553)) (node (lf 99516071190661) (lf 11437260579666835947542) (lf 1062977070778040516) (lf 3514795)) (node (lf 1302559) (lf 139101174472885) (lf 69826438291503) (lf 109961632350236)) (node (lf 56628540153895) (lf 56630687883271) (lf 210015244730478) (lf 1966275)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128485) (lf 119310502125765) (lf 1144052859925168320)) (node (lf 95118293049477) (lf 35737416572945) (lf 53332287348809) (lf 3506487)) (node (lf 100615985504407) (lf 35737953558553) (lf 57731273498697) (lf 3342703)) (node (lf 35736342700049) (lf 106115691372719) (lf 958515) (lf 1966115))) (node (node (lf 13221798021) (lf 876591) (lf 1794255) (lf 3383707)) (node (lf 3422740499) (lf 12282405043) (lf 6241869853) (lf 3424585)) (node (lf 119307280507017) (lf 101716973658265) (lf 132506789388457) (lf 3539327)) (node (lf 811043) (lf 12953460897) (lf 958565) (lf 12080472116))) (node (node (lf 13356032135) (lf 12685025453) (lf 7449731143) (lf 3277083)) (node (lf 1677893637) (lf 103916265447589) (lf 1859683) (lf 3359063)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 2056427) (lf 125354526933016)) (node (lf 125905692598437) (lf 125907840344261) (lf 17114833147) (lf 123158187999296))) (node (node (lf 110510650499207) (lf 11879702695) (lf 114912858284177) (lf 3162411)) (node (lf 810733704834072708) (lf 105015777091751) (lf 1892455) (lf 3391845)) (node (lf 7010483411371519295630) (lf 139100905906333) (lf 132507192058063) (lf 16107405340)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 1720444884832075838) (lf 13422477384)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 3227907)) (node (lf 113810124955783) (lf 106114751766697) (lf 53332287234073) (lf 3375425)) (node (lf 711652314142883974) (lf 31339638497305) (lf 1621353597059760200) (lf 3539315)) (node (lf 88521357631641) (lf 140200551833775) (lf 1666398940121808946) (lf 17046986878))) (node (node (lf 4764803079) (lf 1532077) (lf 6241787981) (lf 3244303)) (node (lf 14161191059) (lf 12282388627) (lf 12839366271999406604316) (lf 3195211)) (node (lf 6789122479188201341064) (lf 12953526425) (lf 16175145161) (lf 9664552976)) (node (lf 1859747) (lf 811075) (lf 2023655) (lf 105565330604086))) (node (node (lf 40133852209159) (lf 15906218149) (lf 14966972615) (lf 3522847)) (node (lf 3557007381) (lf 846777897163571348) (lf 8634112179769926238370) (lf 3490135)) (node (lf 1286173) (lf 35738221977629) (lf 132507057823917) (lf 16912678936)) (node (lf 125906229502117) (lf 918844288368394372) (lf 16846119099) (lf 16107700288))) (node (node (lf 84122371432581) (lf 11745419407) (lf 6241689621) (lf 3309867)) (node (lf 47830433718279) (lf 105015642742935) (lf 61029808136231) (lf 3359079)) (node (lf 1318945) (lf 35738356244535) (lf 9372026984762366017710) (lf 98966650126366)) (node (lf 127005338443943) (lf 44535120453701) (lf 17114718399) (lf 13422649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de1f38497090d 0xc2241cc3ed090d 0x1baa180c3010b4e 0x20ee32783098e46) (w 0xb9241ec2b70609 0x108241fc0f103b2 0x1ca437b48418a66 0x18dc36b84888def)) (q (w 0x113404c48438c96 0x211624c84888133 0xab42dd80d9059d 0xdb419982de908f) (w 0x212e39686d69093 0x1674178484d8d66 0x18cc38086970a0a 0x122436e86df0c62))) (q (q (w 0x18c61f3851b03de 0x5aa427c72d0d1d 0xbb2428c44d0892 0x74c11c839103d2) (w 0x186c31086610cf6 0x214e00186190c3e 0x21562d385b10a19 0x215e08084950251)) (q (w 0x2166245884b0c95 0x1a5c2f9859b05dd 0x1b7c31786330e62 0xab4177462f8db6) (w 0x124c241485b8212 0x39c077801690bb 0x2186396872a90bf 0x424431c62f0915)))) (q (q (q (w 0x2112433c49310cb 0x180c3de484581fa 0x6940a348698f76 0x129c25287f890d7) (w 0x1d4c250875490db 0x1cb4366486d90da 0x21c6243886f8dae 0x1f82439c7290d41)) (q (w 0x1f8a43ac6090c06 0x21d643a88350c1e 0x1cac43bc72d0dcd 0x121243dc4d110f3) (w 0x1c6c2cf487d90de 0x1c6436e471b8c6e 0xe84182487f8e02 0x1ca436748818b8a))) (q (q (w 0x1b5a442c6e91107 0x221e266887790ee 0x1bb2444c877090d 0x222e35286ed8dde) (w 0x1a1a446c3af09a2 0x18cc39a487390e6 0xcec1a087a0911f 0x224e1c385f29123)) (q (w 0x43244ac72d0d3d 0x213c34f410d8c92 0x22660ea8246912f 0x91a44dc5a705bd) (w 0x67c0bc429f853e 0x1a3e34782ec913b 0x227e3ef860b0fc1 0xb2e16a85970595))))) (q (q (q (q (w 0xb562a285c10b99 0x10b433f86e50d89 0xaec16f48a18472 0x22962a285cc9147) (w 0x1a0611c86290d01 0xc02453c5c50609 0x39409f48a98402 0x108c22384249157)) (q (w 0x22b612a8246884b 0x1a2a343c7290d0d 0xb44457c6d30dde 0xc3c459c4851163) (w 0x1fda45ac5bb055a 0x1c6436847f7894e 0x13a424288b78df2 0x22ee44284d29173))) (q (q (w 0x22f610185c70a25 0xc0245fc37505bd 0xe6c12348c183f6 0x1cae44a872a8737) (w 0x22ca369c6ef0da5 0x67c3c148958b76 0x6ec11748c3835a 0x1cb437f48c58372)) (q (w 0x23262e885f2918f 0x232e2d285b3060d 0x8c233fc67f0471 0x8ca466c533040a) (w 0x3b40a448cf8542 0x1e0400b48d18356 0xadc45f477d8efa 0x46408980168f03)))) (q (q (q (w 0x1f3e3fa87cf117f 0x201c469c60b1011 0x506045814091ab 0x1d3246bc08b028d) (w 0x1eba46cc74b0652 0x236646c83310676 0xee246dc38705d9 0x5a1dcc27d04ee)) (q (w 0x52246ec0eb01ca 0x1c8c35148df81d6 0x112c2b448e18cde 0x239624888d491c7) (w 0x5dc22f84af098d 0x1b7c243417782fa 0xbb434b84af8c66 0x1c8c36d48e7870e))) (q (q (w 0x121c475c73111d3 0x239c2cd88ed9126 0x62c1c583b091cf 0x1bac39186b691df) (w 0x1344375c4130d6f 0x1cc4391869291e3 0x187a349c5f305da 0xc33d88f38e42)) (q (w 0x13cc12f856891eb 0x97c11948f789de 0x91a47cc56904b2 0x1b5c24348fb86e6) (w 0xd9c47d48fd8c6e 0x1b0247fc2df11f7 0x23ce216800311e6 0xb3244cc89905c1)))))) (q (q (q (q (q (w 0xadc1704901855a 0x1b3c39486b49207 0x2416305875c8d6b 0x20411949078ebe) (w 0x15862b084f08103 0xc3c484c2ad05d9 0xda41bb82469217 0x243643c85f286d3)) (q (w 0x5f40bc834f0745 0xe8e314862682f3 0x238a313c2bb018d 0x8cc27982590b1a) (w 0x18a619c81db09e2 0x238e31686cf0901 0xb7c1cc825b048d 0x243e15b883d05c2))) (q (q (w 0x16d2488c0e9002d 0x1bbc36f4913857a 0x228a48bc697122b 0x20fc00b88a381d2) (w 0x246e07487809233 0x91a48ec1c90435 0x3c43c0491f857a 0x248e305875e9243)) (q (w 0x120a485c3871215 0x24962dd84bb01be 0x222e267888b0759 0x1f4a493c889099d) (w 0x133a494c7d9079a 0x21cc1d6492b910a 0x133a497c2cf125b 0x1774123493190ee)))) (q (q (q (w 0x24d648b82f09267 0x40415689378912 0x1aee37786ba9273 0x18d432846738ce6) (w 0x1bbe1e684808ca3 0x24ee310861f0005 0x120a347c6370d1d 0x1b3c241487190e2)) (q (w 0x24fe0aa817a927b 0xc124a0c6810e2d 0x250e0dd8207123e 0x19ba4a2c2b705b9) (w 0xd442da43098612 0x91c4a182bd0cdf 0x19d24a3c2070376 0x18d434c46758c6a))) (q (q (w 0x252615d80168d33 0xb424a5c1ff048d 0x253606c8313055a 0x8e231ac6350d19) (w 0x77c4a2468d91ea 0x253e194890291eb 0x206a33dc67b0471 0x1b0421649518a3a)) (q (w 0x25561b6891892a7 0x91a1b1c363048d 0x25221b2c37106ca 0x252617282df03b2) (w 0x255e3ee83650ed5 0x155c2d6834d1131 0x256630288309133 0x182c419495b8c06))))) (q (q (q (q (w 0x257e4ad883512bb 0x25862dd86cf0909 0xb7a4b1c0d30eed 0x96c16f49658066) (w 0xc7418b87ae92cf 0x1efc18987b092d3 0x364168496992d2 0x1c6435c496b8b76)) (q (w 0x30e06182c092db 0x5b2160c6b50909 0xca44a240938126 0x25c6194883c92df) (w 0x17ca4b9c56309e1 0x220c32649758b36 0x12024bcc48512ef 0x1864001497b8972))) (q (q (w 0xce448c497d8c36 0x1f3410187ac9233 0x24f24bfc313063e 0xcd43f049818c5a) (w 0x26162db88709307 0x12ec2414987903a 0xee410549898ef2 0x1f843bc836d12aa)) (q (w 0x6ec0bf819b031e 0x1f841c3895e8773 0x34c16f877906da 0x1f341dc81290192) (w 0x2b423c88309317 0x1d0c06987790342 0x9dc09487871006 0xe14037806b04fe)))) (q (q (q (w 0x1f843d6820b0336 0xaac4c583350672 0x192c34b82f305e2 0x1b5c36f86370c66) (w 0xf0c3e68101091a 0x15c0f381bb07c6 0x1de2319c05b11ca 0x32406982df06ca)) (q (w 0xcc488498b905e 0xca41b2896f05be 0x77c4c34911856e 0x5c05f80bb128e) (w 0xf8c4b782df0066 0xca415b88e50a12 0x24443bc84bb0b7e 0x6ec02b882f040e))) (q (q (w 0x3042da49878786 0x91c1a4834d12e2 0x13cc0f081df002e 0x12ec4c38985103a) (w 0x105c4c589110ef2 0xca415b85cd0952 0x16fc1f183c3040e 0x141c02b81bb0992)) (q (w 0x202448388e50a12 0x260c1dc4417905e 0x18dc325812d0336 0x18cc080848d0dae) (w 0xf8c1e184170f9a 0x202448388e500ae 0x12344258684882f 0x18ce2dd8101129a))))))) (q (q (q (q (q (q (w 0x121a338c7190ce1 0x109a4c1c8e507c6 0x1d0c41884790b96 0x16c037806b1006) (w 0x192c4b0812f0792 0x1b5c36c86370c5a 0x1eb43f0819b1306 0x18cc3e682030656)) (q (w 0x364472850707c6 0x40442188568b97 0x16d4256817a8c67 0x1de423d815b0342) (w 0xf641af843d002e 0x200c3a183b307e6 0x1e1c037806b042a 0x19343508845025e))) (q (q (w 0x1b3c31b862d0dae 0xf2422584850d9a 0x72440e84f309e2 0xbe417b82f50f5a) (w 0x66c31987cd0406 0x6ec2df83e30786 0x2394284850700ae 0x70406c85bb105e)) (q (w 0x202420b87bb0b96 0x24e43e6415b920e 0xf8c0ad87e10656 0x1eec40488e503ce) (w 0x20c20adc907082e 0xcae3f082158c26 0x114c36f888f0bdd 0x257c268859b090e)))) (q (q (q (w 0xf5421681c912d6 0x186c31086ab0d82 0x3ec00186190c3e 0x4a4242805d00ca) (w 0x1a1436686e7025e 0x66c06c85bb0c96 0x2072256c4b50972 0x172e0e081c909e6)) (q (w 0x18dc31684ad1279 0x1eb44c186d70db2 0x66c31987cd0406 0x173425483fd0656) (w 0x1eec2dd80d902b6 0x13242df83e3082e 0x202448388e50a0e 0x56e3f8879b105a))) (q (q (w 0x25543bc84bb099d 0x1f341dc83170fc2 0x1eec18681bb0406 0x63c26743b992fe) (w 0x24443bc84178976 0x1eb418c87cd040e 0x1eec41781bb0772 0xf0c0ad888912fe)) (q (w 0x241c472805707c6 0x155c499415b9012 0x6c40da896a8773 0x6ec1038910836b) (w 0x121c09289308c67 0xc843d1412590e2 0xc643d246cf8f7e 0x1daa18cc6cf062e))))) (q (q (q (q (w 0x63c3ee87b11222 0x4942dd84cf0336 0x1b5c31b86e70786 0x1ec2092c3e3090e) (w 0x1f743b5831f0c66 0x1d9a18fc2030f4a 0xc843d487a10c66 0xc7e101831f063a)) (q (w 0x4943ea83210f4d 0x80c103831f0976 0x239402b81bb0786 0x1da41b48918824b) (w 0x18dc37384cf0976 0x1f0c3e484870dae 0xf8c1e1819b062e 0x1dac4ab8918863f))) (q (q (w 0x1b5c31b86e7082e 0x7fc18f87d5090e 0x183c09289690632 0x15c0dd83e30786) (w 0x183c3ef412591ca 0x105e0ad831f8c16 0x18ce06c85bb1279 0x18cc31686e9099d)) (q (w 0x120a316c19b11ca 0x20a425646339256 0x12141dd8685036a 0x12b606c85bb0d9a) (w 0x1cc23688290859 0x188431c86c1095a 0xc30c861f0c36 0x3fc00e83bb0816)))) (q (q (q (w 0x6d424284d101f6 0x1b343738129025e 0x1b5c31b864b0d0a 0x49447283e3090e) (w 0x3642dd819b0c16 0x6d631684b50972 0x1a8c256c7230c9d 0x201a30dc1290c33)) (q (w 0x5a0dac60b036a 0xca43bb891b1242 0x188602b81bb0786 0xf8c316c8e70f95) (w 0x1ee40f3862112be 0x4943058417036a 0x496472890702b6 0xf8c09284bb124d))) (q (q (w 0x239448384170336 0x4960ad860b100e 0x9cc2b883811281 0x244a0adc5ef0be6) (w 0x25220dac2470bc6 0x6ec0ff833911f6 0x82c15b88fe882f 0xd9448c420b8376)) (q (w 0x4ba310c1bb03fe 0x147410e40d581aa 0x1c9432946378392 0x122443b84d08c9f) (w 0x19ce33986368ca7 0x1eca367c153018d 0x1ec430187bd11ce 0x236419d833f0f76)))))) (q (q (q (q (q (w 0x48447283e303ce 0x182c3dc46df824a 0x257a3b4c7bb0ecf 0x1f7c30588070c5a) (w 0x183c20b820b040e 0x23941f181e70c16 0x173425383f90872 0x6ec42f85070b7e)) (q (w 0x18b61e1812500ae 0x257c30988e70fc1 0xf8c0f387cd1062 0x44c23e47a191ca) (w 0xd241a6883d0b6a 0x253c16f825b048e 0x1e843d1c2b7040e 0x1da442f862d1012))) (q (q (w 0x129c1fc8439086e 0x16fc0dd86df0b9a 0x142428380570786 0xc543d5462d824a) (w 0x183c30587df0f96 0x10e420b820b040e 0xc342e684a707f2 0x217c28385bf0c5a)) (q (w 0x49402b81bb0ed2 0x65449344178786 0x18843bc86df8976 0x23941f183150f5a) (w 0x15c1e183f90872 0x105c40484a70ed2 0x16fc316830d0b9a 0x1f3419581250a0e)))) (q (q (q (w 0x1da442f87a3082e 0x129c1fc8439086e 0x6ec316830d0b9a 0x141c02b83c30b7e) (w 0x21c220bc1250a12 0x1de406f86218976 0x202426281670b76 0x13242ed834d06aa)) (q (w 0xc7c18d87aa898b 0xc6c195462d8c16 0x1882316c62d0f5a 0x12ec3bc46218b76) (w 0x1c6436e84868f43 0xf3428e840d0d72 0x4fc08b87868d73 0x16c064817f0316))) (q (q (w 0x1b9c207848509a2 0x1b5c39686b30d9a 0x20c430984870fc2 0x1312207c5bb0662) (w 0x11f42da8947026a 0x78c15e80070066 0x13bc279855f048e 0x207420783c911ee)) (q (w 0xf0c1f181bb0d72 0x105c16188e50a12 0x141c2df85cd040e 0x1eb440481250662) (w 0x172c10e440f8406 0x102e1e484090816 0x157c056807f03c5 0x2b627784f30b1a))))) (q (q (q (q (w 0xf7c018807f0151 0x18431b881d015a 0x1b04390861f0006 0x12d406880e1085a) (w 0x6a42058481090a 0x19ac36689250ef2 0x20c424386d70e5a 0x103c238846f0e86)) (q (w 0x20b440488030f5a 0xb0c0dd879b0fe2 0x118c22d8437085e 0x15c1e183f9089e) (w 0x80c28385090c5a 0x79c1f188e5024a 0x6d2056c4170b76 0x1c278897308fa))) (q (q (w 0x6d61ee83df006e 0xaf4003847d0b69 0x178c2b1824703c6 0x18821eec4ef09e6) (w 0x249a205c77701be 0x67c0ae816b0966 0x201c09c817f0816 0x4f4003803904b6)) (q (w 0x201a01cc23f0272 0xe404bc0970816 0x182c2e68135128e 0xcc4056842f036a) (w 0x11f40dd820707c6 0x105c1fc8437000e 0x141c28488e5024a 0xe602b83c30b7e)))) (q (q (q (w 0x16d42628097048d 0x9c016813f05fa 0x572013c3310376 0xaf417d82fd02ee) (w 0x58c0b685e50b6a 0xf0c0dd836911ba 0x9c403840b00ae 0x1324003847d0072)) (q (w 0x10bc301860b08c6 0xfe421b83e3015a 0x81c472812500ae 0x16fc1e18509082e) (w 0x54c0ac83a4804f 0x1e140c58926805b 0x159c2f584b3063e 0x31c1d285ab047e))) (q (q (w 0xda446e802d113a 0xafc18288070816 0xf7401388bf002e 0x182c3078603036a) (w 0x81c16181bb015a 0x118c22f8437085e 0x142402b83c307f2 0xf8c47284170406)) (q (w 0x49419885070b7e 0xb625385cc804f 0x16fc28381250662 0x9c21c83f88073) (w 0x9e02b83c30072 0x239a01cc72d0cd5 0xf8c40387cb061e 0x105c472860b03ce)))))))) (q (q (q (q (q (q (q (w 0xe4c4334097804e 0x257c04b831e815b 0xc3c4738808812f 0xf8c0f382150fc2) (w 0x9c04b895f0f9a 0x2492013c8e5082e 0xb3204bc4bb1176 0xd4c2da40c7925a)) (q (w 0xd2c1bc412586aa 0x4f604781488273 0x17320acc4a70682 0xdac1b141638676) (w 0xbee12d837a836b 0xbf63a584950f65 0xeca1a5c4a502c5 0x1cb437a43558c36))) (q (q (w 0xde60cf815886c7 0x17ca1eec6071025 0x45c182440b8716 0x1674273440f8662) (w 0xfcc254441785a2 0x14042cc85f68873 0x4c007811e88bf 0x8ec11f83a4801f)) (q (w 0x149426e851088c7 0x1408f44a58b7e 0x1ad420a44c5800e 0xadc4b2896e8a0f) (w 0x16dc1e684848a13 0x122c43784828b97 0xdbc41781b48bcb 0x24a42db8484836b)))) (q (q (q (w 0x14e42e645f78fb2 0x187e47d87e08c37 0xc1a310c87f0919 0x1602316c05500ae) (w 0x15bc45046b388c2 0x213420846b58ada 0x1b0626e850c8d73 0x232c182827d0419)) (q (w 0x1340a345b38b66 0x2174437848c8f47 0x13923d2c3e70926 0x1c6438047a7916e) (w 0xe601c86fe8e03 0x1be237fc08511bd 0x14942e646f98e32 0xd2417d47198b7e))) (q (q (w 0xb9217dc2e105be 0x81c18147a981da 0x1efe0aa83568f67 0xb923e1c8eb0915) (w 0x20023e4c0290056 0x1b5a3eac80707ce 0xf3424684e906c6 0x22b21b1c4d907ce)) (q (w 0x13c288484384f2 0x21362d882dc908b 0xa42fc5b105c1 0x4243c243a38746) (w 0xd241d248678f96 0xe6e1cf839a9113 0x5c2447c1e105c1 0x1974242848102c2))))) (q (q (q (q (w 0x1b6c39687230d9a 0x124c1e6848b0dae 0xa04181465d8b6e 0x20f413e83068daf) (w 0x1cac2fa427d856e 0x176c13e82468db7 0x136428147238b42 0x22de2e3883c915b)) (q (w 0x222641e827d1111 0x104245dc96705c1 0xa5c3a042c18582 0x23761a685b4917f) (w 0x23ae308860d1061 0x5f2353c6a90d4d 0x5f61ce830104fe 0x141213fc39b1079))) (q (q (w 0x102a47fc3e709b2 0x243c44447c38f86 0x244615b82df04fa 0x29a13fc5c504fd) (w 0x16d248cc04d00a2 0x1f7430f491b817e 0x3400280f28c3f 0x24a602983028fbb)) (q (w 0x1d7a496c4930915 0xf5c27749318c1a 0xf9c24343d78aba 0x197e354865e8abb) (w 0x2202499c1170285 0x1f3249cc2b7022e 0x207249ec7870212 0x7924a0c803079a)))) (q (q (q (w 0x2624a3c02f04ba 0x6e44a340998062 0x155e2ab85e0928f 0xfea2c1c5530b05) (w 0x154c2bf43fb8786 0x137e1e384de8aff 0x11f21fcc3c307f1 0xf041f0447d878a)) (q (w 0xf7e1e083de87c3 0x832107c1bb041d 0x154c2c0420d8376 0x159e2a885668b03) (w 0x7922b4c5510ad1 0x6e40f141e58372 0x17862e0897083c7 0x24e2061c3530185))) (q (q (w 0x6e44214353864e 0x1ace2a986b29087 0x1562424c0ed1091 0x6cc0fb45598a92) (w 0x6ce0d981f883ef 0xfc20fcc3bb07a9 0x152c2b943d5877a 0x15c62a5857087e3)) (q (w 0x74a26dc54d09b5 0xc4c42341d38362 0x15ce19988d08627 0x1f3a423c07d1199) (w 0x16ec4a647cf8f3e 0x23463c58956919b 0x121a284c3290a11 0x170420749398922)))))) (q (q (q (q (q (w 0x23fe28b88fe881f 0x21c216ac32f05a9 0x171c4a148718922 0x15462a888f89287) (w 0x16ca04bc491012d 0x152c35a45a58b4a 0x1ad613e890e8b67 0xa0d8c1b110a5)) (q (w 0x187400146258c4a 0xe31180028c3b 0x2e2012c62b0049 0x191405c46238c86) (w 0x18ae33b82388173 0x8e2321c6790471 0x1af421642398cfa 0x19de35f842c8c8b))) (q (q (w 0x10b233cc6c30859 0x1b1c216467d8d8a 0x136e37984da885b 0x167a35ec71d0b3d) (w 0x1cb432d459f8e3e 0x188e39486228cb7 0x2e235ec7290d79 0x1c9431540b98d52)) (q (w 0x191639286448c57 0x190a30ec7270c39 0x1c9c33b46438e4e 0x1aa639086ae8cef) (w 0x1c12357c7150e25 0x1c5400146bf8e2a 0x8e638a82388007 0x18f233cc7150cf1)))) (q (q (q (w 0x1b94312463d8dca 0x19f6372867c8c4b 0x1962320c69d0c81 0x1a7433446598d3a) (w 0x18ee34e863a8cd3 0x5a21ac435002d 0xf0400b43c5878a 0xf0e1e180168783)) (q (w 0x5a1e3c3c7002d 0x10ec00b44318862 0x1a763f580168877 0x5a361c7e5002d) (w 0x1fcc00b46c58fa2 0x1b963fa80168d8f 0x5a379c7ef002d 0x1d4400b47058fce))) (q (q (w 0x1c563f480168e27 0x10f200bc76d002d 0x2c21e4015802a 0x46008843c8017) (w 0x30a21ec1bf09bd 0x6fc1e340c3837a 0x6de0db84da878f 0x1b0a26dc7930d39)) (q (w 0x1e2c36244df8f1a 0x1b0e3ce86c68d3b 0x1bca362c79f0dc9 0x1e3c38246c78f32) (w 0x1bce3a487128dcb 0x5a382c7910e29 0x250c18040178eca 0x18a629d86288e27))))) (q (q (q (q (w 0x105a1b1c51706c5 0x44c34e44178392 0xd7c3bc47158232 0xac4157868c8e3b) (w 0x22ec01581e4855f 0x424177402b85c2 0x171c288471f870a 0xbba392c2030e43)) (q (w 0xbec18147278d32 0xae42af837a8e53 0x217c17282e109e2 0xaa2396c53703b6) (w 0xdec16f42a984f2 0x17762d685dd1176 0x1d460ed82bb05c1 0x22823b6c39b114d))) (q (q (w 0x13a42a4824f0886 0xf34402479189ce 0x76417047d1903e 0x8041e247e5856e) (w 0x251c0b647e79196 0x220c24247e985ca 0x7ac0f8868c8fd7 0x7c60f788ac83d7)) (q (w 0x133a3f7c4b50859 0x1fce25a88c910f2 0x133a3fac4b50901 0x26043744853896a) (w 0x232e2598632914f 0xd861b082390d35 0x17ca02cc91900b1 0x9b42f8438f871e)))) (q (q (q (w 0x9b42fa469b84d6 0x1c2c2ac48f984d6 0x93c487c5490c8a 0x11cc32286c89233) (w 0x1b2612785588c8b 0xc8e15b832305bd 0x6ec2a9828111f5 0x250e2ce85048aa7)) (q (w 0x22b24a4c0490a09 0x4ba4a6c26d04d2 0x1de24aac06501ae 0xc8a4abc36f06da) (w 0x11c4a4432386de 0x258626c84e49293 0x17ba4b2c4451231 0x13924b3c54f0a96))) (q (q (w 0x114c2f74445888a 0xdc1e0496b89a2 0x25c61be85f28783 0x13921e0c1b90781) (w 0x17c24bfc5490a9a 0xa4433f49818ba6 0x81c28649838516 0x1adc20a49858af2)) (q (w 0x87a4c3c4d1082b 0x134a470c3b111c2 0x174c2f944d38dd6 0x4ba375c8a10702) (w 0x1b6c1d846198c32 0x262e32889548db7 0x14124c6c5db0bd5 0x136428c81f108ae))))))) (q (q (q (q (q (q (w 0x93c273498f83de 0x264e2b585ee9323 0xca44a2850903c9 0x186630c83b0932b) (w 0x178444484631329 0x265e25981689113 0x17d2347c68f0cd5 0x15ac2fa49998e6e)) (q (w 0x6f40dc82dc9337 0x4bc41d84d0933b 0x105620a84ca9077 0x1d963b2836d1339) (w 0x20ac00a80110d8d 0x10941f08422933f 0x10f62aa843c884b 0x17aa2aac1ef11c1))) (q (q (w 0x21e42f749a184be 0xe743d94879899e 0x268e1c586da8f67 0xbb222ec45d0b01) (w 0xbc24d2c38303e6 0x114428049a783ea 0xfc24d4c4d108a6 0x7ec18143f18e1e)) (q (w 0x26b6060847c9357 0xb7a4d7c1090915 0x1af439749b181da 0x211602688449367) (w 0x26d6183804d0289 0x133c43bc8770915 0x26e61f38926936f 0x20da4ddc84b0915)))) (q (q (q (w 0xba42f949bd9096 0xba642588610916 0x1d40d18115028d 0x27062488632937f) (w 0x13b601b84ed03c9 0x270e4be86ab03f1 0x271617088bb03c9 0x271e2af81df09e1)) (q (w 0x27262db83cd11c5 0x134204bc195012d 0x9c28649cb8316 0x164c17449cd8a16) (w 0xe7420742e98dce 0x1bbe2db86ee939f 0x1eaa437c83710de 0x137427849d18c16))) (q (q (w 0x3ac03f813e93a7 0x149426e84ee93ab 0x27664e887ac93af 0x129236bc2850dad) (w 0x24a42f049db8412 0x1342494c2b70b82 0x231c47f487790ee 0x277e48684ce93bb)) (q (w 0x16fc29284dd1399 0x946128890e93c3 0x278e244887f0a01 0x145c4f2c3cd1171) (w 0x12124f3c5b709b2 0xdc447a47a78f4e 0x27a6080848c91eb 0x237a4f5c4dd0b69))))) (q (q (q (q (w 0xe1c31748df8106 0x27b62b589e08c5f 0x124425d8195099d 0x27c61f9850a93df) (w 0x27ce19b81db05c9 0x78a4fac0df059d 0x1c9c37049f784be 0x22961a088a48e4f)) (q (w 0xb7a0a0c1a30281 0x1a1416749f98676 0xcd416f49fb8e36 0x68c044813e866b) (w 0x27fe14b83b093fb 0x28062b083df09e5 0x236a501c60b0fe1 0x129c4524a058d32))) (q (q (w 0xf8423a8426914b 0x1af615686bc88eb 0xbba503c1850759 0x1a644cc42ef870e) (w 0x21ee43d85f49333 0x1fb2504c08f0055 0x25dc0954a039406 0x282e19885cc92ef)) (q (w 0x27de27989f709dd 0x109a4dac1191369 0x80c1834a0d811e 0x170429c8a0a941f) (w 0x39c1704a11894e 0x23c0a34a1383b6 0x28265048144942b 0xb7a50bc25d03c5)))) (q (q (q (w 0x76c4814a19864a 0x124c4044903864a 0x9ec2c04a1b9006 0x76c15c82dc943b) (w 0x28861f68938943f 0x8c214dc29b053d 0xb214fc1ff053a 0x84c208402d8b7e)) (q (w 0x244a511c8ff07ce 0x170c28949138b8e 0xdc0f145758aea 0x170e277825b03c7) (w 0x1404282827103ed 0x91c1b4898c944b 0x34407083a2931b 0x28a61a48246944f))) (q (q (w 0x267e415800b133d 0x28ae01980290455 0xf52157c2af059d 0x24544964a2d88a2) (w 0x216e42d81090d2e 0x2454517c4910915 0x23fa518c2f10d2e 0x1782519c3e70c42)) (q (w 0x182c3cb4a3586fa 0x28de1a8891a8f2f 0x1412515c2571455 0xe5c4d546218c42) (w 0x1ac14b86189473 0x1e5c3cd46198642 0x1e6e1e684e88f2f 0x28ee19280ef0fc9)))))) (q (q (q (q (q (w 0x28f60ec8029045d 0x18ca360c2070d81 0x4ba0c1c4bb0306 0x245449c4a3f80d6) (w 0x24d649a848a9483 0x58a521c1df12e5 0x112c1ef4a45894e 0x13cc2258550948f)) (q (w 0x11841fc455189e2 0x1e409f4a498a1a 0x61c2674a4b8232 0x170419785cc949b) (w 0x4f6251813c949f 0x121a251c5c11415 0x171c3604a0b88a2 0x294615e87be8d83))) (q (q (w 0x6da529c8af0905 0xca449441b7877e 0x1f9619287e4877f 0x1eca494c5bf1399) (w 0x16fc4f547b38b8e 0xa7e296829e939b 0x284a016c52f0059 0xcb4525452d866e)) (q (w 0x17762eb85dc865b 0x1faa1b1c49306c5 0x62c4d149eb8b76 0x65e0cb86189347) (w 0x222220bc5b9082d 0x168c28946198652 0xaec296450f8a1e 0x7c628c81f08a27)))) (q (q (q (w 0x18621b1c5b706c5 0xd4212452d8b82 0x11340b446198846 0x1fbc24048898892) (w 0x11bc2358061144e 0x1fbe3cb840d0822 0x284e25a84b90859 0x13640e485b909d1)) (q (w 0x2c44a4868c9497 0xb44166826b0686 0x18d448482f10436 0x7bc15686990cea) (w 0x934166468d8f2e 0x19d431a868d0436 0x86a126c1ef055a 0x14644a682730d1e))) (q (q (w 0x1892346c1f103de 0xbc401089490162 0x1bdc42782d109d2 0x16e4336866b0d0e) (w 0x72426c8a03055a 0x1a3e3cb81ef0a32 0x18d4126801b05a1 0x1b22126ca03055a)) (q (w 0x1bf427484e70886 0x1a3c10e821b049a 0x16e433f862b0e16 0x1a3426c81ef0a32) (w 0x7c42a581c9055a 0x110c487462b8f2e 0x110c2ea859e8887 0x13a4273824f0c56))))) (q (q (q (q (w 0x280c2dc824d0dfa 0x86c0f8854b131e 0x13640f78519043a 0x9360e882d083e3) (w 0x270a127c5070901 0x288c27444438f2e 0x1b44463896d0df2 0x136424986ef0d9a)) (q (w 0x289c50945078b6e 0x1e5c2dd86ef090a 0x18ae42c81288b3f 0x1402346c0ef0e29) (w 0x1a3e26c850187ce 0x21662eb85c50b69 0x1f3441a83530f0d 0x26c21a9c7bb0ebe))) (q (q (w 0x804117494d866e 0xfb4479498f80f2 0x1e5c245848701f6 0x26c61f3848c91e7) (w 0x270e08282b505e1 0x1e5c4be864701c5 0x191e112813e81c7 0x38a511c4711001)) (q (w 0x295608081050216 0x28a250cc2b71431 0x5940b3828304c2 0xf520b3c17b113a) (w 0x10fc26742618d62 0x1e5c0ad428389a2 0x16ce3cb85b282b7 0x1e420f5c79703d5)))) (q (q (q (w 0x1e5c4be46b18f2e 0xe3cb80028f23 0xe8a30ec7970c39 0x1e5c49d43a38f2e) (w 0x18963cb86249277 0x1a0233fc7970cfd 0x1e5c33d46818f2e 0x190e3cb86428cf7)) (q (w 0x1baa11cc7970471 0x1e5c45046eb8f2e 0x25f63cb89829143 0xaba1b0c79706c1) (w 0x1e5c51342af8f2e 0x260e1c58a068f2f 0x281e40d853b149d 0x11cc2b8883711a9))) (q (q (w 0x2284365870f052a 0x134414184530cee 0x11ce1368a030a96 0x1b2e03c82010461) (w 0x293c2e685bf0f8d 0x235630587ca8f8f 0x123c5278a278f9a 0x295e24d88009453)) (q (w 0x28a651485410a8a 0x1bb435083af08e6 0x1a1434586871096 0x174c46485f50316) (w 0x542239c38b0be6 0x5d40b980b5124a 0x1bc4374865f1106 0x15c4236845909a2))))))))) (q (q (q (q (q (q (q (q (w 0x17cc2e988c90bea 0x15b45098632816b 0x164c0c58299016a 0x1a0c340831b1406) (w 0x8e432b86430e1e 0x174c2fa854b04da 0x208a05ac38b0be6 0x28a405a42398ada)) (q (w 0x276423982d30496 0x62c497830f0636 0xe2c2f9859312ea 0xa661ff8938816b) (w 0x1d7c25388031012 0x201a1ffc48f090a 0x1d7425388010532 0x223424283ff0c16))) (q (q (w 0x1a7c425831d091e 0xa661d786a11106 0x1f321ffca4f0f95 0x182c3af86438946) (w 0xc74187829907fe 0x164c497831b13b2 0x16ca14cc9750be6 0xa0c411881b039a)) (q (w 0x295c1d786a50dda 0x1504298853b0a8a 0x23242fa80b50532 0x11cc1698a030ba6) (w 0x24bc187831b13b2 0x17cc2c989750316 0x21cc16640b58716 0xe8a14cc31d1306)))) (q (q (q (w 0x3340b881730082 0x5ca066c0db02c2 0x544020c1710082 0x33406880db8f2e) (w 0xa0c229842d0cb2 0x196c2a584cf09a2 0x33635286ed0d3e 0x7da0b0c31b13b1)) (q (w 0x25240fbc6250cce 0x10c0fb42d38162 0xb4c0b881750166 0x196406d404389f6) (w 0x43c0b840b3885a 0x187432a864902a2 0x141206dca031276 0x1b4c021859f07d6))) (q (q (w 0x1bd437d865f118e 0x200435883cd0dfa 0x151441182391036 0x14542a085310a76) (w 0x43e070826d0a96 0x121c41183e31179 0x114c05941f7906e 0x197c37384d10506)) (q (w 0x37c2a586e11096 0x7dc40340b381a2 0x1d741ff84a71002 0x24ec38841f78f96) (w 0x121c22b83e90ae2 0x114c50942d3906e 0x196c37384cf09a2 0x280c2a5879701b6))))) (q (q (q (q (w 0x36e07080d101be 0x34413682d311a5 0x17d450180b301c2 0x191414a88a085a7) (w 0xffe268828307d7 0x2524282804502e9 0x120402183d10a42 0x1afc33c8a130ae2)) (q (w 0x54432b86590d5e 0x197c44188c70082 0xffc37886e90dce 0x106136854b0316) (w 0x1fdc020856d0f8d 0x37c2cc859301b6 0x7dc49180e101a2 0x17cc2e98a030166))) (q (q (w 0x17d42b5818b1192 0x26c0b940418716 0x19ec32f8151052a 0x24ec378863f0caa) (w 0x122c22b804907fe 0x7dc1698041090e 0x164c2a5856b021e 0x34406f826d0b32)) (q (w 0x174c50180b301c2 0x62c2fa88c90be6 0x58406683af0716 0x280c186830f0636) (w 0x25d40c58299018e 0x174c2c988c90bea 0x239405a838b0be6 0xeb450180cc8083)))) (q (q (q (w 0x2d44728041058e 0x62c46485f30ba6 0xb2020c38b0bea 0x23c11940438662) (w 0xc3c51340458a8a 0x10439b86a7075a 0x1392059c18b0716 0x136442983cd1232)) (q (w 0x206c41185b9016b 0x126c268828308d6 0x1cd4376872f0dee 0x150428a8a03075e) (w 0xeb40b0853b0a62 0xe2c02087370d4e 0x15142a088010316 0x1cdc35383ad02c2))) (q (q (w 0x3360c5838b0082 0x1a9c1d6831d120d 0x62c1c580410e6e 0x43e2478a4e81b7) (w 0x1704452426d899e 0x1d0c0d488aa852b 0x12ec08984710ef2 0x7da14cc6c31006)) (q (w 0xa6430581f78afe 0x80410185ed052a 0xa66144823103f6 0x2d20fbc5ed03ed) (w 0x20742dd846b0a2e 0x7dc3058803104a 0x80c0fd829903ba 0x23a437b82330462)))))) (q (q (q (q (q (w 0xc741368a030e62 0xa54141872f061e 0x36c39a86ed09a2 0xc340b080b3019a) (w 0x1a9c1d78289075a 0x62c1c580410e6e 0x200c2388742816b 0x182c511874083ef)) (q (w 0xa5405a808903ee 0x36c39a86ed09a2 0x1a9c1d681610166 0x62c1c580410e6e) (w 0x58405980cd021e 0x10439b86a7075a 0x1642020c18b0716 0x7ec18340b38b06))) (q (q (w 0x17ac4c685a10b5a 0xc1c0fd8246816b 0x3362d085ad0bb6 0x1cc06dc7910c71) (w 0x74c312866280e7 0x9b625a8632821f 0x18aa144c4d913c9 0x4438242958202)) (q (w 0xa6640780150016 0x1144163c3a30859 0x841e880b10092 0x1204243848b0996) (w 0x220c47486ed0906 0x16dc39787310e6a 0xb4e1bf897c8043 0xffe23583e50819)))) (q (q (q (w 0xb743e482bb0de5 0x10360e482d085bb 0x16c42d385330a19 0x994131816c88e7) (w 0x160e0dd894a8aff 0x43a2c8c4950915 0x7e16682cf003e 0x18aa086c61d0219)) (q (w 0x2512087c18501fa 0x2c40714325864a 0x18e60fd891e81c7 0xcbc2e08301060a) (w 0xc0431c876c8c7f 0x3bc193888e8c73 0x16ec1af89f48c93 0x19561e582c686bf))) (q (q (w 0xfe232cc5c7141d 0x1aa41ea404f809e 0x2ec0a443d592a6 0x7bc4844663828e) (w 0x1aa6328812a8d07 0x13ba130c3a304c1 0x4fa0f1c4f103c6 0x41424546af81d6)) (q (w 0x1bf602987a28d7f 0xfea244c62f0911 0x182c417471180aa 0x45c1d247a39056) (w 0x1f261e68a4a8f8f 0xec206dc0db00e1 0x4444fe47f78336 0x250c176480f81ca))))) (q (q (q (q (w 0x7bc18a88e69057 0x165c2c98692905f 0x8a411184f48b2f 0x8a628d85068447) (w 0xe648e80391159 0x404283c62f0915 0x23ca24cc4990c5f 0x1262349c48507a6)) (q (w 0xe1c2aa4499862e 0x71414882208aab 0x72c1e984e890e7 0x19ec0f6893a9157) (w 0x3ec07f83a2915b 0xe241c0867e917b 0x1abe04186ae91a7 0x140a472c10b1275))) (q (q (w 0x1b3a137c26f04e6 0x6744ff4503857e 0x3c407484da91cf 0xf44222848089b7) (w 0x19e437184be888b 0x19e65168486897f 0x110a371c8bd1425 0xb2a48cc01d0806)) (q (w 0x25d248fc35d039a 0x1ec36149238752 0x1fa24a5c0e71287 0xcce19980ed06da) (w 0xc9e07683270f01 0x1fa61e783e5058d 0xcca1a3c3470e35 0x1c8a199c7790356)))) (q (q (q (w 0x82428847238f46 0x173c4b8830493cb 0x6ec12345a18b42 0xc141838395072e) (w 0xa3433d49718f46 0x70c1ae82ca851b 0xe3e2e9838e93eb 0x115c4ffc5d10859)) (q (w 0x1562507c5f50be6 0x72420b82cb04a6 0xab40e181b084a7 0xc8c3a645598392) (w 0xd0c2f94a278e96 0x114426843438ba6 0xa36149828c9453 0xa3413480db0439))) (q (q (w 0x86c501893b0cf6 0x1c6a06dca0303d6 0x110a134c67b0baa 0xa3624184850882) (w 0xa4e1e583e90fd1 0x1c320d3c1a70ec5 0xbc50b45d59276 0xb16162871a8e1b)) (q (w 0x1c6e0de81bb0605 0x1fa61f480610821 0x91a50bc1190d85 0x1e8c38942478f46) (w 0x1ad63d186b48e27 0xda2314c7a30c51 0x1e8c1b243698f46 0x23de3d188f686cb))))))) (q (q (q (q (q (q (w 0x210a105c7a30415 0x1e8c1cd48438f46 0x23ee3d188fa8737 0x9fa488c7a31221) (w 0x1e8c3b6427f8f46 0x2e3d1800a8edb 0x52008c7a30021 0x1e8c14d40158f46)) (q (w 0x26363d1898c8537 0x18fa0b3c7a302cd 0x1e8c05a463f8f46 0x160e3d18582816b) (w 0x33231cc7a30c71 0xacc1a340cd8f46 0x280c058810c868f 0x1e8e08886c28163))) (q (q (w 0x19fa516c11d0601 0x5436143838706 0x75c2af84f49497 0x13642734a578a6e) (w 0x2c0088a4a94b3 0x7c12583aa8017 0xd7433f4011859a 0x6b409e401f86b6)) (q (w 0x1b0c1b2883e827b 0xc0c08e811b03f6 0x17141d088810e36 0x156c27a41ad856e) (w 0xfa4246424b8a6e 0x6f40dc82e0891b 0x1d7406c87b8837b 0x11dc1f98840907f)))) (q (q (q (w 0x11de085848c87e7 0x69e46181a70ee1 0x68e0cf81a30e75 0x68c3b181a90e79) (w 0x1e1c0d68778891b 0xa9c2a18230835b 0x23441cd89aa8e77 0x1e2c2e282b706e2)) (q (w 0x1cf608c88a886e3 0x22a614e82a1048d 0xc92461c7970909 0xe6412348d183b6) (w 0x3840584399873a 0x18e61cd86388163 0x59a525c1d50649 0x3c4379416782a6))) (q (q (w 0x1f3252dc74501d2 0x8c1464a17942e 0xd740e682cc94bb 0x297e025822a839b) (w 0x19621cac395048d 0x16c43924a61856e 0x1d7a299c5330cb2 0x10b2513c74f144e)) (q (w 0x214c14188bd08a2 0xef409180d709a2 0x28b61008a2c8247 0x2302531c357048d) (w 0xdce1b988fb0732 0x59a454c8a90461 0x176c12341678222 0xe561cb839494cb))))) (q (q (q (q (w 0x19520d9c2710365 0x46c3794397879e 0x23ec1cc8a2d1182 0x1d7c3f28a191176) (w 0x1dca32ac2b70e92 0x1d1a3a4c81d0f02 0xdcc46846558caa 0x59e009816686e7)) (q (w 0x1e5441288fb11a1 0x149c1174747902e 0x13642224527840a 0x22a23cac6f71106) (w 0x14cc32c8419057a 0x91a454c5430406 0xeaa49fc399127e 0x92c3ce469b8d36))) (q (q (w 0x1ae4243424b8372 0x1e62534c3e714cf 0x6cc2fa424b8496 0x3b409e41b39212) (w 0x1ca615b8728827b 0x1e260dc894f0f11 0x22ec1b283991355 0x29ae15b85c105be)) (q (w 0x29262988a490a21 0x12862a284a10b99 0x1dfe3bf87810f0d 0xc0c11582570735) (w 0x34c3b0422b8b8a 0xb9c48887cf0ef6 0x293440945c58192 0x250445284a10ebe)))) (q (q (q (w 0x20742cc84e908fe 0xc0c1be85f30efe 0x1e04535836503f6 0xb7c2e089030f12) (w 0x3244a781c1056e 0x44c30686c28ef7 0x25042744a4d8232 0x16643068a6d903a)) (q (w 0x5c08d876294df 0x19541be80d3077e 0x2934537840b0be6 0x7640e089030942) (w 0x245439a877b129e 0x1b6437b884b0dce 0x17b448880f90916 0xe9c06485c10f12))) (q (q (w 0x1de44f788128cab 0x1d8c4f78782949b 0x1c144f780168ec7 0x1d52537c1190226) (w 0x1dda538c77101a6 0x29bc5388a7393de 0x1dec32a8a4d0c16 0x245437b86e70e6a)) (q (w 0x3e424586d91096 0x17044a7891103b2 0x17b41d380c90f12 0xc0414286b28cab) (w 0x80c299865908e6 0x122c091848688e7 0x1da2091c9150dda 0xe7c41a45338caa)))))) (q (q (q (q (q (w 0xb7c1b281fb0606 0xe7e15b87810b82 0x10f42da80c10789 0xefc18182030cab) (w 0x17142ee827f0736 0x17044a788bb03b2 0x32415b8903073e 0x1e242998869074e)) (q (w 0x185439445338192 0x1704306834b044e 0x1cd42f94227929e 0x1716245837d122a) (w 0xb7c3c0836d0fc1 0xc8c3614615856e 0xc8e38a81190226 0xadc45d89711221))) (q (q (w 0x253c0ec83228ef7 0x34c4ab876a8647 0x18543bd8323144e 0xb9c15b85c105be) (w 0x255e2f680c90f12 0x255c3d8860f0f75 0xdb41b887e292af 0x1c543a7437182be)) (q (w 0x1f8c3b5827f01a6 0x1f8e51c81b48e2b 0x22ec0ec83710e2a 0xadc2e0894f05be) (w 0x18243de43718192 0x14cc4ab83710f62 0x292a1b8c0c90f12 0x14ce1ce839906ca)))) (q (q (q (w 0x18264f784bb114d 0x1ac622c85990d61 0x9f438ac113142d 0x1e244a7836503b2) (w 0xb9c0768327129a 0x1ac23dec5c1056e 0x102c1c785f50956 0x1cd41d7817102ea)) (q (w 0x2454353865f0dee 0x16440c286e10db2 0x20743f8877f0bca 0x7ec181837d0ebe) (w 0x7041ac836504ce 0x1e044a782df14d6 0x170415b87891206 0x297c08f46b18f7a))) (q (q (w 0x7ec181853304f2 0x1dfe2e082b706ca 0x3a41ba82db0f3a 0x16d40fd8a64914f) (w 0xf1c36183c50606 0x1e124abc11d0732 0x26a513c7870c16 0x12fc32088770142)) (q (w 0x11641dd8441085a 0x12142fa84ab04ea 0x1cd4093817102ea 0x2454328865f1106) (w 0x17942c886e10db2 0xf841f9409b830a 0x12a41548a1d085e 0x1734118850f0c1a))))) (q (q (q (q (w 0x26c51340a18a62 0xec1df837d120e 0x26740ea8957023e 0x3a407888a712de) (w 0xadc1b880f90d62 0xfce3de815f0b82 0xe943f383c70cdd 0x1dec29980e901e2)) (q (w 0x9f418381bb0402 0xadc2f683f30bc2 0xe7a1f9c5c1074e 0xb6c3bf439f8f12) (w 0x7ec1dc44ab81d2 0xf1c1e283030b6a 0x12fe08e83990d8a 0x1084118858f0c2d))) (q (q (w 0x20141e485450942 0x163e26c82891172 0x185c45c84a10fa1 0x143c288858909ae) (w 0x163c41385310462 0x265c2f24589903e 0xaa41a780a50146 0x151421082311086)) (q (w 0xa2445c88050792 0x209a051c1c109b2 0x162430580a30142 0x18b4025839b103e) (w 0x12fc08f83bf0402 0x25bc46881c103aa 0x3a42e082b70956 0x1c6a050c0f901e2)))) (q (q (q (w 0x2843cf800f0742 0x75413f400f8b82 0x8041b286c512de 0x3c13e83070376) (w 0xfcc1cf80e901e2 0xe9c15b83710f7a 0x60c382400f8b82 0x464113877d002e)) (q (w 0x253c0ec81170226 0x10f42f385b48143 0xb7c48185c10147 0x10641fc40a5856e) (w 0x8c4287860d0872 0x2940c1c5310b9a 0x2962e0811f0182 0x53422c83bb058d))) (q (q (w 0x5d424285f5003a 0x220c39a812702e2 0x1b6448a86510cbe 0x164425e84b70dc2) (w 0x289c0c2809b0bca 0x241c36b80a50076 0xbec1a488fb1086 0xe9c1be82ff0732)) (q (w 0x22ec16f80f90b82 0x3c050894f056e 0x226432a403b86e2 0xc0c04dc1fb0406) (w 0xb7c0ec803b077e 0x170415b8903129e 0xa64306800a8077 0x10ec21884350c12)))))))) (q (q (q (q (q (q (q (w 0x464077800b802e 0x28ac1cc40178176 0x184441840a185fe 0x1824093c813014b) (w 0x7ec47d814d8ef2 0x142426280a10606 0xec05d801701e6 0x3c2e082b706e2)) (q (w 0x1c6c3e380f2802f 0x241208245037a 0x17041d380170026 0x2a00bc5ed001e) (w 0x16d2005c0ef01ce 0x75421e80bf0e46 0x14244b788d101e6 0x1dec005814d11f6))) (q (q (w 0x9f418381bb0402 0xdc42f6801714c2 0x2e00785c1056e 0x17741e383c50b69) (w 0xb9c3e781130232 0xadc0514017856e 0x1b5c06081830b82 0xe6c47d88430d8a)) (q (w 0x240c18187290692 0x5c15b88bb05be 0x26c2e0894f03b2 0xadc16f89030b82) (w 0x201200bc94f03b2 0x14c42a288270512 0xe6c421881f0462 0xefc100804b0692)))) (q (q (q (w 0xb7c45d81c1002e 0xadc3c48903129e 0x4c411586c4802f 0xb6c05d82b701de) (w 0x3cc050811e8077 0xe6a01dc0bb0076 0x14244b786c503aa 0x170415b83030076)) (q (w 0x12ec1ee403b8176 0x12ec4db404b8f4a 0x200c25088130137 0x6b4412818d0096) (w 0x13140b7883506a6 0xb9c47d86c301de 0x7ec05d80f90b82 0xe9c00b803b0406))) (q (q (w 0xee007800b06e2 0xf1c1e288590d85 0xadc01d85090d8a 0x3c00580170176) (w 0x3ca01dc371074e 0x12e05d80050232 0x1e7c4ce860306f5 0x12c01d823d048a)) (q (w 0x3c1d38371002e 0x23ec17d40178016 0x106c254403b85be 0x181c27a85cd0466) (w 0x3f451940a38a76 0x209440e87871006 0x17ec2da41318ebe 0x2fc41a80a3087a))))) (q (q (q (q (w 0x28e2e082b701ce 0x53618382010d85 0x151441a83a10261 0x3bc01482330a76) (w 0x95c13180a3029a 0xb6c1a488fb048e 0x6ec01d81e714c2 0x17842e0827d060e)) (q (w 0x1b12014c2b7074e 0x10f431c8247146e 0x14244b788d103aa 0x6ec100803b0052) (w 0x29842f0827d060e 0x1704007800b002e 0xe52005c2b7074e 0x255c08f400f83aa))) (q (q (w 0xadc44f8395077e 0x12ac4b781d50b82 0x5e07880e901da 0x1a72014c7650f15) (w 0xd94100896f001e 0x5c2f0827d060e 0x185407480f10052 0x2c15b815f0b82)) (q (w 0x6d41ca88c0801f 0x12842fb401786d6 0x12ec36c87d71106 0xc8c3a785e50b22) (w 0x1dac07c85c11206 0x28e0fd861e8053 0x3cc28480a10606 0x1a3405d804b023e)))) (q (q (q (w 0xa62e082b70052 0x22ec0da83951355 0x2862e082b7066a 0x1b0a098c2b70fc5) (w 0x12c09885090c1e 0x170401480a10176 0x1c6c1da899c8053 0xa62e080290f16)) (q (w 0x10f405f866f048d 0x25bc468869d03aa 0x298401d861f0a12 0x8040dd827d0bc2) (w 0xee15b85c1060e 0xec0988a4b12e1 0x170401483070376 0xdc415b800b001e))) (q (q (w 0x3e2c686168017 0xcb2005c00b0ed1 0x13c1184029833e 0x118412382a11152) (w 0x1c942e682850d66 0x16c4180853110aa 0xee2e08307057a 0x2152025c60d0f69)) (q (w 0x129c50a404f8bfe 0x1fe43068a1a8143 0x123c2e085cd0a8a 0x2e00584930922) (w 0x1e720a6c9030e91 0x76c468877f06ea 0x60e305881a82df 0x3a40b78185903a)))))) (q (q (q (q (q (w 0x136a0c6c15f029a 0x6ec100836511a2 0x6340d6c27d060e 0xadc0af87bd029a) (w 0x6544db418d8b82 0x16dc3b9880b0976 0x173409984a8836b 0x23ac0da853b1206)) (q (w 0x1e12113c5c101f2 0x8ae40d883106e6 0x8ac30586111499 0x1c0437687330816) (w 0x6ec1f385050e06 0x9f4183874703ce 0x16540c6822714c2 0x164c2db85c1056e))) (q (q (w 0x144c4c783c6831b 0x17a425484f11476 0x76c46885cd0c1a 0x6343fd88030a76) (w 0xefa0c6c5b70b82 0x3e40b784db0b8a 0x6b40af814d01d2 0x170415b815f029a)) (q (w 0x88c47d800e829b 0x21c01a81fb0466 0x2ec0798009147a 0x6d448181db11a2) (w 0x3e1d385ed01f2 0x234447d890d1499 0xc1c1be81bb030a 0x53400785e104fa)))) (q (q (q (w 0x6342a284a1114a 0x164c2db85c1056e 0x207430787d8801f 0x28f409880a2829b) (w 0x4cc0b780f30012 0x240c46885cd0176 0x28e2e0814d0a76 0x61446880170c3d)) (q (w 0x28c13e83070376 0x16dc2e082b7001e 0x14ec3fd400f92be 0x124c2e085cd05aa) (w 0x3e2db800f091e 0x1da200bc1d712e5 0x2e197800b001e 0x1212007c08d0e75))) (q (q (w 0x16c20840a392ee 0x53614e82328263 0x8c20b7c18b136d 0x283a0c2c29d03fa) (w 0x8449386e90f2a 0x12ec1c389ef0fe6 0x1114507418d832a 0x16641d188830dee)) (q (w 0x249c2f980dd0dd2 0x18244f787f30042 0x6b60ca84bb070e 0x6d62ad853709e1) (w 0x91a0fdc3750f51 0x11241ef41fd92e6 0x287c42681fc8447 0x8bc119827711f6))))) (q (q (q (q (w 0x76c047853d03fb 0x8ae00587cc844f 0x1b0a0a6c5410299 0x185a11ec08300f2) (w 0xd9415d823d029a 0x1e7417282e106da 0x191a120c5ed01da 0x3e449e8511033e)) (q (w 0x121c24584d707c6 0x1cc437b88e909d2 0x184c3f088930e5e 0x9162a081c10b7e) (w 0xa24534801b14a9 0x191c287401b86c6 0xf8c07c856b033e 0x121c24585f50f0e))) (q (q (w 0x1bd44258861135e 0x16643f08a6d070e 0x25042a082450c26 0x8c2122c1c109c2) (w 0xaec2c1829b047a 0x14c430b88490572 0x75400d8825048a 0x280c2f682410382)) (q (w 0x13844a088030f3a 0x253200dc0ed02be 0x9061b282470572 0x6c122c9591069) (w 0x95e30987e08037 0x220c37489ef0655 0x6c3bc84bb0dde 0x29411588031026)))) (q (q (q (w 0x184c2b4401b8016 0xae4131844b06f6 0x217c17084f309e2 0x8ae0ed853b13e6) (w 0x9fe076836505c9 0x14ec1a585a30c51 0x141426b86288533 0x12ec24186cd118e)) (q (w 0x20941f382991026 0x32407786c30a4e 0x9dc13f87790456 0x8f4119822f03ce) (w 0x207429d81db0a26 0x6e00d879d1006 0xf9c28284af0e05 0x3bc3618527104a))) (q (q (w 0x79c13b827f0456 0x144c11e8233045e 0x200c40e853b03b6 0x6c2ca85b70f3a) (w 0x8ae1f084268037 0x15c1fd842f08e9 0x76414e84250462 0x2534170861706ca)) (q (w 0x231409e80ed0ae6 0x15c107413d811e 0x8bc17082770c32 0x129c0478545008a) (w 0x11645285bf0b4e 0x1094217845b0455 0x13541e48426841f 0x182426c88131172))))))) (q (q (q (q (q (q (w 0x1f8440e88250b6e 0x51c1db80c90ef2 0x15c02a82311412 0x764212820f07f6) (w 0x18a409e80450382 0x168c2d385bd0b7e 0x1514452808f094e 0x94200dc00b0036)) (q (w 0x1fd427484e507fe 0x220c37b879512da 0x136441b86d90dba 0x20042db83cd1046) (w 0x14c402bca031022 0x292209ec60d0a82 0x15c0ff822f00f2 0x169c306813d0c16))) (q (q (w 0xb9442f82e111f6 0x2874285413d837a 0x8141e18435078e 0x4ec4628233045e) (w 0x182c02b853102c6 0x8ae2f680ef01ce 0x8ac2df860b00ad 0x8ae301883280af)) (q (w 0x183402b82778c16 0x26f43734057827a 0x15e02b8182827b 0x292413d80790461) (w 0x25340ff85b10a1a 0x1bd20ffc3750482 0x13641f384e911fa 0x208c120c3cd0b6e)))) (q (q (q (w 0x182c400427f8382 0x15c305827f0533 0x6e40ff427f8036 0x14320ffc53103aa) (w 0x204214dc5f10ad6 0xaa6306829d8c16 0x27bc16dc8850ddd 0x1ddc3ef82fb8976)) (q (w 0x183c30582a905ff 0x42c0d6432383fe 0x65430489b7019e 0x1fe43e988050976) (w 0x180c0ff83230ede 0x183446a827f0c1e 0x2c00d80571406 0xbec40641ad8b6e))) (q (q (w 0x9043ed87750c1a 0xdd41b785bf0382 0x1fe2120c01b1136 0xfbc1d1427f8c1a) (w 0x63449380dd019e 0x9fc25d81950c12 0x1ff43e988050ede 0xdbc1ba82410f82)) (q (w 0x6b42de85bf1136 0x2c00d80571406 0x81414d40cf8b6e 0x20543eb8705070e) (w 0x6364c9892881bb 0x14c430780dd12be 0x135c36688611046 0xa2445c84850b32))))) (q (q (q (q (w 0x37630585b7079a 0x1fe4304860f0fa5 0x180c06e81ad8ede 0x37630685b711aa) (w 0x2034304860f0fb5 0x16fc2db82890eea 0x39c30680dd035a 0x16dc06780c901da)) (q (w 0x6c02b81d90382 0x15e00d81830016 0xb9442f85e909e1 0x76c46281fc819f) (w 0x6b62b083de81bb 0x20c03c83c71401 0x14ec0ed851301ba 0x1dda02bc01b00ae))) (q (q (w 0x183440889270976 0x51c076817f0c16 0xf8c1fd80551412 0x1140ec8425041e) (w 0x129c01685a701ba 0x15c2a288a5011e 0x49a00dc00b0036 0x6c24882a90922)) (q (w 0x15e0f3822e8037 0x1a3a041c5b70f4d 0x1504418412790fe 0x90635486e083fb) (w 0x13cc2788035148d 0x168c2d382e104ff 0xacc4d989808513 0xc5c283429b8ba6)))) (q (q (q (w 0x6c3af42fb8202 0x10bc1f088408647 0x143c13d8a1d08ba 0x1f4102884707ea) (w 0x6c482832284f7 0xae40ea82468647 0xae61b282df05ca 0xcaa172c1c1045d)) (q (w 0xc8c00587cd05f6 0x3a4361432d848a 0xbec46a433581e2 0x19a41f18a2485f7) (w 0xf242348a130842 0x1b9c24284d11352 0x1b7442588830e02 0x73c487434b8db2))) (q (q (w 0x23cc1e988b90106 0x9b425c834b1442 0x73e26c819b0b6e 0xcb418f82fb12bd) (w 0x222a17dc00b0646 0x12ec4f7860905d2 0x1d3c1c381910eaa 0xd641b780c914b6)) (q (w 0x1bcc16e87390ea2 0x6460ed874d0ec2 0x125424889310ea9 0x15a00dc01b05f6) (w 0x15e1b18a330382 0x6c3b3801b0f75 0x1ec44b485068037 0x6a16ec7af0202)))))) (q (q (q (q (w 0xfa435c42e98672 0x141c43442fb88ee 0xbf4186833d0f62 0x6c448874b0202) (w 0xba400587af0422 0x1c0439a845e8017 0x15b424386dd122a 0x4c402b401b87da)) (q (w 0x25b41f3881d1282 0x15e40189b10dba 0x22d2098c14b02e1 0xe2434d414b83a2) (w 0xb2c48f81d1055e 0x1a8439786d50c6a 0x5c62dd848513d6 0x1e1c157c1150f45))) (q (q (w 0xbf6087878685d3 0x1b3201dc2030075 0x16ec24288b9058a 0xc8e1f689e2858b) (w 0x233a196c3410ebd 0xcf652b81d70836 0x4635386350021 0xd2e342884b0b21)) (q (w 0x170426e82031491 0xd8e1cc863e86a7 0xc021b5c8df0d85 0x13e1018659009e) (w 0x22821b6c05b09a5 0x5d42fa845304ea 0xd6c25c84b510ee 0xe2c32f873506ba)))) (q (q (w 0x2454020816f0316 0x45c24587870dc2 0x27aa1b7c7f101f2 0x29a436c803d0162) (w 0xff41e6883700ae 0x2844014057903a 0x1e1c0cf805706e3 0x15e1a081210082)) (q (w 0xf0a093c127106d 0x229440143738c5a 0xd741ad85b3024e 0x12e425a877900ae) (w 0xb9c40e87f10976 0x578b82 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,761166618121920564),(7,8892235968219517862033),(8,39553181639612989217880187736529055189983259934726),(10,119860593524883),(11,9335097462319832473769),(13,38387232159450953853558846),(15,14905446628856040955950),(16,7768425352015874300990411818852418),(18,124521868339641412000743429),(19,127006949040225),(20,55314591963024861254811783),(21,68915560935102388437680265),(22,127007083397273),(28,2231322579063421455341686649856038),(29,76775312770053954499526806),(32,4685909879624235917343),(33,127007083389081),(34,564561413225790614244471111833),(37,139100301295668),(39,77077581330115492394115222),(43,12656059425028044909812010294774472567932702525702936212283445),(44,4016352904779426658705620790739079),(57,178283314408939000453610389508),(64,70124486732194071404748933),(65,32644834507279763644121108),(73,66497856775238581375606917),(75,3579060207452061868061),(76,108313439240333),(77,3579064714897765146646),(80,7416419872882147139734),(81,287228687991249154967444029448),(82,2064609),(86,4685864848025740304415),(88,16322454054790491575328774),(89,5152328797761643523430703074508974),(90,344404972012461013918664546596960299360406),(92,15975105562108967944211),(97,100067639189659),(99,2352920464969264934159934936088608),(102,626473526762809309505936179350),(103,76473118411300978417762452),(106,693273020434118520414937350149),(109,221503179748899274914430253670477879878238814957780996),(110,76473118411300978417803400),(113,163423802254450953630540414980),(134,163424406791147737239764647940),(135,26599578057755431490756628),(145,129661205300310153617416213),(146,1108009767241474203),(147,33249297426095927357792329),(152,10552235702191114149910),(156,9298023808193998979227),(158,1589827299820888137),(160,65289410566464070132859025),(165,250090486812728295611871428613),(166,8892159402078050222216),(172,905316444572688532),(173,945824577910286286125187735596),(176,92363339276341),(177,1108013066178961561),(179,549711874266461908909560070291),(183,29319845722928920370864150),(184,11602029736067659144198500026230551776252133539846),(187,628941247145531512119742349454),(188,5152281742740121736583994464714894),(190,67102172214685994126139542),(193,16980410468),(194,72846340749790159054110855),(198,115460976102903054676738145),(200,12756621783171698640251634654697225581115089699339279690031128),(203,26598766387497142648471569),(209,725166961448943632),(211,725163659088871452),(214,626467786025566776830234755204),(216,231981141728482844655400983932343267865469223761395716),(217,520002970203373528735577062579647145115654),(218,9335137994716478775460),(219,224307217989731),(222,101167217795220),(230,762606126775098141238918266925),(231,781921146781510488690446260360189442255862793793832681128328326971398),(233,10773348923201055662084),(241,71335183677961894102401192),(242,1026915284316102788),(245,2150190453584585897409895756611588),(248,59488956659663841742907523725196075044),(251,1135017066924613713),(252,11953940561512800755716),(253,9334881263145278742681),(254,16913342633),(255,42041825411449214021550671344788807833),(261,626453277144609765429198618758),(262,1035923583082487942),(263,70126110225837436143992964),(266,2064577),(273,121509458256004),(275,626466878297995236099029745817),(276,31133566511758589951508521),(277,16980508798),(284,1080990362929848399),(286,1135000025098764425),(288,103668635911126749116792840),(290,2064510),(291,102266259734690),(293,125907236102307),(294,762606126775057607192802918405),(295,287233524580115474450269896712),(296,4021795574921199894565),(297,60487095108635072209482983411508650004),(299,16913408064),(304,252563344724350999821138575364),(308,8377615649882013826238601996124204),(310,4280081524298155819028),(311,13208337187768711503919),(315,2072702),(317,42207857218949957472717436195311771780),(318,9076626847213997645974),(319,8560320698774136848533),(321,1585320401054572576),(324,74659729681887830950191268),(326,56494542827987555073916949950638374916),(329,262470492369504218070599090194),(330,26599578017222485155717140),(332,16980181064),(333,38387674912839416154644535),(334,16980377696),(335,8892371076208741654664),(340,2072672),(343,1134994527540666500),(348,55617266207346879662104724),(352,287233524432473962368288849928),(354,2474711493702668054280732106203156),(355,262470492037476332790507159556),(357,11363464596172608667668),(361,122105418783589787157012521),(362,118760746180777),(365,1589826199973724233),(366,475423987851778363261177987097),(370,8560118005452541853733),(372,1134991228871409694),(375,93696436785893249061896214),(381,257518127749452888006207799303),(382,623969535616725242279908024340),(383,594269253052163102043930288201),(384,855785096552431766),(388,2892073),(393,1387141674270367769),(396,864791195288018969),(399,2072640),(401,272378244514564321168350371862),(402,846777347407683748),(403,1139511323186667673),(405,2064448),(406,138550881624088),(409,623990696688986379089479933980),(410,1135006622436991110),(414,596757225082677118384892911785),(417,210015244230715),(419,15237533076321028497463),(421,169880385167382),(425,8523427196331925774470),(426,1785012995462407642489164067422228),(431,11363487114170745634845),(432,32038784983802034472189980),(433,6752283043033209102486),(434,851279847053607069),(436,1139514621251829917),(437,5111702065834015653545581921583238),(438,2778947636548295930103025061380128),(439,343035035050292116759549957990326179733557),(440,76169115798737071346204744),(441,609126650177158998776142250116),(444,7416352313389977116820),(449,122105418783589787358388268),(455,210015244214303),(459,262470492037462823644113813510),(460,860288145685758111),(461,1148522920622260386),(465,1842008532686258180),(476,1148555905367113890),(479,104465887043719),(480,108312969494662),(481,896305396087570564),(490,2150187984958800258232302042628102),(491,8892375604550803497161),(495,112163609419908),(501,144294679032498808326202026140991415001134),(504,1765480330611507246),(508,113263121064070),(509,126457663250566),(511,812120101421584155593287475268),(518,762606126775057607192803090452),(519,855784546461016217),(522,257520848017082022251635179528),(523,7221300422609028972431230869250068),(530,70126110225834137407783044),(534,15053020595190753755202),(536,923326993851793540),(538,932334193106534532),(542,15436906723),(545,247610980104290664207699984388),(546,881516070945971054201803571277),(559,945894393560854487196821405758),(561,1144019871287582878),(569,628946084029451144145503854742),(574,14631461010),(580,314463369556566868203485454358),(582,725163654659670032),(588,4685909891719199383577),(592,1108009216881655977),(593,127557845835929),(594,127008962560166),(598,3449113),(610,86871620378757),(623,900800198816596040),(630,1049447026616762533),(640,108202919607636519910301769),(641,63475357754257671850197139),(643,38386641791570354645688342),(644,103366375415941),(647,1071984270166769830),(649,1031423831812808851),(662,628942455813065196065067876502),(665,57732960210173972947656861),(680,5111761501465225093715592209531016),(681,1139542110049312935),(682,21103604058719614459712162575398731784),(683,1144052860663316666),(684,28318010464897041616727438137292993056726893772804),(686,1540287703315832905),(691,1080994217999302828),(692,1135039063399170220),(696,1648378493358686254),(698,9408924972660920205478),(703,8744747577974843482260),(704,1144046262788145326),(712,188022327025686),(715,4685999949967247466534),(719,462801633332184017381191570540257448730630),(720,115461676867485037076070527),(722,569516195697485668369336287366),(729,314470321470415540720478142508),(737,584377824689863841435209760933),(741,1531279404549349396),(746,1643850149081956356),(752,104465887043734),(754,4280059004650684334100),(772,35062427833539146046218260),(780,70126110225834137407889544),(781,1108011416911683768),(782,1769950938648330244),(784,257522661627172376928000983062),(785,15384809751750262292499),(786,1823994134176776196),(787,7748447747163028619411),(789,26599578017209840302211092),(790,9076694401758298259591),(791,38386641791570354645688345),(792,255042247670882120859340054550),(793,4280081524847911632916),(794,3547445),(795,732891031327367257607480066056),(796,77075810226505036154028182),(797,3350793),(798,3318029),(799,7010587001310781128854),(801,1135034663942955062),(802,262470492148165809933201719312),(804,8449433044008532385925),(807,3186971),(808,3547417),(809,29319698144468883111936022),(813,3383583),(814,250090184765727309246931116054),(815,3547423),(817,7969822190145161552008),(824,3481897),(825,814595073920202355750822264840),(826,3547433),(827,14499618272979467206722),(828,846849518089030855946888871942),(829,1783483730447679532),(830,14942340130748496445506),(831,1819512527466643500),(832,1842030525603495980),(833,93695551328666912121331753),(835,3416373),(839,108202919607636520111628361),(841,255945840906571224630359669324794705360240717519290374),(844,3547447),(851,3547457),(855,55616823422432118175875205),(857,1144046262788087982),(858,609122116668432939773768941716),(859,2892105),(861,3514697),(862,15385134060406556778549),(863,1540279456911253523),(864,8781695141208258961583),(865,138548264091780),(867,131951194325124),(868,200118431744049),(869,70124486763723117422649479),(871,63475173286816934754680979),(873,3514709),(875,9076874545743393079471),(877,38387453349228756796309536),(879,3579064714900315578397),(881,2150175606465433819537749336842244),(882,80273342496854),(885,63473212927219888730776961222961381420),(886,3514721),(887,1531279404817907785),(891,3416421),(892,3481957),(894,7969822193993922060423),(895,65289410679057909577621637),(896,3481959),(898,1008886589873487968),(902,98967322140813),(904,126457663250583),(905,8523251547150365327510),(906,9297983256004196859958),(908,127008962707640),(910,1134992872366907445),(911,93694961046367352297766943),(912,8560329705973257527462),(915,12654745688531666354198),(917,3137857),(918,5111763976437244051550882002862228),(926,7010591510957722378375),(945,106393736979086898123776030),(947,16980017204),(948,1474612),(950,77075810226508334890238102),(957,628947895684105556716598509716),(958,711649014467035166),(960,9334881264245931221140),(968,1751936540138848260),(970,126034796807881184953172045),(971,1842008535035191302),(973,107598678058756990325825572),(976,138548934877277),(985,8523224525002509770911),(991,75564874335441879278280861),(993,38387896174683061754257430),(996,107598235332395619991330857),(1002,131954817949767),(1006,85772108734599),(1010,824258248953725061),(1012,812120101089538250969568321543),(1013,1878064822194044948),(1015,254448167103716382031002808170874315576725133909630997),(1017,4685909893919766200352),(1018,12544308441011691651140),(1019,96717644530288698027540505),(1031,55616823417928518548480145),(1045,7261870192367526602089158662348838),(1047,314467903065360475153358053417),(1051,1540287703919812681),(1052,1540287703315832911),(1053,240186966941126566138798571528),(1054,9076653869361651949718),(1055,131953476173845),(1057,105015844151461),(1058,9076843046387410083975),(1061,3383639),(1063,3383607),(1064,7564052382712138514580),(1065,1585320401255989280),(1066,1071984270166614182),(1067,84628017358724685541613588),(1068,9408979012556504359090),(1069,26296830080506913058365471),(1070,12544308438262644023316),(1072,3383679),(1073,38386641791568705378246678),(1074,38386641791568705378246687),(1075,1080963976730959895),(1077,65289115531152180200521864),(1078,119303454654488),(1079,31133566534279337874219081),(1080,4280081524847844835348),(1081,732891939054790170753278222344),(1082,1032256),(1083,3579064714900986396694),(1084,38387896273767752926953504),(1085,38387453493358240134053920),(1086,1544798449768628244),(1088,9408668240540568117398),(1089,3416405),(1091,12654903334312048459808),(1092,7564052382712339865754),(1094,240186966941167115030468362272),(1095,8449437547608159715461),(1097,1720444884831707191),(1098,26598877040946585889177620),(1099,2629943),(1101,1112492474403037332),(1102,67101249760377172994998414),(1104,262470492037476332793191841836),(1105,846777897163399315),(1106,135253420482713),(1109,107598678058756990325563397),(1110,17613609726801645310645872814238875652),(1111,2793781),(1112,103065206019002957306298388),(1113,287228687991249170362485997588),(1114,26598877081480082248466452),(1115,8523251547150365401238),(1116,287233524912201908171026235412),(1117,828761849185280148),(1118,15089828501747556081668),(1119,1080943079768596521),(1121,1012737715110149287602983182342),(1123,3383655),(1124,210015244476478),(1125,8153983351468616581140),(1126,1387138925356941337),(1128,1031427681043259561),(1129,14905541226988472623148),(1130,16980033590),(1131,65289410679057909309161617),(1132,101708449873944),(1133,93696436785893249061896230),(1134,9076816013242291151026),(1135,65288783422205409042309253),(1136,2109531549725297279084583350173704),(1137,1878064822462644292),(1138,119989097627488584571437060),(1139,96717644530288698027483153),(1140,3449175),(1141,225),(1142,38387896174683062090080311),(1143,96718751479049957943935007),(1144,257520847869472037016447483912),(1146,8449437548707872874653),(1147,76171182117838041390874820),(1148,210015244132399),(1149,1139514621721690274),(1151,13208332683068834390054),(1152,93091568025198314727579684),(1154,16979787800),(1155,1245208),(1156,11437260579666835972134),(1157,11437553318590417379366),(1159,4021795574921199894572),(1160,5152341163862081262357426180636820),(1161,9224412492627606724791),(1162,3514711),(1163,2810167),(1164,247610980067397176060280905734),(1165,9224480046619869487251),(1166,732891939054749636707565772838),(1168,9334881264245931221125),(1169,14093884465204995448865),(1170,1531277205525930013),(1171,3579082729849721765920),(1172,1071984270166999137),(1173,1535780805422022688),(1174,188022327418902),(1175,2352920464969264934159934936055828),(1177,65288783485255803959713940),(1178,26599578017222486363783190),(1179,217903743633599948705191215126),(1180,188022998622278),(1181,1787965337157812228),(1182,1135007172259405847),(1183,4503148070659668846165739286274198),(1184,138553767559237),(1185,9298064320797154025604),(1186,846777897297813668),(1187,125355601207437),(1188,13208337187768711176199),(1189,76169743042074924440166532),(1191,100617461989524),(1192,1080989261941514281),(1193,14610298737421724516418),(1194,84628054252205136379322373),(1196,2089212),(1197,255),(1198,17047724158),(1199,126),(1200,107598678076773038438522948),(1201,131951864520725),(1202,4021809092317285990449),(1203,25636626539),(1205,945892580172179104599290535968),(1206,3481929),(1207,103366375415972),(1209,9335097462319832473764),(1210,210015244238899),(1212,1265575272871657492),(1213,12544308441011490234436),(1214,14905446628855839596585),(1215,13134604256868827963460),(1217,96718751334932021088870425),(1218,74357830281905344559374511),(1219,257520847869472037016313266184),(1220,102767992528881949518528532),(1221,130869466852464702311833605),(1222,76473265944715673285705885),(1223,70124486763719268796407943),(1224,881448370657337264747552546852),(1226,8412562074958963245224),(1228,170982581846078),(1229,210022760964158),(1231,131956026753228),(1232,9335178522162772680869),(1233,38387453493345594139607071),(1234,93695551342177711003418671),(1235,93695551301644764265496583),(1238,14631461015),(1240,12618036865563303157782),(1242,609131788111892360949530787975),(1243,3579082729849721454614),(1244,31133418937806550970474528),(1245,227055057428502),(1246,1860043277463117897),(1247,7969822189595405721735),(1248,4280081524847844524052),(1249,11437373169657520111635),(1250,68915560935102388437680260),(1251,8892375604550803300525),(1252,1878056576125435977),(1253,12986944725439260139551),(1254,1126026915805282482),(1255,824256600089026713),(1256,16979918888),(1257,1062977070912282788),(1258,55616491367525793297211525),(1259,129757876101316),(1260,1376296),(1261,1040457421293019271),(1262,15237474531176885067814),(1263,38387896215218208723419168),(1264,130857387728993),(1266,74357498236005667501957255),(1267,3800484191129942917140),(1268,12617969311017995788313),(1269,1878049427688955924),(1270,127008961847393),(1271,1585320400987365405),(1272,74357719601440902302261449),(1274,93089686439286747905204244),(1275,70126147164355531113824388),(1276,846776247694598292),(1277,302092432050233696536049893396),(1278,55616823417926319323906193),(1279,123315119627687931564097602),(1281,67),(1282,130870905739043096184111142),(1283,1080982670107025508),(1284,4624924240484863793642370216673428),(1285,1540279456911466575),(1286,70125667467947571225632921),(1287,1010274529158593919472804315198),(1288,125907571761305),(1289,15053020599040051101762),(1291,9297848146915528572982),(1292,846777347407683732),(1297,1080973868241920017),(1300,12986944725439193079840),(1302,7010591510957722427527),(1303,188022998622230),(1304,29319661111355402006872086),(1306,100617461874751),(1309,824258248953766021),(1311,693273020434064477219409002513),(1312,235851754430534),(1313,9335097462319832539309),(1314,1108013065172328601),(1319,127557845835945),(1320,75564874335441879613825181),(1321,1391676062706630676),(1323,1085493417432424617),(1324,107598678076773038438522916),(1325,6678405983748827086872),(1326,462803294846874051165638541636100983767046),(1329,619027450555899340452879679642),(1331,31435318328790635877269512),(1332,31435871735624143573909512),(1336,1008892088639291413),(1337,12987588777570510495809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1463903,get4 s1463903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1463903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdee2dd80df0c11 0x32430c83e310e1 0x200c253808f028a 0xec412805710de) (w 0x185c41a854106de 0x204c1d3800b0b76 0xd0440e879d014a 0xe56298804e80af)) (q (w 0x23c202bc95b00ad 0x1d0c02d83e5033a 0x27f409f8a1303ee 0x1fc400580c90f2e) (w 0x283c49c439f87fa 0x74439a884b0746 0x121445a86d30d9a 0x1fc42dd84b9073e))) (q (q (w 0x42c08280f9070e 0x1de40cf830f0a0e 0xed61e6800b06f6 0x132c138846f0dd5) (w 0x7342fa88c907fe 0x21844b686e911b6 0x1b4444186990c6a 0xed437786d50d9a)) (q (w 0xc3c3f885bb079a 0xdc41c3800b055a 0x3e449e8779033e 0x204c41a850706f6) (w 0xc3c1a0881d014a 0x15e00580570f9a 0xc3c49288af06bd 0x256c02b435f855a)))) (q (q (q (w 0xdc607c862a80af 0x66c00580d9063a 0x29440980570ebe 0xf3443e8836876b) (w 0x220c4258692876f 0x16c097864d0c96 0x9b410884b9039e 0xc7431580ff0b76)) (q (w 0x18cc0cd800b01b2 0x20941db8803039f 0x16ec30b803b0a82 0x20743f8879d074e) (w 0x1d7c0cd800b01b2 0xb9c052881300ae 0xed64ad83b5065e 0xc741da82950f99))) (q (q (w 0x1d7c0cd800b01b2 0x15e052881300ae 0x1aba19ec33d06c5 0x10c447b43b5833e) (w 0x45608a81110782 0x55c0a9847d1399 0x30e0cf817b0186 0x288c0ce836d027d)) (q (w 0x5ee3bb8741033e 0x29a21b6c36f12bd 0x75c1e4823300b6 0x16ca150c2a114ae) (w 0x1041c7828306ba 0xdbe46485f50316 0x18fc1b1837d0f0e 0x245437387350542))))) (q (q (q (q (w 0x185c41a84871096 0x1e74409853b074e 0x256c1f3832f0fe2 0xea150ca111006) (w 0xdb41508825009e 0x204c02b853b0016 0x13e197879d014a 0x46e08d811d0d85)) (q (w 0xbf2150c0d906e1 0x1e741d38617067a 0xcf629d8a4f065e 0xafc27983d90d85) (w 0xe844408a2d0b62 0xbf43ce863903ae 0xc740cd82a1067a 0x13c3af84a901b2))) (q (q (w 0x14ec005832f149e 0x13e052881300ae 0x8bc38f81dd05d1 0x24dc37081e70d32) (w 0x8be07c83e71362 0x1e1c150c38510b5 0x13742a881dd022a 0x200c09b822f104a)) (q (w 0x16f430288a50b9a 0x14ec07c8507106a 0xd04156830f0f3a 0xe5c5098480822b) (w 0xd6c4d288c90d02 0x1a64441873506ba 0x1b8436c89150022 0x24e400d81050216)))) (q (q (q (w 0x16ec10883870912 0xf9c00582ad061e 0xe7c02d82fa8023 0x67c064847f027e) (w 0x8be005835f0ef2 0x1faa150c30f0541 0x17d44eb872f0792 0x257c41883870b0a)) (q (w 0x30a174c9e10ad6 0x30e2fe85f90bfe 0x8bc1e488e30e5d 0xe1c17489d70bea) (w 0x30c30b88350b0a 0x16ec16189e10ad6 0xd041af8779074e 0xa843c38057022a))) (q (q (w 0x294409804f0f9a 0x444af40c38016 0x1fc427080c3104a 0x294409804f0f9a) (w 0x24f428340c380ae 0x51c2de819f106a 0x200c253808f114a 0x15c1a081150186)) (q (w 0x1f341af8779061e 0x2c0528813009e 0x3640cd829480af 0x1f3418780570ebe) (w 0x2940058813009e 0x13c2488812809f 0x13e10a87e1014a 0x249425d818f1255)))))) (q (q (q (q (q (w 0x30e33c84ca80af 0x456089811909bd 0x2c06c85bb039d 0xfb4163418f8336) (w 0x16642f941cf87de 0x218433281b2845f 0xf3c342861d109e 0xab42dd88b505a2)) (q (w 0x1baa163c387061e 0x5d42fa845504ea 0x1b8448a865f0e6a 0x21dc0b7848b087e) (w 0x5d61c5818b0fe6 0x17ac05a85a9002d 0xa340118484816b 0x16ec343888305a2))) (q (q (w 0x53c32786608047 0xd741ad81d3096a 0x120c00081050c46 0x220c01182cf05a2) (w 0xc3c15685bb0d0e 0xf4c0a5400186be 0x24e425c8a0e8297 0x220c48a87370902)) (q (w 0x74e34886970d32 0x9a2174c7270915 0x73406184d903e6 0x18d442586e905da) (w 0x1b5436688830d32 0x13fc0d940c3855a 0x212c43089390bea 0x1b9c34c890b0367)))) (q (q (q (w 0x19940d941f38de2 0x74434c861d1216 0x121445a86d50d9a 0x41408583870b76) (w 0x30c24141b38a0e 0x166c16281708187 0x189446941718b3a 0x120c1e986e283a3)) (q (w 0x1b8c2674269890a 0x220c31a86e9049a 0x3642dd82690daa 0x24e2162c19b063a) (w 0xfbc49b42fb9452 0xc3c17741f583ea 0xd740ba42ef855a 0x196c0b941758082))) (q (q (w 0xe0a0a8c1510d3e 0x25b41ff417386fe 0x12140b886d1058a 0x18ac07f85bb079a) (w 0x5c606c831d0336 0x220c4f58a5d0595 0xc4a162c5bb0d0e 0xba41d486e10c6a)) (q (w 0xc7406c82950b22 0x13a17ec101055a 0x11c420943138552 0x208c3a0805b07ce) (w 0xec4fe813f1002 0x1e1408b819f06f2 0x1d743cc87cb0eee 0x1d741a08175067b))))) (q (q (q (q (w 0xc4c027860b0c06 0x2c06f80c91406 0x1f7c24586dd12da 0xd7e027860b0c1e) (w 0xa0c1ae85b308bd 0x1041c58853071e 0x1b9c39a833d0316 0x212c48a896d0e02)) (q (w 0x22943ea84870dba 0xd0401d85c11046 0x280c3ae87990f96 0xee197803a86db) (w 0x13c305860306d9 0x2c06f80c90626 0x183c3ef835f01f2 0x263a1afc04f0c16))) (q (q (w 0x3941b186c703ae 0xcf43c2813301d6 0x206c29d8a4f02ea 0x17044528801079a) (w 0x1e643e587770682 0x13c30586030eba 0xc4c2f284bb1406 0x220c24286dd12da)) (q (w 0x2c2dd848b0db2 0x182c30787df06be 0x210c4c74133809e 0xc1c29d82bd0d96) (w 0xedc39e82011036 0x229441186c71002 0x170401d80eb01ca 0x1f2c3bb836d0682)))) (q (q (q (w 0xdec2dd875d0f32 0x13c30586030016 0x4cc07c835f0626 0x13c305860f0fbe) (w 0xbbc3ef413392be 0x183c24586e10d32 0x2c099804f0c16 0x23c43f9829285df)) (q (w 0x16c0ce8471130e 0x280c4fe813f0e82 0x2844008387020a 0x4cc1738867033e) (w 0x2c189837b0eee 0x182c1a082ef01f2 0x814172433d809e 0xb1e1088823058e))) (q (q (w 0x172416383b70021 0x3943638079028e 0x284400833d0192 0x219c3bb819f076a) (w 0x280c027860b0b76 0x41408580f905ce 0xc4c1bd813305de 0x266a008c3410016)) (q (w 0x1d5c01189e10e5e 0x443ae40799406 0x183c3ef804f0c16 0x464af804f0c16) (w 0xff40b884a9140d 0x1fb409083130c1a 0x2c00882fd0f96 0x2d2099c04f0c16))))))) (q (q (q (q (q (q (w 0x63c40d85631196 0xddc09988010a8a 0xcbc01d83631046 0x1e643e587770f0a) (w 0x182c30185bb0fda 0x43c17e8057009e 0x66c18e862b01f2 0x2c00880d90626)) (q (w 0x183c30587df12be 0xe8c0db4011809e 0x20442508800809f 0x15e197860b0b82) (w 0x2d618783cd0365 0x1ab450980c30859 0x18741d1893b07a2 0xe1c2dd814b0366))) (q (q (w 0xc3c28381050216 0x860108a0e8187 0x4ce0dc81b50f31 0x7d20a3c1c70ab1) (w 0xf3445941718216 0x51a0c7c5bb0392 0x1b543668699068e 0x22c424141478622)) (q (w 0x71c0278146836b 0x1b5431a82cf05a2 0x1dd2027c311055a 0x8820a3c76f005a) (w 0x119c0bc41b78612 0x12920bcc57d08ca 0xa04142828702ee 0xb6c26541f58b02)))) (q (q (q (w 0xb1e2d786ce8443 0x7d216dc39310c9 0xf04277417982f2 0x24fc0a9856312e6) (w 0x15f42338465113a 0x7d608b84dd0a4a 0x16041fc82810949 0xe7435941f583ea)) (q (w 0x7d410489db0602 0x61c31541f5822e 0x1bdc129418781fa 0x66451f42538d0e) (w 0x63c2ce88b88333 0x1944109812a831f 0xd2c49a86e1119a 0x36408082ad0916))) (q (q (w 0x906120848a8257 0x16ec0e483cd031d 0xa061dd8396831f 0x53a172c39305d1) (w 0x1aac16783450c9e 0xa340fc82b10172 0x19402e8883090a 0x12d437086d900de)) (q (w 0x122c120834b0972 0x3640c385bb0bca 0x20641e680828173 0x53e2dd86bc8107) (w 0x9320c3c7bf048d 0x7e62dd80e114a6 0xb920bbc28702ed 0x7b449a41098212))))) (q (q (q (q (w 0xab4084424d8216 0x10a42158020850f 0x86070879704c2 0xb961ec81e109e5) (w 0x1a54338870103e1 0x61a174c2ad0392 0x61e2e3830b040e 0x215412381770a21)) (q (w 0x63a0bbc2bd05ea 0x6b4125418f8a3a 0x240dc81bf0f26 0x16a400b80cc8013) (w 0x6b65078486819b 0x19fa0c3c399030d 0xb340e681e90686 0x1a6431a87351216))) (q (q (w 0x8424386e1122a 0x16dc0fc8625036a 0xab412683870392 0x8618d8507020a) (w 0x259c5018a2904d1 0x218436986ed090e 0x18ac342868b1096 0x16dc0e480d90596)) (q (w 0x5420dcc31b0336 0x195c4d188ef04ea 0x1894001897d0cfe 0xd741ad87f3020e) (w 0xe2c020818b02ea 0x344070837b0636 0x212c43081ac8007 0x52c16883a30d0a)))) (q (q (q (w 0x218c08282ad0b76 0x15dc4f8414b870e 0x6b6528824682a3 0x16ec06c819b0c65) (w 0xe1c174868283f3 0x9d628c8a588497 0x9d2177c72b12e9 0x1a2425a86f9121e)) (q (w 0x36c15882d1036a 0xf4c18d835d06b6 0x16ec0e488b907a2 0xe206dc51909b2) (w 0x16cc0f5862512fa 0xd741ad80ff01f6 0x66c0dc862b04da 0x22e41e883d30636))) (q (q (w 0x146426c85bb0392 0x120c25a890e8073 0x1a1c44186f7082e 0x20e402480db0cda) (w 0x22e41e8831b090e 0x146426c85bb0392 0x1e4206dc31f06ba 0xb4438589490562)) (q (w 0x1b7431a82530e02 0x14640e486e10db2 0x67403841eb89b2 0x259431d88730766) (w 0x9d42e88a13121e 0x1be435089fb036a 0x1a2434382b10ce2 0x12402082cb021a)))))) (q (q (q (q (q (w 0x7ac243883901b6 0x22e41e883d30636 0x146426c85bb0392 0x243a01cc31f0072) (w 0x105c1ad85b30646 0x18d437b82cb13ea 0x179437086d9096a 0x22e41e880390916)) (q (w 0x72418f831b0b76 0x13c201cc4d90a32 0x17aa038c1e304aa 0x16ca06dc5d90982) (w 0x7ae2f985ef0702 0x16642e985b30a01 0x1c0439a89f503d6 0x245425c84b50c6a))) (q (q (w 0x7ae43886e10dba 0x20ba129c1e70c6d 0x79c287427587ce 0x17d41f188db0ad6) (w 0x212c430848712ea 0xe1c36a86cd0d32 0x176c4c282468563 0x1fa42cf42f58b52)) (q (w 0x147435d86d307fe 0xf942b84301879a 0xc4e29189d28613 0x1b3443089230c65) (w 0x18d416581b50906 0x6d62dd84830daa 0x194444189550519 0x632146c7370e5e)))) (q (q (q (w 0x1a820c6c5a90b9e 0x1b8a165c3b3058a 0x3d44cf8019089e 0x9940b480bd02ae) (w 0x12cc09085670afe 0x1c4a05ec7ed1052 0x159405e40f58732 0x220c2278268817b)) (q (w 0x634494872f0b02 0x8ec05e85eb0b52 0x1fb4414881b0966 0xe642d88176817b) (w 0x81c4c640f581ea 0x3d40c3830b0bc6 0x180c30680bd0732 0x1e642df80f90966))) (q (q (w 0x228423684d0817b 0x65c32883890de2 0x2f40d087410332 0x6e41ac835d06b6) (w 0x20a43f687850f96 0x18ac17e810f1036 0x12e42dd819b04da 0x2f6297831f03f2)) (q (w 0x20a43f680391045 0xc7c17e80399036 0x3d405e880081eb 0xab4126814a817b) (w 0x3d60e481b50972 0x3d43e580430071 0x200440d88290eba 0x204405e8a03063e))))) (q (q (q (q (w 0x183418f816112be 0xc7c1bd87768073 0x183430580391022 0x11b400f888c8073) (w 0x1d0445f81e9033a 0x74c0a08a131216 0x11fc07c87970c4a 0x841c38507049a)) (q (w 0x13dc02187cb055a 0x34407080c90b76 0xc3c28801094e 0x8618f88291406) (w 0x92c3e583311265 0x1e140cf80211046 0x20fc3bb8003094e 0xc7c40088291022))) (q (q (w 0x280c06f80c90c1a 0x182c01c895f1036 0x182c3d5831f02c2 0xeec4f586a08043) (w 0x3fc07d82cb0766 0xe640d6403986aa 0x234a05ec5eb0ac6 0x17bc2f982390cfa)) (q (w 0x66c1468967031a 0x8c34840f58b9e 0x5de4aa81d082af 0x61e07f805d0481) (w 0x8c378859b12d5 0x18944aa864d0ca2 0x2f413386eb003e 0x1e641ac835d01ea)))) (q (q (q (w 0x7e425c84b31052 0x16ec270819b051a 0x19340bb83ac81eb 0xe416282910d42) (w 0x9b43c280fb01ea 0x66c08781870172 0x13842dd8a110eba 0x1ddc41485391406)) (q (w 0x208a01cc31f06f6 0x1cbc34185f513da 0x93408280230d22 0x1f2c15683870a0e) (w 0x280c270831f0072 0x3d60bc89e08073 0x1eac18f81610071 0xe630688111002))) (q (q (w 0x208c47388970d05 0x3e40a080f50e82 0x1f2c0cf83870a0e 0xc50884a70f0a) (w 0x1eac414883f0eee 0x17b40b083a71002 0xc7c50180df0192 0x183440880390c1a)) (q (w 0x86305802112be 0x21e201cc05d0259 0x1ee202ec6330b26 0x192a010c60b0042) (w 0x20ea096c823137a 0x20da0bbc19b00de 0xa843c24179922e 0x2814370418d8f96)))))))) (q (q (q (q (q (q (q (w 0x1f2c2ae82ad03de 0x169428141999046 0x5ec03f80750d8e 0x25b409f87ef08fe) (w 0xcc408b819f1106 0x6643c286d90dba 0xc28d83e7106e 0x20a440888230eee)) (q (w 0x5842dd83fd0f32 0x1fe50180df0192 0x11ac07d839712f1 0x2e40c3826d025e) (w 0x16ec037819b02ee 0x7d205cc18f06f6 0x141a0bdc331033e 0x5ec07a87cb01f2))) (q (q (w 0x1e6418f83a7033e 0x920bdc81113c2 0x24403481c7079e 0x12e4430863d0c4a) (w 0xa5c14585f50cfe 0x40c1ae835b0c66 0x5d44d1838b020e 0x5ec3c280410316)) (q (w 0x16ec1fe89e10ad6 0x63c40d837b0eee 0x1fb440880b90eba 0x1572012c31f1052) (w 0x208c28d83e703d6 0x1fb42dd831f004a 0x1adc4b540259022 0x17cc0ad83a907fe)))) (q (q (q (w 0x16742cc81cd059a 0x1cd434586fb09d2 0x206c0e483cd0602 0x1e1427b817b12a2) (w 0x9441f800300fe 0x1fb4408837b0eee 0x5842dd83fd1052 0x257c301860d063e)) (q (w 0x182c01087b90f56 0x860e182cc8007 0x24ba012c0eb0125 0x12c423e407f85de) (w 0x244c1ab8091818a 0xadc3244093857a 0x31618d89f48173 0x4ca050c3410141))) (q (q (w 0x14ac0a84133837e 0x56e1dd844282a3 0xffa0c7c51d0f91 0x280c0864199892e) (w 0x38e50180e2821b 0x24620d6c3bd04c1 0x16dc45541b5877a 0x2c606c80b08373)) (q (w 0x89a0dfc32f0729 0x6f415c41cd866e 0x74e0de86b483a3 0xa520f5c18b10ed) (w 0xef41ea41f5892a 0x8e61de8292844f 0x73a125c4910c11 0xc4417441cf877a))))) (q (q (q (q (w 0x99e0de891084c3 0x22e2146c4950c55 0x16b42d042938b6e 0xa862db8444852b) (w 0xa6a15cc4910a0d 0x7240f8429b871a 0xaf618a855483e3 0x228a165c3bd141d)) (q (w 0x145c34742e986ea 0xc06188868285df 0x8a201fc03f0369 0x3940b341b5879a) (w 0x8a6248826c82cf 0xb2a0f8c31103e1 0xda405e426d92ce 0xb619d802c817b))) (q (q (w 0xb04366821313b9 0x84e2db85cb13ce 0xb061ba80ed1135 0x24e426884510359) (w 0x194447486ed12aa 0x6b639b87310e6a 0x278425989a11329 0x17cc2b585930c66)) (q (w 0x25140d685f5052a 0xc1c1be81bb11f6 0x3e407d827d116e 0xc840cd8187051a) (w 0x13dc15b85c10652 0x47423142cb863e 0x296c10483bf060e 0x1d141ba8781132a)))) (q (q (q (w 0xe9c3ab85b70496 0xadc2e083290bda 0xcde2db824a823b 0x10c19387fb028e) (w 0x51e27b8329023a 0x176c48980bf0869 0x82c2a982470a12 0x16044ed84a50376)) (q (w 0x278452186d70d66 0xb2c0a3852509ba 0xadc2e085ed063e 0x257c15483290c16) (w 0x2ac39f41478006 0xa0c26881cf08d2 0x23a437689551272 0x1cc439a81ad0ca2))) (q (q (w 0x11f42da82950e6e 0x251c12a825f01b6 0x134190843d132a 0x17841be87f300a2) (w 0x6ec47d89450336 0x99c090800d01e6 0x142f6831f074e 0x9f415b8307041a)) (q (w 0x1e12055c5c10652 0x2ac30581df0732 0xdf447d8197128a 0x9f418385e10376) (w 0x61c14680f901f6 0xca4190819b021e 0x2ae18f82b70b82 0x3ce3fd83370edd)))))) (q (q (q (q (q (w 0x16dc0c3c24b0eed 0x2414193860b1036 0x284440041ad863e 0x2ac0d6860b120a) (w 0x257c00181470552 0xc7c18a862e8157 0xb4482414791aa 0x205c19b8774835b)) (q (w 0x165c125420b901a 0x67c3be4283870e 0x5140a1808500f6 0x1ec07c886280f7) (w 0x129c07682e905b6 0xe1c18a875d0676 0xa0c3bb407b863e 0xa0e40881ef062a))) (q (q (w 0xc7c03d860d0416 0x58c160828280f7 0x208c3ae833b094e 0x182c03d85390c1a) (w 0x51c18f88d5035a 0xa64001895f0156 0x220c2e5407b93a2 0x66c097864d1036)) (q (w 0x2ae408806f0642 0xa740cd812d025d 0x17042e680ab0a4a 0xff425487cb0652) (w 0xc7c190806f0242 0x902055c60b0c1a 0xc8403780ab0202 0x1b7c3b940ab863e)))) (q (q (q (w 0xf34109412d9016 0xc9c10583e7025a 0x51e17f8810825b 0x51a08ec11d0ea9) (w 0x2ac08e8327074e 0x12a208ec81b063e 0x4742a385cd025a 0x17041fe831f12a2)) (q (w 0x12ec2b5805c823b 0x20443bb89e1032a 0x12a40d6c327025b 0x47418f83fd0e32) (w 0x65425d89b8823b 0xc9c40887771046 0x182c08e875d0417 0xc7c05582c311b2))) (q (q (w 0x476306860b0f96 0x3e415885c90285 0x1e1415c85cb033e 0xc7c05688111036) (w 0x182c3ae80ed0676 0x206a109c0ab023a 0xe9c1098147828e 0x1e12109c31f0c16)) (q (w 0x9061fe85ed02f6 0x1d740568213025a 0xc7c055811d0c16 0x84e13a8822815b) (w 0x2b41094275863e 0x183418f811d0c16 0x7040fd8146815b 0x21842f985990526))))) (q (q (q (q (w 0xc7c1d385cb0d9a 0x3e42f087ca823b 0x172c366884b0916 0xdf405683150c16) (w 0x206c1e6811d063e 0x182c05589510eba 0x47605688eb061a 0x12a418f81ad0f95)) (q (w 0xc3430583fd0e32 0xc7c056831511d6 0x82c3e5411d823a 0x182c08e875d063e) (w 0x2ac056831511d6 0x257c03d89d1063e 0x1ffc008407b8006 0x2352055c5150a8a))) (q (q (w 0x246c0b540ad865e 0x21c3638153057e 0x99411682330402 0xddc2f5825904be) (w 0x23a441c8268823b 0xa5439787311106 0x208c270843d023a 0x4762f680f908e6)) (q (w 0x47440d80cd0179 0x1e643c283630476 0x280c08785bb0156 0x7e425985c10c16) (w 0xc740cd828d01f2 0x12a44148777063e 0xdec46a860b149e 0x33618f81210156)))) (q (q (q (w 0x16a42ed8017048d 0x15c3e240bd817a 0x18343b380cd00af 0x22943ae40ad815a) (w 0x182c400860b0b82 0x293a056c8d5015a 0x1ea066c7c510da 0x12a056c95f015a)) (q (w 0x40418b82b905fa 0x10a40a5404b863e 0x280c06181b309c6 0x30e18782b90216) (w 0x242424384fd0eb1 0x434886d900f2 0x8443ad80110186 0xab40848a03070e))) (q (q (w 0xc3c15c81050216 0x1e140cf87768003 0x414c80a10c16 0x42415c837b01f2) (w 0xaa418f830f055a 0x1ec4af80ad0096 0x9ec08f40018ece 0x11cc49082e90a66)) (q (w 0x12ec3bb837511a2 0x11cc18180f9136e 0x1f2c3cc82b70406 0xce430185bf0c16) (w 0x17427c89268097 0x159c21989ac80bb 0x12cc2ed898d0b6a 0xc1c319884304f2))))))) (q (q (q (q (q (q (w 0x8041df85b70462 0x75440d843d00fa 0xba419288d10d8e 0x1e6419c892106ea) (w 0x17203cc2b70b82 0x2c03c87770976 0x12c3e588291046 0x66c090860b0586)) (q (w 0x12a4527404b863e 0x12c02b405d8f82 0x1834090827700ba 0x17043e5404b8156) (w 0x15e483860b114a 0x3cc3bd813b01b9 0x17045278327022a 0x1e343e087531476))) (q (q (w 0x183402580cd00ae 0xce418f80ab0c06 0x2042025c07b0002 0x40418f83170572) (w 0x61a02bc60d0c16 0x206c45285b70582 0x17619c860b0eba 0x23403e80870321)) (q (w 0x17406e8133039a 0x132419c80ab0c06 0x15c1548299063e 0x402582e704ee) (w 0x1534041400180f6 0x12a2025c0110a92 0x25fc00840578c1a 0x1be44f4840700bb)))) (q (q (q (w 0x28c36686d11096 0x4041e685b70b96 0x4641a94079862e 0x293c46a40838076) (w 0x4841fe80570147 0x145429d804a815b 0xb9c17e82dc8097 0xc7c02583a7015a)) (q (w 0xec07c892c815b 0x182c41187990f96 0x172c28b86cd1096 0x8ec05e40c38bda) (w 0x272c3c2811706c6 0x220c37384850812 0x21c436c884b0966 0x20c41183e70aba))) (q (q (w 0x20442dd824b0eee 0x182c02587670012 0x60c18f85ed07fa 0x30c02580a30952) (w 0x183430587cb07fa 0x4430588288107 0x2d414e40838106 0x8440418a030ece)) (q (w 0x5ec09640a3863e 0x182c40d818d1046 0xff418f8767061e 0x17d205ac2e70bda) (w 0x1a6439a890b09f6 0x204449c86e1122a 0x2d41f3860b0f72 0x28c18f8083070e))))) (q (q (q (q (w 0x3d2051c0ad120a 0x28c13b40ad891a 0x259a051c07b0002 0x15343db814f0e5e) (w 0x20c05180110a9e 0x183403d800104ee 0x173409d80568107 0x3740ed8289019e)) (q (w 0x182c3bb40578672 0x243c27581c103f6 0x19dc3878571046a 0x10142cc84cb0972) (w 0x259c44985f507ca 0xf3412584871192 0x1b4437c88610b6e 0xe1c28b88830dd2))) (q (q (w 0x1b344258a03063e 0x1e4482829d0b96 0x180c19c895d0186 0x1b4437c805d063e) (w 0x60c1e685b70b96 0x183402583fd00ae 0x603d80010106 0x1834025c4910539)) (q (w 0xa1a000c00100bb 0x1fc1d64079861e 0x1fe3c0896280f7 0x26c3a240838192) (w 0x20e06487810106 0x20c0ca819b0e89 0x18ba041c0f914e2 0x12443aa409b8632)))) (q (q (q (w 0xae441940a3892a 0xc6430587cb0202 0x2d6482831f074e 0x1d5440a809b0f89) (w 0x1e0404182668137 0x3242e083290c16 0x20e051831f074e 0xc041809b016a)) (q (w 0x4051831f074e 0x11a443b88108107 0x11f421b83fb083e 0x179c0a485b502fe) (w 0x26d407c811309da 0x99c45d82df0056 0x32400182b7129e 0x182c30784a30002))) (q (q (w 0x10c21e85c10662 0xae04184a71422 0x182c01584911021 0xaf427c86da8057) (w 0x16c045817f117e 0x208c0a28143105e 0x129c18a82b901f2 0x1f2c3d583870676)) (q (w 0x182c01680c912ba 0xc3058811063e 0x12c01580830002 0x212c3738a728057) (w 0x3e4193860b0916 0x170418f83a704ce 0x202a021c3310192 0x60405c838b0cba)))))) (q (q (q (q (q (w 0x20543b887050f06 0x46408b80430ff2 0xc9c13380f90226 0x32418f8003074e) (w 0xcc42e0802b0002 0x124c3fc40438106 0x1d402c404b8922 0x219c3a081a3013e)) (q (w 0x1054238899f0d8e 0x17ac06d84b30986 0x299c12a825f07c6 0xf3c03485ad03ca) (w 0x38c4fc89470032 0x57c1ba81fb1146 0xcec16181210192 0x51c4a8810b01f2))) (q (q (w 0xc541c38863074e 0x12c3e58801063e 0x16630587ab0c16 0x239c4f780ad0ec5) (w 0x1cdc39a86a70dda 0x9044f0856b0bea 0xb6c07c880104ea 0x1f2c1c3831510c6)) (q (w 0x1eac025831f074e 0xa744ae860b00b2 0xac02580030086 0xd82001c0010106) (w 0xeb414582910686 0xae190819b0fee 0xe30686030005 0x1bdc430822f09d1)))) (q (q (q (w 0x1f0a021c66d0cd6 0x1c04415404b81fa 0x16637086dd0d32 0xe1c2b789991349) (w 0x4305883e8107 0xa1c15c81a68117 0x37c4af87cb061e 0x22942e0860b063e)) (q (w 0x23c0a280f902b2 0x406480030682 0x182c3dc808b094e 0x27e30588010137) (w 0x3e408b81750f09 0x20443cc88230076 0xc2f68a030f96 0x182c13b831f0116))) (q (q (w 0xb1a051c60b1052 0xd8c3638017057e 0x67c01481170d5e 0xe2c1b740178682) (w 0x1b9c39a80170f0a 0x1ddc243884b122a 0x1f2c40d80091022 0x32405183e70a2e)) (q (w 0xc7c0458a030006 0x9dc00080df0136 0x42004c09f0c16 0x145400440179052) (w 0x263058003002e 0x67423881f309a1 0x27f431287410cce 0x63415c80f90216))))) (q (q (q (q (w 0xb9c50182111022 0x3843058387061e 0xc1a0831f01a2 0x2440080010192) (w 0x26c04582770c16 0x2602e860d0ece 0x3243e5807f0eb9 0x2419c80010c16)) (q (w 0x126440840298006 0xc7c305822b0eba 0x1c4421240298052 0x51402281d9041e) (w 0xb404781cd05aa 0xa6419c81bd094e 0x406480030156 0x2a000c0290012))) (q (q (w 0xb040ff402d8a2e 0xe9c0a3882303f6 0xce41fe80570c16 0x240148001063e) (w 0xb440d40298006 0x182c16180291052 0x2400083fd00ae 0x150400b40018006)) (q (w 0x183400180010a2a 0x16c4182400180ba 0x170c18940038b46 0x3ec315400989ba) (w 0xa61ad897c802f 0xeaa016c5b90819 0x3fc01c40458592 0xe440f489088073)))) (q (q (q (w 0x17604e80a880af 0x2762004c5230011 0xa9c118407f8622 0x26e33e897c8117) (w 0x2761c4828b0761 0x15c204fc2910765 0x89a051c5ef04e6 0x126243848b0092)) (q (w 0x2082054c10511c9 0xfc2055c54b05de 0xbbc47f867704e2 0x2a44d340ab8156) (w 0xdfc0b9867b0c4a 0x1b40db84d0815b 0x2d60ce829708e2 0x2e624e80d90251))) (q (q (w 0x258205ec1e91159 0xa8c05740c3879a 0xa3c32240cd88f2 0x36e29284f2819f) (w 0x2ce21784470165 0x20d206ec1bf0075 0x14d44fb40e38c0a 0x1e3c000879c81e7)) (q (w 0x42600086e481eb 0x32e06580d70c49 0x24da02ec07700b9 0x194a03bc1ef07ce) (w 0x67c0b340d788d6 0x59409c816c821f 0x36e26e80da822b 0x24ea040c2a50101))))))))) (q (q (q (q (q (q (q (q (w 0x283202fc06700be 0x16142f540678a86 0x4761c585f48233 0x1e6c061879504a1) (w 0xf2c4bd40c38dee 0x28e05185f2823f 0x4c2096c46b0995 0xe1c47341318cbe)) (q (w 0x4e614285808267 0xc6018844d07bd 0x282a0a3c32d0f59 0x2aa0a4c4d11096) (w 0xd0404540ab89ee 0x11040ad408b8112 0x27920a5c4850906 0x25ba0a7c5c707ea))) (q (q (w 0x54e0ef84f104c6 0xbdc1cd81390a19 0xadc2e3809305be 0xb7c17c862682bf) (w 0xa141854167856e 0x5ae2e382070d82 0x541fc83d702bd 0x1c8418584610692)) (q (w 0x3415b84dd0b8e 0x2fc2d5823f0026 0xb7a0afc47b0182 0x5d615b834905ee) (w 0x5462b481510029 0x13cc278844b07be 0x24c45b836705ae 0x8fc00384dd0b8e)))) (q (q (q (w 0x1e23d80c10b56 0x1c0ba815f0a19 0x1e26e85c7017e 0x1acc00a83d707f1) (w 0x34390850d08c2 0x1c2da83b90bbe 0x4c2e384dd056e 0x542006c23f0486)) (q (w 0x9fc27984f10896 0x59c05d88b705b2 0xd342ef8351001a 0x1c2da81250bb6) (w 0xadc26e85c7047e 0x81c0a98246800f 0x36003801309ba 0x1804278855f0271))) (q (q (w 0xc1c2da824705b2 0x2ec05f816b0616 0x11840038013056e 0x1374006850d0e42) (w 0x98c17140158b8e 0x1b5a049c1df09e2 0x5404982470652 0x4c003800d0a1a)) (q (w 0x1e15b84dd0b8e 0x784172827f111d 0x91c23e88dc801b 0x9fc2af843705c6) (w 0x78417284f107f2 0x88c2774013800a 0x23ec2ad82f50232 0x1541fb816b0b02))))) (q (q (q (q (w 0x53c10487210a1a 0x137452182b70b8e 0x1c8200ac0070212 0x81c360857d07f2) (w 0xb9413f82e311f6 0x137400a800503c2 0xd9c1234005856e 0xf6c04982e30ad2)) (q (w 0x4c27984f104fe 0x8241e181e105ca 0x143428586c10376 0x1c15b84dd0b8e) (w 0x24447d8a628027 0x21642eb857b0736 0xadc26e8a43000a 0xca431640058026))) (q (q (w 0x13742e382090e42 0x1400386c3056e 0x14194800c800b 0x1607a82b709ba) (w 0xadc45d876d04cd 0x162928004800f 0x362178433098d 0x22a009c1a90049)) (q (w 0xc4402b40158a82 0x1562db879a804b 0x7c202bc49b023d 0x6f43bd408b855a) (w 0x2fe2b683228127 0x35a059c44b0165 0xc5409940c187ca 0x1e0de800681af)))) (q (q (q (w 0x48a067c237019d 0x127c0bb40f58922 0x33e06783ea8213 0x4663af80d90f75) (w 0x1c3408a825b02d9 0x27fc38b80a2822b 0x47e10783fa8147 0x146c1f380590ab9)) (q (w 0x15202cc49303de 0x23d43ee40558dee 0x1e1c10681d30732 0x3f441e827d060e) (w 0xadc3af879d01f2 0xca40034123800a 0x4962e080c90232 0x4ce44a859d0525))) (q (q (w 0xeaa035c06b0e85 0x19f4375801f0522 0x17d400d88c90ade 0x103c3c341398636) (w 0x20e20a7c37d0716 0x17d4067873111d2 0x145c2d986db10f6 0x20b4008803b104a)) (q (w 0x124441a879d0fe2 0x35201dc0a51026 0x16dc03283d312f2 0x1944378814881ab) (w 0x1bc417d41518c96 0xb43dd41538dc2 0x740a580730bc2 0x166c2c9837d090a)))))) (q (q (q (q (q (w 0x245439a896b0bea 0x11b423586cd1272 0x13440a4845108a6 0x1ce0a986350fe2) (w 0x3743dd840d0f59 0x164c242803f0bc2 0x21ec2f7837d0b36 0x20e42288457104a)) (q (w 0x220c42588611272 0x18d403986e90dce 0x33201fc79d02a6 0x8541b18617012a) (w 0x200c3d687430342 0x22f402f806500c6 0x1de401f8a1312a6 0x20b425a84bb0972))) (q (q (w 0x1f3402d879d0fe2 0x3fc07d80f910ae 0x125409480fd0f0e 0x1da202fc4c9106a) (w 0x164c2dd89df146a 0x215c3e6805f0c66 0x20d424a812901f2 0x255407d815a80bf)) (q (w 0x12b424280b90072 0x124435086a31106 0x1ac41d40638b76 0x24e2032c46908f2) (w 0x193436c8955039e 0x5444aa406b8922 0x3140a5835b1142 0x1ac3438883058a)))) (q (q (q (w 0x12e407f8063013a 0x18cc114828d002e 0x18e2dd84910336 0x1fc441687bb0232) (w 0x1d7c19080a51026 0x46c4c1878680d7 0xb7c44786a506b2 0xa3406480f5024a)) (q (w 0x1ac19482b70246 0x184c3f0819b0642 0x20744018a110ebe 0x20b428c851b1062) (w 0x204c4ad88350f5a 0x1b52035c5c1014a 0xa3424288bd1316 0x1c243af81190336))) (q (q (w 0x1fc4401851f1422 0x16ec05288130922 0x209440e80050f76 0x21840a785f280e7) (w 0x225436682ab0b36 0x273205cc5bb090a 0x67c048815d057e 0x37c3bc811510a2)) (q (w 0x11242ab80b90192 0xff425483df0866 0x70401b823f00e6 0x275c18981e30792) (w 0x1c6430b85850012 0xe9c28a87ad0922 0x204c4f0895b106a 0x1eec0b084dd014a))))) (q (q (q (q (w 0x1ac412881d000a 0x10244bc40098f9a 0x66c0378109025e 0x56c00c80f28123) (w 0x3fc04880730792 0xa3400b88310972 0x1d7c08c819b0c66 0x16ec0b080090662)) (q (w 0x207426e80050f76 0x1ac41287ad0922 0x1605288130f9a 0x5c0a8803f025d) (w 0xa3407f80f90922 0x1b82004c0a51026 0x10b402488bd1316 0x8a414684b90012))) (q (q (w 0x1fc4416819b0c66 0x5e05288130922 0x1d7c00cc4a70945 0xd9200bc803002e) (w 0x271416f84c50f66 0xca415b80930ef2 0x643af811901a6 0x1eb43ce80170192)) (q (w 0x17044ad88350a2a 0xfe401806b104a 0x5843af8a450ed1 0x1474401803f0642) (w 0x1eb400284e10b6e 0xcac3e685c10a2a 0xe8c1368938800b 0xf4c1e8884b10c2)))) (q (q (q (w 0x124401688950d0a 0x213c012402d8392 0x35c063869f003e 0x5043128743033a) (w 0x72401680c901c2 0x4140b187bb055a 0x1e1c25380f90216 0xc5416d875f10c6)) (q (w 0x184c3f08499070e 0x147441288030b7e 0x1fc441685b70a32 0x20d428a87ad0922) (w 0x14052881312b6 0x17d4184851e805b 0x218418080251272 0x1c5c384884f1096))) (q (q (w 0x101c520403f870e 0x20c10c86970a3e 0x7c4be80bd004a 0x16ec166835b06ba) (w 0x34407086250e12 0x1e5c01f86850cd6 0x9624882ad049a 0x1a7c01282170089)) (q (w 0x9343cb8387007e 0x20b412b8491055a 0x20c405288130fe2 0x55c18040258f76) (w 0x45201fc2ad0a36 0xf2407980db01d6 0x137424184850966 0x67c01f8825009e))))))) (q (q (q (q (q (q (w 0x92c3af81050ef2 0x1f8424c83870a0e 0x9343c380250c26 0x16ec03f82ad050e) (w 0x12443f8882d0f76 0x204c4ad88350f5a 0xb440e8005014a 0x55444440259062)) (q (w 0x27bc246877906ca 0x1a9c37683df01ae 0xc4c39b8735006e 0x129c2fa824713ae) (w 0x15ac2bc89c70b0a 0x1e744f084dd0e32 0x24f424882db070e 0xcec17383150572))) (q (q (w 0x29440984990ebe 0x1d0c24688d6806f 0x1a9c37680d713de 0x17d425387370e6a) (w 0x20bc28d84f91006 0x3e419d8037104a 0xc5415c82db0ebe 0x14542488499070e)) (q (w 0x9412b80a51026 0x1eb4418802d103a 0x16002895b106a 0x270c10e801d0295) (w 0x1a2c42786710da6 0x225416886850d12 0xab40b881ef0b76 0x2945188812803b)))) (q (q (q (w 0x2694056402583de 0x184c34887e10602 0x204c24881710046 0x4140e181c7014a) (w 0x72441687f1004a 0xe340d84023855a 0x20b41808605106a 0x71c0e481c3055a)) (q (w 0x8c0bc802d8fe2 0xab40b88025020a 0x8e05288130922 0x200c253858b0839) (w 0x135c28283e307ce 0x12041e484f309ea 0x1c0448a88391426 0x1a4434a86971106))) (q (q (w 0x4640688797005a 0x72440e85350046 0x143f8882d0382 0x1eb40f788310b76) (w 0x1eec156807f02e2 0x8e05288130922 0xcfc014c0290fc1 0x3e449e819f027e)) (q (w 0x1de402d80250c4a 0x86c3af80c901c2 0xb341688925043a 0x1a1c4418671119a) (w 0x1fc441686910d2a 0x7bc2dd82e7000a 0xab403f81710f5a 0x29440984910f76))))) (q (q (q (q (w 0xd740b940258046 0xb641686130fc2 0x4fc19f82d30fc1 0x19c410e821b00b6) (w 0x67c01689010d12 0x37c07087790c4a 0x16ec3f8882d0192 0x26f4045801c805b)) (q (w 0x1a1434488c70ce2 0x24f43af802d05a2 0xc0417880f90202 0x16ec1738005004a) (w 0x5c43d681ef1062 0x12443dd82ad00fe 0x9601180a51026 0x34403b82610039))) (q (q (w 0x8c01281051386 0x294409849103de 0xab403f80050f5a 0x212c35f401d8f76) (w 0x124406882d10d0a 0xab42dd80a51026 0x129c2c3841c8047 0xf8c11c850f1006)) (q (w 0x28bc080875f090e 0x212c3698483096a 0xb441e486850d16 0x204c248882d112a) (w 0x14a415685bb014a 0x20d2012c8250046 0xf8c2ba850f1336 0x12444258861090e)))) (q (q (q (w 0xfe29480a51026 0x116166801f04ad 0x20b4175803f0d0a 0x1260f382ad0b76) (w 0x122c37086350089 0x9407086250092 0x20b40f381ed03d2 0x29440984910fe2)) (q (w 0x209401182ad0b76 0x184c01440458f76 0x1a1c33882cd0436 0x189417686910d2a) (w 0x1fc441680e1005a 0x108a014c2ad0b76 0x16c2018803094e 0x212c3388487043a))) (q (q (w 0xf243428689004e 0xa444a82d1004a 0x11449a80f9127a 0x16ec17380050046) (w 0x1d7c156824d0a52 0x20c400e88250256 0x12443d687bb00fe 0xc4a011c0a51026)) (q (w 0x72440e89e10b0a 0x7441280230382 0x29440987bb1062 0x2f446d401d8f5a) (w 0x1b842cd85d30d32 0x414248893911da 0x9b2011c3150572 0x884366846f10c2)))))) (q (q (q (q (q (w 0x8c1f28a130dde 0x12440e581c50746 0xae4082810b070e 0x11bc0514023862a) (w 0x284c4e482210e5e 0x15ac14d40258922 0x1444287868109ae 0x87443981e703d2)) (q (w 0xf9401283a300d2 0xae4082810b07c6 0x9601185b7062a 0x23b436c859900a9) (w 0x8c02180251272 0xe1c40e89410b6e 0x184c40187e1006e 0x58c30284a7106a))) (q (q (w 0x204c24887f1105a 0x7400287ad014a 0x8e41285290b7e 0x257c30984990fc1) (w 0x1d7c012c0a51026 0x12ec19940238046 0x8c41840278966 0x9601288308047)) (q (w 0x71427386c90435 0x1894179826f0cfe 0xad415986990e02 0x122c49a86e10dba) (w 0x16dc0f787f1105a 0x204c24882a10cd6 0x1bd40dc86cd014a 0x8c26c80050f5a)))) (q (q (q (w 0xb60e289908053 0x5cc33d838d10e9 0xb6416826b005a 0x6d401bc4a71005) (w 0x5cc3f0802710d6 0x87c10d805b038a 0x294409882d005a 0xcec3d681ef000a)) (q (w 0x16dc00e80250ebe 0x19ac011881d09b2 0x3b44c440278dea 0x2144a1402d8192) (w 0x11650481450576 0x9c02c8803094e 0x41449e80a90c4a 0xcec17387f101f2))) (q (q (w 0x143d686f50372 0x1b34016802309b2 0x943af881d0b6e 0x2944098491003a) (w 0xa415a85d4804f 0x12443f88027126a 0x6e40f780a51026 0x136400287ad0dea)) (q (w 0x1882013c023103a 0x18ca014c3ef0216 0x1b0c4df87430326 0x3b407780e70ef2) (w 0x20742db833b0192 0x11407687a1094e 0x3e449e8803094e 0xb9c01389bb137a))))) (q (q (q (q (w 0x74012875f0676 0x7bc40e84d90052 0x124400280230f5a 0xcaa013c0a51026) (w 0x9e3d68027062a 0x694435894b0285 0xb62c989de8053 0x3b43bc824b032a)) (q (w 0x29440984910192 0x5fc14b88e0808b 0x5140a1874300b6 0x1e8402240498282) (w 0xe1c024804f81da 0x20d401487e1062a 0x58c2d185bd05ca 0x29440984a70a72))) (q (q (w 0x1eb401181ef000a 0x74012875f0676 0xb9c49e80f9004e 0x124441782448053) (w 0xcac1f380a51026 0x1eb401180291006 0x16f4253861a8053 0xae431888351006)) (q (w 0x9c014832b062a 0x1eb405288130922 0x943af833b0046 0x12d4061401d803a) (w 0x6d42db86d90ada 0x207426c8837024e 0x1fc42948535104a 0x204c00287ad0922)))) (q (q (q (w 0x62c0984023814a 0x122c3c381650dc2 0x44c50b8135005e 0x1c4a780f9022e) (w 0x12cc25d877901da 0x170405288130922 0x1f34194832b074e 0x5bc3c34025803a)) (q (w 0x11400380f9022e 0x1734254814f004a 0x170424888030046 0xadc194832b074e) (w 0x257c00e87cd0ed2 0x4ba012c0a51026 0x3e4328812500be 0x124426789b70de2))) (q (q (w 0xc841d3801d0f9a 0xcac3af819b0f5a 0x172013c0a51026 0x25bc3a1825d0342) (w 0xd940cb80650d86 0x3c4074837d0732 0x178413e81250a5a 0x1e7407c8123000e)) (q (w 0x1eb419083a70922 0x1de4195875f0336 0x173425380270976 0x17043b483290a7e) (w 0x1814012801d0f9a 0x25f2014c0a51026 0xe41d983810196 0x1cd432883590056)))))))) (q (q (q (q (w 0x3d437082df0d4a 0xa414685910192 0xc840cd80270976 0x14fc2e684a70ebe) (w 0xadc302895f004a 0x1fc441687690652 0x1eb405288130922 0xcac00e87cd0b82)) (q (w 0x35400486e2804b 0x5c31980630972 0x66c1468605106a 0x1fc4416875f0232) (w 0x1f3405288130922 0xc6c2dd82c3003a 0xff43d6832b004a 0x743e680190a7e))) (q (q (w 0x66c14640178a7e 0x294409875f0232 0xcac012831b0586 0x12cc00940198f5a) (w 0x5bc1ac871d03ee 0x1e1c4af804103d6 0x6408b8113142e 0x294409849101f2)) (q (w 0x94195801d0f9a 0x30404d4013802e 0x62c4778853071e 0x1b9c37086a70922) (w 0x24b448a87351096 0x1bac1ae809e804f 0x1244060809d10a6 0x1b9c37086a70636)))) (q (q (w 0x15c48a87351096 0x16ec49686d91106 0x234c15580208053 0xc6c41683ab029e) (w 0x24744f0881c8043 0x17d413888250ad6 0x841d4801f0272 0x1424887f1105a)) (w 0xc6c2dd801d0f9a 0x204c19587ad004a 0x1f814a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1022421581367271574),(2,138549740249175),(3,74356022284786947610296468),(4,41874393862645385282148580761006186516),(5,761166618121920564),(6,139653010940109),(7,8892235968219517862033),(8,761166618121928791),(9,1135039608524038231),(10,1085460430070161553),(11,1135039610738770007),(12,9298244473028988297238),(13,38387232159450953853558846),(14,138549740101687),(15,302343587598752390959261820085667596087472805500026913),(17,76171219015796246687965257),(18,1135039608523513908),(19,1416241615948923254112600538281017303734935574),(20,172881056634390044761089434257430476488726),(22,38387711747777471627903008),(24,13423386765),(27,138553028976712),(29,1557204055024807656637880338068827067038590867926031892512),(31,124830889119718126832508990),(33,735374771010401702758140330020),(37,38387896174683061754257433),(39,5111615400661352556498237014941758),(43,1531287651490570313),(51,72845750562080486868721817),(56,71335183677961894102442152),(60,38386641791570354578563103),(61,2576153241400208587314709108359188),(64,70124818809616195195641989),(73,76775866172376166591283348),(75,3579060207452061868061),(76,108313439240333),(80,905316444572688534),(81,1010274529158593933766925320258),(82,2064609),(85,59485508650031222213458178638443257922),(88,1992487067235100303366),(89,628946386297930151885222052014),(90,2109610785746456636785212858335249),(92,343035035050232683849235421812112098623508),(95,314468205850267250514920595478),(103,17614096561584327188257083269163991089),(109,127008962543780),(110,1040432130579251350),(113,16913408126),(121,72846230258488446756913284),(134,16321605477540953080250372),(135,8191345248066774179987),(140,138550545940501),(141,1135007722082852996),(142,1720444884026400799),(143,4706088549382000430088857016385668),(150,12986944727638820380745),(153,257522056795237599103104090132),(158,1589827299820888137),(163,138550880567320),(166,8892159402078050222216),(167,76169078945777470537211967),(172,905316444572688532),(188,1400676115471327305),(190,67102172214685994126139542),(194,72846340749790159054110855),(199,13134545706773056495657),(204,99135754568063921825587268),(218,3800484193329905999913),(232,6789217066326523355284),(245,29319698144468882776383510),(250,3209985700643312181268),(251,1135017066924613713),(254,16913342633),(262,1035923583082487942),(266,2064577),(276,4280081524298088710164),(286,1135000025098764425),(293,4280081522097589035028),(295,287233524580115474450269896712),(297,732910979636485129960335679496),(299,16913408064),(320,32039854985041848588976134),(326,3209985687998458675220),(335,8892371076208741654664),(343,1134994527540666500),(405,2064448),(410,1135006622436991110),(433,6752283043033209102486),(434,851279847053607069),(437,5111702065834015653545581921583238),(441,609126650177158998776142250116),(445,3579064714899979935773),(455,210015244214303),(460,860288145685758111),(465,1842008532686258180),(474,55616823417928518548504709),(479,104465887043719),(480,108312969494662),(495,112163609419908),(530,70126110225834137407783044),(534,15053020595190753755202),(561,1144019871287582878),(588,4685909891719199383577),(593,127557845835929),(643,38386641791570354645688342),(649,1031423831812808851),(712,188022327025686),(793,4280081524847911632916),(794,3547445),(801,1135034663942955062),(817,7969822190145161552008),(825,814595073920202355750822264840),(826,3547433),(830,14942340130748496445506),(844,3547447),(851,3547457),(865,138548264091780),(885,63473212927219888730776961222961381420),(894,7969822193993922060423),(895,65289410679057909577621637),(906,9297983256004196859958),(918,5111763976437244051550882002862228),(948,1474612),(971,1842008535035191302),(1010,824258248953725061),(1012,812120101089538250969568321543),(1017,4685909893919766200352),(1018,12544308441011691651140),(1031,55616823417928518548480145),(1051,1540287703919812681),(1052,1540287703315832911),(1054,9076653869361651949718),(1058,9076843046387410083975),(1061,3383639),(1070,12544308438262644023316),(1072,3383679),(1083,3579064714900986396694),(1089,3416405),(1091,12654903334312048459808),(1121,1012737715110149287602983182342),(1123,3383655),(1124,210015244476478),(1129,14905541226988472623148),(1135,65288783422205409042309253),(1144,257520847869472037016447483912),(1148,210015244132399),(1157,11437553318590417379366),(1162,3514711),(1170,1531277205525930013),(1174,188022327418902),(1180,188022998622278),(1182,1135007172259405847),(1184,138553767559237),(1196,2089212),(1199,126),(1206,3481929),(1219,257520847869472037016313266184),(1243,3579082729849721454614),(1248,4280081524847844524052),(1253,12986944725439260139551),(1255,824256600089026713),(1258,55616491367525793297211525),(1289,15053020599040051101762),(1291,9297848146915528572982),(1292,846777347407683732),(1319,127557845835945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1463903 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7c47c82910dd5 0x1eb43f8882d0cfa 0xc079401f8656 0x23241e4894106fa) (w 0x2fc41240218fea 0x250407984d709ba 0x8400f81990792 0xa40ce874313aa)) (q (w 0x1de40138787033e 0x25b439a892500ae 0x1a9c33a86351106 0x1b8436c86dd122a) (w 0x1fc4416895f125a 0x1405288130922 0x9418d85bb0586 0x5c40187ad0656))) (q (q (w 0x743e683310026 0x137400d8824803f 0x3ac16780f30752 0x5fc086813f016e) (w 0xf3c23f805b00c2 0x13444e583c91282 0x1b9c0cc8413025a 0x1b74425863512da)) (q (w 0x25c49c87790dc2 0x14248846b07ca 0x9418d85bb0586 0x48400b88030f5a) (w 0xcac00e87cd0662 0x29a00dc0a51026 0x1441518095009a 0xc1c4e78399041a)))) (q (q (q (w 0x17042d884dd0006 0x211405940038662 0x5f408780af0782 0x34223807109e2) (w 0xc41ef844b0892 0x27542e0800301e6 0x19cc3f440038662 0x4cc0588047007a)) (q (w 0xc40e89410392 0x62c3bc87430f0e 0x1e740bf8195033a 0x1405288130922) (w 0xc6c161801d0f9a 0x200c3d6832b004a 0x3600f8013002e 0x53c183804304a5))) (q (q (w 0x16c03a86c3057e 0x1de40d489d5027e 0x4cc3a180c901be 0x20744a081c9016a) (w 0x200c18d85bb0b82 0x11bc12740218662 0x4fc509842d00b6 0x9e2dd80c90f2e)) (q (w 0x2e450981c70745 0x1fcc14080270c66 0x20b41c581070206 0x16ec00284910fe2) (w 0x200c3d680250636 0x743e68331002e 0x6c05288130656 0xf2406d88248037))))) (q (q (q (q (w 0x23c44c381c107ce 0x1d0c0fb806d016a 0x1405288130922 0x1eb419580250636) (w 0x1e1a013c0171006 0x1e740d4801b0006 0x84013801f0586 0x1f3401280170026)) (q (w 0x12443d68005003a 0x204c19585ed001a 0xdec3bc4003814a 0x29440984910006) (w 0xe4af832b004a 0x20d400484b50501 0x181402b848510ba 0x3ec07f864d1106))) (q (q (w 0x640cd806f025e 0x20b4001875f0232 0x1f3405288130922 0xc6c2dd82c3003a) (w 0x200c3d6832b004a 0x20e40554003802e 0x12d425c884b118e 0x20740c781b50dea)) (q (w 0x14a429a8023104a 0x9400b88030006 0x29440984910fe2 0xa32001c8310f5a) (w 0x42002c0d901fa 0x204c001882d0922 0x198c1b5400d814a 0x1bf401a86c28027)))) (q (q (q (w 0x56423c80670cc6 0x2241088147094e 0x1de200bc75f002a 0x204c06480e50496) (w 0x1e43e64019814a 0x4fc08881130f0e 0x29440984910032 0x8440a3875f0b76)) (q (w 0x11a443b40198006 0xbc09f80af01f2 0x29440984910066 0x8440a382a70466) (w 0x20c42a0875f0112 0x5e4485401b8006 0x80410287cd104a 0x200c00c801b0d86))) (q (q (w 0x22400a81e7002e 0x184c3f0875f0006 0x294409895f1062 0x100446180a2802f) (w 0x15c49c883707ca 0x1b9c441884b10c2 0x124423884d10dd2 0xc3c28340198b76)) (q (w 0x28400c88028037 0x20b400d80f90216 0x29440984910fe2 0x4f4268401d8006) (w 0x37440181f7104a 0x204c248879d0142 0x237a00fc003014a 0x7ac3bc81f7094e)))))) (q (q (q (q (q (w 0x45c4db87870976 0x7c07c8113142e 0x5c3a1801d0f9a 0x184c4af80110fc2) (w 0x2944098491105a 0xc10881470ebe 0x101426640179062 0x220c42586e91272)) (q (w 0x24e200ec4910d9a 0x12042008409110e 0x6200ec491003a 0x7dc3c381eb020e) (w 0x6a40cf87e10e86 0x7425d87790356 0x12443f8882d1006 0x662dd80a51026))) (q (q (w 0x1de40cf84a31279 0x3e40a280c90496 0x51c3af80a51026 0x190a00fc0030422) (w 0x129c3f0801f0036 0x3400c808f0c26 0x150400b8959106a 0x29440984911062)) (q (w 0x363af85bb0006 0x6243f082a50e85 0x14c3c382310316 0x5fc37f8013055e) (w 0x2043a14013811e 0x6540c980330fc2 0x198c009877901ee 0x151425381590142)))) (q (q (q (w 0xa009c17f011e 0x654195401783fa 0x660528813001a 0x1f341da80f90035) (w 0x124410282030d86 0x51c0c58787101e 0x1d0c3af80030422 0x340528813033a)) (q (w 0x1f3200cc0190ef2 0x1a6415783631216 0x207437081dd03ae 0x644128517106e) (w 0x51c00988030f3a 0x44161875f0422 0x1e1c248882d0006 0x294409800d0316))) (q (q (w 0xa9c11980e303ce 0x6743a18089002a 0xc3af8211028e 0x3441880a51026) (w 0x3600b883104ae 0x3640cd831d03e9 0xec1fe85208027 0x1ec2e6835b0952)) (q (w 0x92433e870711a6 0x3e425c83630012 0x1414686330f0e 0xcbc30288350452) (w 0x66c00987cd0b82 0x1fc44168011063a 0x29440984910f3a 0x4842dd80030422))))) (q (q (q (q (w 0x20c400680d9002e 0x2092002c83104ae 0x89428b86e7007e 0xb8440e819d09a2) (w 0xaec289874303ee 0x8f4044880301ce 0x12641c3875f011e 0x1f84416800b0922)) (q (w 0x20c43028835042a 0x1400187690672 0x1a004c0a51026 0xeba003c1370276) (w 0x1a9c23685d3019e 0x12e40f5838b0096 0x26dc3c386e1096a 0x3e408d83590b22))) (q (q (w 0x12443f880931432 0x66c4188605106a 0xff440987e10ebe 0x12a40468743010e) (w 0xce410a85c1000e 0x1f3452780a50ed2 0x20b400585150012 0xb2006c003000a)) (q (w 0x20f425d824b06fa 0x32407480bb0ef2 0x21c03e86c3001a 0x1c3af84a90336) (w 0x243e685c1149e 0x20b400585150922 0x181441a82150fc2 0xc3b483391062)))) (q (q (q (w 0x1e0528813000a 0x26248802d1381 0x2425d83350ef1 0x20f4183837d0402) (w 0x181441a80a51026 0x170400183391062 0x3240028769056e 0x2640d781688013)) (q (w 0x10840078365069e 0x8040c28463074a 0x46c1b98469077e 0x1b9c07884d10d86) (w 0x12cc25d884b0ef2 0x3e405d89b70b22 0x1814248879d0012 0x170400383391062))) (q (q (w 0x1f840cd8769056e 0x4842548813042a 0x2c28a8a4f014a 0x260018005105a) (w 0xe3c1d78453019d 0x1cd40f5838b023a 0x1e1c25a84b90d4e 0x46c4db86e1122a)) (q (w 0x1f9407c83590b22 0xff400480931432 0x1fc4090819b0952 0x20d410a87e10922) (w 0x204c19c88310c0a 0x293c3b485c1014a 0x14416800b0a2a 0x1f9438a40098006))))))) (q (q (q (w 0x53c02782e70126 0x170415b80090ebe 0x181441a82150fc2 0xc3b483391062) (w 0x260528813000a 0x12643af8387009d 0x181441a80090f9a 0x204c00287691062)) (q (w 0x3610a87e1014a 0x200c253811f0849 0x764412881d0a2e 0x6140a6829f03b6) (w 0x512007c5150672 0x16dc07c801d006e 0x12ec0ca881d136e 0x3c0e887790e5a))) (q (w 0x1f3424c875f001a 0x181441a80070012 0xce410a87e11062 0xc00287690016) (w 0x20b405288130922 0xa002c8090007 0x12000c8070002 0x10c16))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h47 h56 h59 h62 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1463903 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4110 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z1821,Z3252⟩,⟨Z179,(R u85 Z1168 85),(R u42 (R Z2138 u41 41) 42),Z3525⟩,⟨Z522,Z1388,(R Z2615 u59 59),Z3789⟩,⟨Z780,Z1557,Z2856,Z3968⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1015,Z1867,Z3322⟩,⟨Z360,Z1221,(R u124 Z2266 124),Z3615⟩,⟨Z565,Z1411,(R (R Z2673 u56 56) u60 60),Z3854⟩,⟨Z805,Z1598,(R u121 Z2935 121),Z4017⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1065 85),(R u37 Z1910 37),Z3390⟩,⟨(R u65 Z447 65),Z1282,Z2365,Z3665⟩,⟨Z613,(R u124 Z1440 124),(R u124 Z2691 124),(R Z3914 u56 56)⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R u124 (R u121 Z3029 121) 124),Z4053⟩⟩,⟨⟨Z151,(R u85 Z1110 85),(R u101 Z1996 101),Z3488⟩,⟨(R u42 Z479 42),(R Z1338 u122 122),Z2541,Z3724⟩,⟨Z678,(R Z1525 u62 62),Z2796,Z3939⟩,⟨Z929,(R Z1763 u106 106),Z3155,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4131 u62 62) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z1830,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z184,Z1182,(R (R Z2192 u41 41) u47 47),Z3568⟩,⟨Z531,Z1392,Z2636,Z3800⟩,⟨Z786,Z1562,(R u128 Z2894 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4154 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u37 Z1873 37),Z3328⟩,⟨Z401,Z1232,(R (R Z2271 u106 106) u107 107),Z3620⟩,⟨Z588,(R u124 Z1424 124),(R u124 Z2678 124),Z3875⟩,⟨Z814,Z1609,(R u121 Z2939 121),Z4029⟩⟩,⟨⟨(R u1 Z103 1),Z1076,(R u101 Z1936 101),Z3424⟩,⟨Z459,Z1305,Z2435,Z3689⟩,⟨Z617,(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z3921⟩,⟨Z898,Z1712,(R u128 (R u124 Z3095 124) 128),Z4060⟩⟩,⟨⟨Z157,(R u21 Z1130 21),Z2011,Z3506⟩,⟨Z491,Z1347,Z2565,Z3759⟩,⟨Z721,Z1536,Z2803,Z3945⟩,⟨Z941,Z1774,(R u128 Z3199 128),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4137 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,Z1842,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z271 u5 5),Z1193,(R u42 Z2224 42),Z3574⟩,⟨Z539,Z1396,Z2644,Z3821⟩,⟨Z791,Z1571,Z2908,Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4163 u56 56) u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1040,(R u101 Z1890 101),Z3335⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u101 Z2320 101),Z3651⟩,⟨Z593,(R u124 Z1430 124),(R u124 Z2682 124),Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1631 u64 64),(R u121 Z2943 121),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1083 21),(R u37 Z1959 37),Z3439⟩,⟨(R u42 Z469 42),Z1312,(R (R Z2460 u47 47) u64 64),Z3712⟩,⟨(R Z643 u5 5),(R u85 Z1488 85),(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨Z903,(R u42 Z1729 42),(R u57 Z3117 57),Z4066⟩⟩,⟨⟨Z163,(R u21 Z1142 21),Z2029,Z3512⟩,⟨Z502,(R Z1365 u59 59),(R Z2589 u122 122),Z3764⟩,⟨(R Z747 u47 47),Z1543,(R Z2829 u56 56),Z3952⟩,⟨Z946,Z1788,(R (R Z3233 u59 59) u64 64),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,Z1010,Z1853,Z3317⟩,⟨(R Z296 u69 69),(R Z1205 u56 56),Z2230,Z3579⟩,⟨Z546,Z1402,Z2651,Z3830⟩,⟨Z795,Z1591,(R u57 Z2923 57),(R Z4010 u56 56)⟩⟩,⟨⟨Z87,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z3351⟩,⟨(R Z429 u41 41),(R u121 Z1268 121),(R u42 Z2340 42),Z3656⟩,⟨Z604,(R u124 Z1435 124),(R u124 Z2687 124),Z3895⟩,⟨(R u85 (R u65 Z862 65) 85),Z1653,(R u57 Z2955 57),(R Z4046 u56 56)⟩⟩,⟨⟨Z139,(R u85 Z1106 85),(R u37 Z1974 37),Z3449⟩,⟨(R u42 Z475 42),Z1328,(R u57 Z2490 57),Z3718⟩,⟨Z650,Z1500,(R (R Z2777 u56 56) u62 62),Z3933⟩,⟨Z923,Z1754,(R u121 Z3137 121),Z4071⟩⟩,⟨⟨Z175,(R u85 Z1157 85),Z2056,Z3519⟩,⟨Z512,Z1375,Z2600,Z3780⟩,⟨Z772,Z1548,Z2839,(R Z3959 u62 62)⟩,⟨Z959,(R Z1813 u107 107),(R u128 Z3239 128),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4112 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,Z1822,(R u128 (R u124 Z3291 124) 128)⟩,⟨Z181,(R u85 Z1169 85),(R u42 (R Z2140 u41 41) 42),Z3546⟩,⟨Z525,Z1389,(R Z2616 u59 59),Z3791⟩,⟨Z781,Z1558,Z2858,Z3972⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,Z1868,Z3323⟩,⟨Z395,Z1224,Z2267,Z3616⟩,⟨Z566,Z1421,Z2674,Z3861⟩,⟨Z808,Z1601,(R u121 Z2936 121),Z4018⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1066 85),(R u37 Z1911 37),Z3403⟩,⟨(R u65 Z449 65),Z1288,Z2375,Z3666⟩,⟨Z614,(R u21 Z1449 21),Z2692,(R Z3916 u62 62)⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R u121 Z3036 121),(R Z4055 u107 107)⟩⟩,⟨⟨Z152,(R u85 Z1111 85),(R u101 Z1997 101),Z3495⟩,⟨Z480,(R Z1339 u122 122),Z2557,Z3746⟩,⟨Z718,Z1527,Z2797,Z3940⟩,⟨Z930,Z1765,(R u128 Z3186 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,Z1831,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z185,Z1187,(R (R (R Z2193 u41 41) u47 47) u59 59),Z3569⟩,⟨Z532,Z1393,Z2641,Z3810⟩,⟨Z787,Z1563,(R u128 Z2899 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4155 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u37 Z1879 37),Z3329⟩,⟨Z402,Z1235,(R u37 Z2285 37),Z3632⟩,⟨Z589,(R u124 Z1427 124),Z2679,Z3880⟩,⟨Z815,(R Z1628 u64 64),(R u121 Z2940 121),(R Z4030 u56 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1077 21),(R u101 Z1937 101),Z3432⟩,⟨(R u42 Z463 42),Z1309,(R (R Z2456 u47 47) u64 64),Z3690⟩,⟨Z618,(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z899,(R u42 Z1723 42),(R u128 (R u124 Z3097 124) 128),(R Z4061 u56 56)⟩⟩,⟨⟨Z158,(R u21 Z1131 21),Z2016,Z3508⟩,⟨Z496,Z1358,Z2566,Z3760⟩,⟨Z722,Z1537,Z2806,Z3946⟩,⟨Z943,Z1775,(R Z3209 u122 122),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4139 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1843,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z284,Z1194,(R u42 Z2225 42),Z3575⟩,⟨Z541,Z1397,Z2645,Z3822⟩,⟨Z792,Z1572,(R u57 Z2915 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,(R u101 Z1891 101),Z3337⟩,⟨(R u1 Z411 1),(R u57 Z1248 57),Z2329,Z3652⟩,⟨Z595,Z1432,Z2683,Z3884⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1632 u64 64),(R u121 Z2944 121),(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1085 21),(R u37 Z1961 37),Z3441⟩,⟨(R u42 Z472 42),Z1313,(R Z2461 u64 64),Z3713⟩,⟨Z645,(R u85 Z1490 85),(R u101 (R u85 Z2742 85) 101),Z3928⟩,⟨Z906,(R u42 Z1732 42),(R u57 Z3118 57),Z4067⟩⟩,⟨⟨Z164,(R u21 Z1144 21),(R Z2034 u56 56),Z3514⟩,⟨(R Z507 u106 106),(R Z1366 u59 59),(R Z2591 u122 122),Z3774⟩,⟨(R Z748 u47 47),Z1544,(R Z2830 u56 56),Z3953⟩,⟨Z954,Z1797,(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4144 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1011,Z1859,Z3318⟩,⟨(R Z323 u5 5),Z1213,(R u42 Z2234 42),Z3602⟩,⟨Z550,Z1405,Z2657,Z3833⟩,⟨Z796,Z1592,(R u57 Z2925 57),(R Z4013 u62 62)⟩⟩,⟨⟨Z88,(R u85 Z1060 85),(R u101 Z1898 101),Z3359⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),(R u42 Z2342 42),Z3658⟩,⟨Z606,(R u124 Z1436 124),(R u124 Z2688 124),Z3896⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u57 (R u42 Z2956 42) 57),(R Z4048 u62 62)⟩⟩,⟨⟨Z141,(R u85 Z1107 85),(R u101 Z1985 101),Z3460⟩,⟨Z476,Z1331,Z2511,Z3719⟩,⟨Z651,Z1501,Z2790,Z3934⟩,⟨Z924,Z1757,(R u121 Z3138 121),Z4072⟩⟩,⟨⟨Z176,(R u85 Z1159 85),(R u121 Z2109 121),Z3521⟩,⟨Z516,Z1378,Z2601,Z3782⟩,⟨Z773,Z1550,Z2850,Z3960⟩,⟨Z967,(R Z1817 u107 107),(R u128 Z3241 128),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1824,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z182,(R u85 Z1170 85),(R u42 (R Z2141 u41 41) 42),Z3563⟩,⟨Z528,Z1390,(R Z2618 u59 59),Z3797⟩,⟨Z783,Z1559,(R u128 Z2887 128),(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z61,(R Z4152 u62 62),Z61,Z61⟩,Z1018,Z1869,Z3325⟩,⟨Z399,Z1225,(R u124 Z2268 124),Z3618⟩,⟨Z577,Z1422,(R u124 Z2675 124),Z3866⟩,⟨Z809,Z1603,(R u121 Z2937 121),Z4019⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1069 85),(R u37 Z1913 37),Z3410⟩,⟨(R u65 Z450 65),Z1293,(R Z2376 u106 106),Z3668⟩,⟨Z615,(R u21 Z1455 21),(R u124 Z2693 124),Z3918⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),(R u121 Z3038 121),Z4056⟩⟩,⟨⟨Z155,(R u85 Z1112 85),(R u101 Z1998 101),Z3500⟩,⟨Z486,(R Z1340 u122 122),Z2562,Z3756⟩,⟨Z719,Z1532,Z2799,Z3942⟩,⟨Z932,Z1770,(R u128 Z3187 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,Z1839,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z186,Z1188,(R (R Z2194 u41 41) u59 59),Z3570⟩,⟨Z533,Z1394,Z2642,Z3813⟩,⟨Z789,Z1566,(R u128 Z2900 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1037,(R u37 (R Z1888 u5 5) 37),Z3331⟩,⟨Z404,(R u57 Z1239 57),(R u101 Z2316 101),Z3644⟩,⟨Z590,Z1428,Z2680,Z3881⟩,⟨Z816,(R Z1629 u64 64),(R u121 Z2941 121),(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1078 21),(R u101 Z1938 101),Z3433⟩,⟨Z465,Z1310,(R Z2457 u47 47),Z3707⟩,⟨Z619,(R u85 Z1482 85),(R u37 (R u21 Z2719 21) 37),Z3924⟩,⟨Z901,(R u42 Z1726 42),(R u124 (R Z3102 u122 122) 124),(R Z4063 u62 62)⟩⟩,⟨⟨Z160,(R u21 Z1133 21),Z2020,Z3509⟩,⟨Z497,(R Z1363 u59 59),Z2583,Z3762⟩,⟨Z723,Z1538,Z2823,Z3948⟩,⟨Z944,Z1782,Z3211,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z1844,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z287,Z1196,(R u42 Z2227 42),Z3577⟩,⟨Z543,Z1399,Z2647,Z3823⟩,⟨Z793,Z1580,(R u57 Z2916 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4167 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u101 Z1894 101),Z3339⟩,⟨(R u1 Z417 1),(R u57 Z1251 57),(R u42 Z2330 42),Z3653⟩,⟨Z598,(R u124 Z1433 124),(R u124 Z2684 124),Z3885⟩,⟨(R u21 (R u1 Z847 1) 21),(R u128 Z1636 128),(R (R u121 Z2945 121) u122 122),Z4041⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),(R u37 Z1962 37),Z3445⟩,⟨Z473,Z1314,(R u128 Z2481 128),Z3715⟩,⟨Z647,(R u85 Z1493 85),(R u101 (R u85 Z2745 85) 101),Z3931⟩,⟨Z920,Z1735,(R u57 Z3124 57),(R Z4069 u107 107)⟩⟩,⟨⟨Z172,(R u21 Z1145 21),Z2043,Z3515⟩,⟨(R Z509 u106 106),Z1369,(R Z2593 u122 122),Z3775⟩,⟨(R Z749 u47 47),Z1545,Z2837,Z3954⟩,⟨Z956,Z1801,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4146 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1013,Z1865,Z3319⟩,⟨Z331,Z1215,(R u42 Z2236 42),Z3613⟩,⟨Z555,Z1406,Z2663,Z3835⟩,⟨Z797,Z1596,(R u57 Z2927 57),(R Z4014 u62 62)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z3378⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u42 Z2347 42),Z3661⟩,⟨Z609,(R u124 Z1438 124),Z2689,Z3897⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u124 (R u121 Z3026 121) 124),Z4049⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R u101 Z1987 101),Z3463⟩,⟨(R u42 Z477 42),(R Z1336 u122 122),(R u121 Z2516 121),Z3721⟩,⟨(R Z670 u69 69),Z1511,Z2791,(R Z3936 u56 56)⟩,⟨Z925,(R Z1759 u106 106),(R u121 Z3144 121),Z4074⟩⟩,⟨⟨Z177,(R u85 Z1166 85),(R (R Z2112 u106 106) u107 107),Z3522⟩,⟨Z519,Z1381,Z2604,Z3783⟩,⟨Z775,Z1553,Z2851,Z3962⟩,⟨Z968,Z1818,(R u128 Z3245 128),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4129 u56 56) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z1828,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z183,(R u85 Z1171 85),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3564⟩,⟨Z530,Z1391,Z2630,Z3799⟩,⟨Z784,Z1560,(R u128 Z2893 128),(R Z3979 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,Z1870,Z3327⟩,⟨Z400,Z1227,(R u124 Z2269 124),Z3619⟩,⟨Z587,Z1423,Z2677,Z3868⟩,⟨Z810,Z1606,(R u121 Z2938 121),(R Z4024 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z3412⟩,⟨Z455,Z1302,(R Z2429 u107 107),Z3670⟩,⟨Z616,(R u21 Z1456 21),Z2696,Z3919⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),Z4058⟩⟩,⟨⟨Z156,Z1129,(R u101 Z2000 101),Z3505⟩,⟨Z488,Z1341,Z2563,Z3758⟩,⟨Z720,Z1533,Z2802,Z3943⟩,⟨Z936,Z1773,(R u128 Z3188 128),(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,Z1840,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z187,Z1190,Z2223,Z3572⟩,⟨Z536,Z1395,Z2643,Z3820⟩,⟨Z790,Z1569,(R u128 Z2905 128),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4159 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,(R u101 Z1889 101),Z3333⟩,⟨Z405,(R u57 Z1242 57),(R u101 Z2317 101),Z3645⟩,⟨Z591,(R u124 Z1429 124),(R u124 Z2681 124),Z3882⟩,⟨Z828,(R Z1630 u64 64),(R u121 Z2942 121),Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1080 21),Z1958,Z3434⟩,⟨(R u42 Z466 42),Z1311,(R (R Z2458 u47 47) u64 64),Z3708⟩,⟨(R Z642 u5 5),(R u85 Z1487 85),(R u37 (R u21 Z2720 21) 37),Z3925⟩,⟨Z902,(R u42 Z1727 42),Z3105,Z4064⟩⟩,⟨⟨Z161,(R u21 Z1140 21),Z2022,Z3510⟩,⟨Z499,(R Z1364 u59 59),(R Z2588 u122 122),Z3763⟩,⟨Z724,Z1539,Z2824,Z3949⟩,⟨Z945,Z1785,(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4096 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1846,(R u128 Z3314 128)⟩,⟨Z290,Z1199,Z2228,Z3578⟩,⟨Z544,Z1400,Z2650,Z3825⟩,⟨Z794,Z1584,(R u57 Z2918 57),(R Z4009 u56 56)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1052 21),(R u101 Z1895 101),Z3341⟩,⟨(R u1 Z420 1),(R u121 Z1265 121),(R u42 Z2336 42),Z3654⟩,⟨Z600,Z1434,Z2686,Z3886⟩,⟨(R u21 (R u1 Z849 1) 21),(R u128 Z1652 128),(R u57 (R u42 Z2954 42) 57),Z4044⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1104 85),(R u37 Z1970 37),Z3446⟩,⟨(R u42 Z474 42),Z1325,Z2488,Z3716⟩,⟨Z648,Z1496,(R u101 (R u85 Z2746 85) 101),Z3932⟩,⟨Z922,Z1750,(R u121 Z3132 121),Z4070⟩⟩,⟨⟨Z174,(R u85 Z1156 85),Z2044,Z3517⟩,⟨(R Z510 u106 106),Z1372,Z2594,Z3776⟩,⟨Z771,Z1546,Z2838,(R Z3957 u56 56)⟩,⟨Z957,Z1810,(R (R Z3237 u47 47) u59 59),(R Z4104 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1014,Z1866,Z3321⟩,⟨Z344,Z1219,Z2241,Z3614⟩,⟨(R Z560 u107 107),Z1408,(R (R Z2668 u56 56) u60 60),Z3841⟩,⟨Z804,Z1597,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z4016⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1062 85),(R u37 Z1907 37),Z3385⟩,⟨(R u65 Z441 65),(R u121 Z1277 121),(R Z2353 u62 62),Z3663⟩,⟨Z612,(R u124 Z1439 124),(R u124 Z2690 124),Z3912⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1678 1) 37),(R u124 (R u121 Z3027 121) 124),Z4050⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R u101 Z1995 101),Z3467⟩,⟨(R u42 Z478 42),(R Z1337 u122 122),Z2537,Z3722⟩,⟨Z671,Z1512,Z2792,(R Z3938 u62 62)⟩,⟨Z927,(R Z1760 u106 106),(R u121 Z3150 121),(R Z4075 u56 56)⟩⟩,⟨⟨Z178,(R u85 Z1167 85),(R u42 Z2135 42),Z3524⟩,⟨Z521,Z1384,Z2613,Z3784⟩,⟨Z777,Z1554,Z2854,Z3964⟩,⟨Z969,Z1819,(R u128 Z3246 128),Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
