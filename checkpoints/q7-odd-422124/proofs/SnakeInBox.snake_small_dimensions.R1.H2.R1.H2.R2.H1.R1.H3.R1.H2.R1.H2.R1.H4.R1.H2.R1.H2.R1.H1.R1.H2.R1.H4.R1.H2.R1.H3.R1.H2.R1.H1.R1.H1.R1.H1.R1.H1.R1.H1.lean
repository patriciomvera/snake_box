import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 12953575607) (lf 14966972575)) (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 127007486189767) (lf 57731273498665)) (node (node (lf 30238650327047) (lf 131951865233436) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 7449731143) (lf 16175194287)) (node (lf 8191210140627843072142) (lf 16845873339) (lf 531476438915366982) (lf 2072827))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (lf 57727649128487) (lf 35738221944865) (lf 9445746397716005191840)) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 44535120437257) (lf 132506789404901)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916265447589) (lf 53331750412361) (lf 508966138500743216)) (node (lf 88521357631633) (lf 68723839311917) (lf 14564376776) (lf 9445872513900345131196))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 9445602264933595545760) (lf 486445941139456036)) (node (node (lf 7674638247921714299016) (lf 3342715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672361) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 270233571774644236) (lf 126456051843126) (lf 270233571774644236) (lf 270233571774644236)) (lf 531454995955236886) (lf 114912858284177) (lf 1007715)) (node (lf 55528894308389) (lf 106115557138589) (lf 139103322218701) (lf 137454927200446))) (node (node (node (lf 40134926016521) (lf 3326271) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 112163609419908) (lf 4353927054535982596134)) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14832771277) (lf 139104127590573)) (node (node (lf 52231030448159) (lf 123159664394326) (lf 52231030448159) (lf 52231030448159)) (lf 105565532897460) (lf 745555) (lf 1728691)) (node (lf 125906229436549) (lf 35738356244511) (lf 52232641437727) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 1106053) (lf 1106053)) (lf 100617059360903) (lf 105015911309471) (lf 6510329936)) (node (node (lf 112711552835717) (lf 3244369) (lf 112711552835717) (lf 112711552835717)) (lf 4228259887) (lf 127007083520135) (lf 7047274569)) (node (node (lf 10256632915856606773254) (lf 105563719991326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12282388627) (lf 14027448519) (lf 131407143362735)) (node (lf 35736342749201) (lf 9224227824150620029082) (lf 531476438915268630) (lf 2056379))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (lf 216195324652584968) (lf 292768064666468384) (lf 1859683)) (node (node (lf 26939175854089) (lf 3309933) (lf 26939175854089) (lf 26939175854089)) (lf 16040583343) (lf 468418346611146760) (lf 132506789404841)) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (lf 9002857885867424759956) (lf 53331750395977) (lf 141303419363561)) (node (lf 123705863954577) (lf 68723570810909) (lf 8255168603) (lf 9445872510601273245884))) (node (node (node (lf 10134610055) (lf 3309875) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1613893) (lf 9003074085041039229124)) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 745551) (lf 68726792429645)) (node (node (lf 6936696433977169445004) (lf 117660629778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107859607) (lf 132505178579145) (lf 811059)) (node (lf 10773132750418941878276) (lf 139101174472861) (lf 1135030266232520908) (lf 17248952545))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 92918464454791) (lf 92918464454791)) (lf 3020201997) (lf 56630151028807) (lf 131407277777063)) (node (node (lf 29139004465157) (lf 1867876) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 15906480325) (lf 1135039063399170220)) (node (node (lf 52231030431767) (lf 125359358771296) (lf 52231030431767) (lf 52231030431767)) (lf 1531963) (lf 14698602707) (lf 16443547829)) (node (lf 30239724216359) (lf 34638576148511) (lf 15101321435) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 12819292335) (lf 6510215200)) (node (node (lf 25840603750407) (lf 3244383) (lf 25840603750407) (lf 25840603750407)) (lf 3154436111) (lf 1035941177416278150) (lf 62129454227497)) (node (node (lf 118209782145171) (lf 125354929586206) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 14966972615) (lf 62129856946257)) (node (lf 53328528777233) (lf 68723839311931) (lf 122609976533143) (lf 8389607532))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277356552) (lf 106115691389089) (lf 15436906723)) (node (node (lf 2951623176328392572936) (lf 3285391) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416622121) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 53331750363153) (lf 9445818464107210014896)) (node (lf 123708011454621) (lf 95509714816837451367415836) (lf 14967087323) (lf 17248805055))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 4899512325) (lf 9003074083391570215076)) (node (node (lf 3422740499) (lf 123154966773776) (lf 3422740499) (lf 3422740499)) (lf 91882494649641645491191824) (lf 1794255) (lf 13429788191944442740780)) (node (node (lf 8117414155484147122316) (lf 131954281152576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 855785096552530070) (lf 132505178579089) (lf 2007267)) (node (lf 95119098552453) (lf 139100905906333) (lf 1135030266232406172) (lf 141304224686273))) (node (node (node (lf 110510650499205) (lf 3211591) (lf 110510650499205) (lf 110510650499205)) (lf 3984766962290204639244) (lf 56629748359175) (lf 1071984270166999206)) (node (node (lf 10182836931262867980292) (lf 86871887822876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8855234388183685070992) (lf 15906480269) (lf 62129856897071)) (node (node (lf 88521357615255) (lf 126459138850916) (lf 88521357615255) (lf 88521357615255)) (lf 8254890043) (lf 5570600981) (lf 7986798679)) (node (lf 56628540153895) (lf 11732417495893935505438) (lf 123710025162911) (lf 3227913)))) (node (node (node (node (lf 2483200005) (lf 3244321) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 1581121) (lf 141302345441489)) (node (node (lf 113809185431687) (lf 3342687) (lf 113809185431687) (lf 113809185431687)) (lf 4058562945784431820814) (lf 57729259987013) (lf 7584161865)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (lf 32988906012692) (lf 14966972559) (lf 508967238281003088)) (node (lf 10625756950164884652048) (lf 35738221977645) (lf 999917878962077846) (lf 8389492796))) (node (node (node (lf 4764803079) (lf 3260715) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 141300197728433) (lf 55531981545509)) (node (node (lf 88520417992841) (lf 3187075) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446959) (lf 8560262142083443769540) (lf 1080992019110232232)) (node (node (lf 18143888236565) (lf 109963377180726) (lf 18143888236565) (lf 18143888236565)) (lf 34638307581975) (lf 101553310987325458780586000) (lf 9445818463007429755056)) (node (lf 1351717) (lf 103916399665309) (lf 9224371956933029675162) (lf 140754267521246))) (node (node (node (lf 22541129293831) (lf 3211583) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 125907840344261) (lf 61029808365639)) (node (node (lf 10403111059) (lf 1294366) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 7315529805) (lf 139104396091597)) (node (node (lf 52229017165851) (lf 125357748158536) (lf 52229017165851) (lf 52229017165851)) (lf 106115288719541) (lf 132506252353681) (lf 2056403)) (node (lf 125905424130181) (lf 9298023808194401632412) (lf 53332690001999) (lf 3162371))) (node (node (node (lf 900812293645844612) (lf 3342663) (lf 900812293645844612) (lf 900812293645844612)) (lf 12684992677) (lf 12027664488512367419398) (lf 1908841)) (node (node (lf 98966046916740) (lf 117658213859356) (lf 98966046916740) (lf 98966046916740)) (lf 3557187603) (lf 6376005711) (lf 16175194343)) (node (node (lf 105014032031887) (lf 138553901154406) (lf 105014032031887) (lf 105014032031887)) (lf 8254873627) (lf 5503483924) (lf 8389615707)) (node (lf 10846928735012546469894) (lf 106115691405471) (lf 122610245099679) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 106115691307167) (lf 8265145767599913156766)) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 113812943986823) (lf 7584161895)) (node (node (lf 47830836371463) (lf 138548935098396) (lf 47830836371463) (lf 47830836371463)) (lf 12550840499) (lf 5302181903) (lf 132507191861423)) (node (lf 1318945) (lf 12819325083) (lf 423386199232135190) (lf 16980599003))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 292768064666468384) (lf 9445746397716005126304)) (node (node (lf 927837190414786694) (lf 3342691) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 468418346611163204) (lf 128108608659657)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447573) (lf 62127843434569) (lf 132507192107241)) (node (lf 106113677910173) (lf 68723839311901) (lf 15034163400) (lf 9445872513900345000124))) (node (node (node (lf 10134560903) (lf 3244337) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 9445602264933595480224) (lf 468429893160960036)) (node (node (lf 7674638256168252850316) (lf 1179664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 8560262142083443753096) (lf 62129722662957)) (node (node (lf 103914654638235) (lf 131953610063926) (lf 103914654638235) (lf 103914654638235)) (lf 531458844581478422) (lf 132506252353743) (lf 1007699)) (node (lf 55528088969221) (lf 139101174472885) (lf 123709890863261) (lf 17249050865))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288702989) (lf 125358017388676) (lf 4353900032388126785574)) (node (node (lf 29139004465171) (lf 1638472) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 15906513101) (lf 130307497500845)) (node (node (lf 17044242358287) (lf 125358687682646) (lf 17044242358287) (lf 17044242358287)) (lf 101717040857256) (lf 679955) (lf 1126034062429536434)) (node (lf 810742502202318980) (lf 35738356211759) (lf 12913153249393756454942) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 12819325111) (lf 53332622835744)) (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (lf 3288719375) (lf 127008023109831) (lf 7047274537)) (node (node (lf 10256777031044682629126) (lf 109961766567966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 14966989007) (lf 16040714415)) (node (lf 53328528793617) (lf 1548349) (lf 122610110881943) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3227943) (lf 11074183301) (lf 11074183301)) (lf 468400752277372964) (lf 35738289045536) (lf 6913040483)) (node (node (lf 26940249612297) (lf 3342701) (lf 26940249612297) (lf 26940249612297)) (lf 16040452239) (lf 114912455614661) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 9002839869819446395028) (lf 62128917192781) (lf 132507192074449)) (node (lf 123708011454623) (lf 68723570745373) (lf 6376087579) (lf 17249034431))) (node (node (node (lf 11208351879) (lf 3178813) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 5167980613) (lf 9003074085041039229092)) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 181425459019852) (lf 68726792429613)) (node (node (lf 8117288054694580748428) (lf 123158187999296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 100617327796375) (lf 114912724066449) (lf 679987)) (node (lf 10773348923201055662084) (lf 103915996946589) (lf 1008927827197264028) (lf 17248952513))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (lf 7315234853) (lf 43435608825863) (lf 128108608413863)) (node (node (lf 1946329093) (lf 1884262) (lf 1946329093) (lf 1946329093)) (lf 132504104607913) (lf 13758931085) (lf 1135037413527748780)) (node (node (lf 52231030431759) (lf 126458870415456) (lf 52231030431759) (lf 52231030431759)) (lf 4228358203) (lf 14430134419) (lf 974951)) (node (lf 25841275035655) (lf 34638307647519) (lf 123710025195679) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3293467) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 12819292319) (lf 141302345490649)) (node (node (lf 9961593105863934074886) (lf 3277151) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468967) (lf 1035945575865442438) (lf 7047258185)) (node (node (lf 100615985488007) (lf 126454441230366) (lf 100615985488007) (lf 100615985488007)) (lf 29140480991253) (lf 16040714439) (lf 62129856946225)) (node (lf 53330676293661) (lf 33539064504349) (lf 999917878962176198) (lf 68727664902204))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 141300197744801) (lf 1876069)) (node (node (lf 2951695233922430500872) (lf 3309935) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 26941189333009) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 981886983952629915) (lf 131953475846196) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307680295) (lf 62127843385361) (lf 8892402629997261095088)) (node (lf 123708011454609) (lf 106115557187765) (lf 14832853147) (lf 16846282943))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 6778626117) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 125353990062096) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 14631420108) (lf 139104396091621)) (node (node (lf 8117414157133615890572) (lf 138551351017536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 828762948696850582) (lf 132506252353737) (lf 2007251)) (node (lf 125905692598437) (lf 7084401006900703232156) (lf 1826911) (lf 141304224555201))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 56630687948871) (lf 1044962122311188646)) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 8707854109071898083468) (lf 1648379043718676558)) (node (node (lf 105014166282391) (lf 131956697071716) (lf 105014166282391) (lf 105014166282391)) (lf 4228341811) (lf 671812) (lf 7986798647)) (node (lf 56627600613383) (lf 11732417495893667069982) (lf 15101321423) (lf 3293449)))) (node (node (node (node (lf 4630683653) (lf 3293473) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 35738356260913) (lf 141302345441441)) (node (node (lf 96217938927759) (lf 3162467) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 40136939708425) (lf 7584161833)) (node (node (lf 819742003734659206) (lf 105564391079976) (lf 819742003734659206) (lf 819742003734659206)) (lf 29140413874196) (lf 16040714383) (lf 508967238281003056)) (node (lf 10625756967207516225564) (lf 35738221977629) (lf 999917328870719638) (lf 139105067180221))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (lf 101716705222821) (lf 141300197695665) (lf 59930430971973)) (node (node (lf 97317584773257) (lf 3195259) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688721) (lf 7969930299079227113608) (lf 1080992018976014504)) (node (node (lf 33537051025429) (lf 117659958689846) (lf 33537051025429) (lf 33537051025429)) (lf 279253416822489110) (lf 101553901283135817486237712) (lf 1007735)) (node (lf 29140078370853) (lf 139100906021045) (lf 139103322218715) (lf 140754267521214))) (node (node (node (lf 40133315338247) (lf 3244351) (lf 40133315338247) (lf 40133315338247)) (lf 12483674284) (lf 112713432342661) (lf 56631493189671)) (node (node (lf 14161207443) (lf 1376296) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 7315497029) (lf 139104396091565)) (node (node (lf 18144022421519) (lf 126457259802696) (lf 18144022421519) (lf 18144022421519)) (lf 101717107974313) (lf 8855378520966094717072) (lf 2056371)) (node (lf 99517413499013) (lf 9298023808193998979228) (lf 53332690001951) (lf 3187075))) (node (node (node (lf 9887797121271134789636) (lf 3162443) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 12027736546106405347334) (lf 62129454243941)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 7449747535) (lf 132507192058063)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4501284810151336230938) (lf 557076) (lf 8389615675)) (node (lf 10847144907794660253702) (lf 12953575611) (lf 14967070879) (lf 3211535))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 12953575599) (lf 1843297)) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 7449862223) (lf 16040911055)) (node (lf 35736342749213) (lf 16845889723) (lf 531476438915366934) (lf 16980598971))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (lf 57727649128485) (lf 35738289143856) (lf 9445746397715736690848)) (node (node (lf 927837191354310790) (lf 3178861) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 468414498119122952) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 6936804533563976614036) (lf 62128917192783) (lf 141303419363565)) (node (lf 123705863954589) (lf 33538661785629) (lf 1794139) (lf 9445872513899808129212))) (node (node (node (lf 11208302727) (lf 3227955) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 9445602264933327044768) (lf 486445941139210276)) (node (node (lf 7674638256168252850312) (lf 85771570872336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 647245) (lf 68727060930637)) (node (node (lf 103914386186389) (lf 138550679928886) (lf 103914386186389) (lf 103914386186389)) (lf 105015777091751) (lf 123709085573265) (lf 1007667)) (node (lf 55528894341157) (lf 106115557073053) (lf 139103322218653) (lf 17249050849))) (node (node (node (lf 9740205138888510980100) (lf 3178821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315267629) (lf 1630279) (lf 4353927054535982366758)) (node (node (lf 1946329107) (lf 1753174) (lf 1946329107) (lf 1946329107)) (lf 132504104607917) (lf 14027432077) (lf 139104127393965)) (node (node (lf 34636696838159) (lf 126458199326806) (lf 34636696838159) (lf 34636696838159)) (lf 105565532897448) (lf 6107619411) (lf 16980549861)) (node (lf 1026915284316102788) (lf 35738356211743) (lf 12913148743045081579550) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 12819325087) (lf 6510329888)) (node (node (lf 918828891648401540) (lf 3342673) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 127008023044231) (lf 7584161893)) (node (node (lf 100615985488019) (lf 117658348077086) (lf 100615985488019) (lf 100615985488019)) (lf 837769598330101906) (lf 16040730831) (lf 1080995317645164718)) (node (lf 53330676293663) (lf 35738222026805) (lf 119311441649815) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3260711) (lf 13221666949) (lf 13221666949)) (lf 468396903785332744) (lf 35738154827808) (lf 194620404039779)) (node (node (lf 44533509398537) (lf 3211631) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 119310502125765) (lf 132506789388489)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 9002857884217955877012) (lf 53331750395921) (lf 132507057856721)) (node (lf 106113677893777) (lf 95507501207548606221221916) (lf 8255135771) (lf 17248936159))) (node (node (node (lf 13355835527) (lf 3195197) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 55530505183301) (lf 8707908163813707907236)) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 1695949) (lf 13429734148748914294828)) (node (node (lf 8117414157133615939732) (lf 125357211287616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642742935) (lf 132506252353741) (lf 549504032302579762)) (node (lf 10773348927599370608644) (lf 139100905971885) (lf 1135030266232520860) (lf 17248821441))) (node (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (lf 4094009357) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 3557007381) (lf 1966192) (lf 3557007381) (lf 3557007381)) (lf 132503030800529) (lf 15906611405) (lf 1957999)) (node (node (lf 2287540397372235497486) (lf 131956428636256) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 4094124083) (lf 14698569875) (lf 974935)) (node (lf 56628003282983) (lf 11732417495893935570990) (lf 123710025162959) (lf 3178761)))) (node (node (node (node (lf 2483101701) (lf 3178785) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652230) (lf 12819226783) (lf 123709890961569)) (node (node (lf 9961593105864873598982) (lf 3293535) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243471) (lf 1646665) (lf 7047258153)) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (lf 33538661720085) (lf 13893165199) (lf 62129856716849)) (node (lf 53330676293649) (lf 68723570860085) (lf 999917878962176150) (lf 8389607484))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 106115557171361) (lf 59930162520133)) (node (node (lf 2951695242168969052172) (lf 3342703) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62125695688745) (lf 128106595147913) (lf 1080992019110461640)) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 62128917192721) (lf 9445818464107209818288)) (node (lf 864779649745649808) (lf 106115557187741) (lf 14698569883) (lf 16846151871))) (node (node (node (lf 7305658333200028598407) (lf 3326269) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 6778560517) (lf 1892455)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1679437) (lf 132507057823949)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 123709085524113) (lf 2007219)) (node (lf 99517145063557) (lf 9298023808194401697964) (lf 53332690034775) (lf 141303419248833))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 56630151012359) (lf 1071984270166769830)) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 1695823) (lf 1648379043718479918)) (node (node (lf 122606352326807) (lf 138553766936676) (lf 122606352326807) (lf 122606352326807)) (lf 4228341787) (lf 671764) (lf 7986667575)) (node (lf 56628540203047) (lf 11732412989545260630046) (lf 15101321375) (lf 3326217)))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 35738356260897) (lf 9445746397716005191888)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 44535120453641) (lf 62129453998121)) (node (node (lf 963857191810515078) (lf 109962437656616) (lf 963857191810515078) (lf 963857191810515078)) (lf 32988905898004) (lf 8781650092566125265038) (lf 4169459615997977296944)) (node (lf 10625756967207516225552) (lf 68723839311925) (lf 123709622509769) (lf 139104127525053))) (node (node (node (lf 4764917767) (lf 3326251) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 7121298999747529801888) (lf 59930162274341)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 33537319477269) (lf 123157516910646) (lf 33537319477269) (lf 33537319477269)) (lf 531458844581576742) (lf 123709085573321) (lf 974931)) (node (lf 55528357437477) (lf 139100906021021) (lf 123709890977949) (lf 140754267390142))) (node (node (node (lf 40134925950983) (lf 3277119) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 125907571875973) (lf 61029808136231)) (node (node (lf 14161240211) (lf 1474612) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 5167947789) (lf 132507057627309)) (node (node (lf 34636831121431) (lf 131954818023496) (lf 34636831121431) (lf 34636831121431)) (lf 106115288719529) (lf 1728595) (lf 1859795)) (node (lf 125906229502117) (lf 1564735) (lf 53332689936415) (lf 3195139))) (node (node (node (lf 86321394720901) (lf 3195211) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 12027736550504854511622) (lf 7047274597)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 5436465167) (lf 132507192058031)) (node (lf 8191210140627843104918) (lf 12819341499) (lf 1761367) (lf 8255135803)) (node (lf 10847144912193109417990) (lf 106115691372719) (lf 14967038159) (lf 3244303))))) (node (node (node (node (node (lf 141838207991812) (lf 3326229) (lf 141838207991812) (lf 141838207991812)) (lf 127004935774343) (lf 12953575583) (lf 53332689952801)) (node (node (lf 112710479093893) (lf 3211601) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 118210990497927) (lf 62129454243881)) (node (node (lf 47832446984199) (lf 100066161770526) (lf 47832446984199) (lf 47832446984199)) (lf 12550856883) (lf 6375989263) (lf 16040911023)) (node (lf 53328528793629) (lf 16845856923) (lf 531472590289027094) (lf 2056411))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (lf 57727112224777) (lf 35738289143840) (lf 9445746396616225063072)) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 468418346611163144) (lf 132506789404873)) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759972) (lf 53331750412305) (lf 132507192107217)) (node (lf 106113677910161) (lf 68723570810925) (lf 6376087635) (lf 9335178535360133824700))) (node (node (node (lf 13355786375) (lf 3277107) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 9445602263833815416992) (lf 130307766132933)) (node (node (lf 7674638256168252833928) (lf 86871082516496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 745549) (lf 68727060930605)) (node (node (lf 121506840682645) (lf 109964048269376) (lf 121506840682645) (lf 121506840682645)) (lf 105015777091735) (lf 123709085556937) (lf 811091)) (node (lf 55528894275589) (lf 139101174472877) (lf 139103053652125) (lf 17249050817))) (node (node (node (lf 9740205152082650513412) (lf 3195205) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 4094009381) (lf 47834058006599) (lf 131407277777095)) (node (node (lf 3556941843) (lf 1835104) (lf 3556941843) (lf 3556941843)) (lf 132503030833297) (lf 14832738501) (lf 1080994217999302828)) (node (node (lf 52228882882575) (lf 131955757547606) (lf 52228882882575) (lf 52228882882575)) (lf 105565532881064) (lf 5839151123) (lf 16980549813)) (node (lf 1368103) (lf 35738356146207) (lf 123710025195735) (lf 3318163)))) (node (node (node (node (lf 9798992004) (lf 3244315) (lf 9798992004) (lf 9798992004)) (lf 127005875298439) (lf 105015642808479) (lf 53332622835744)) (node (node (lf 25840603766799) (lf 3211615) (lf 25840603766799) (lf 25840603766799)) (lf 4228243495) (lf 963883583378350214) (lf 62129454227529)) (node (node (lf 118208171532435) (lf 123155906297886) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 14027448463) (lf 1974385)) (node (lf 35736342732817) (lf 35738222026781) (lf 118211661586583) (lf 68727732019261))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 106115691421873) (lf 15504023779)) (node (node (lf 1771031555610981269512) (lf 3244399) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1450033) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 9002857885867424645268) (lf 62128917192777) (lf 9445818464107210014928)) (node (lf 123705863938193) (lf 95509714830349899919622172) (lf 549490837693284378) (lf 17248936127))) (node (node (node (lf 11208417415) (lf 3244349) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 6778593349) (lf 9003056068993060733092)) (node (node (lf 5570207763) (lf 117657408552976) (lf 5570207763) (lf 5570207763)) (lf 91882494582086001678942224) (lf 1794253) (lf 13429788193594314162220)) (node (node (lf 8117414157133615939724) (lf 126456722931776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 855785096552530086) (lf 123709085556881) (lf 2056437)) (node (lf 99517413531813) (lf 139100905971869) (lf 1135028616763637916) (lf 141304224686305))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 47833655336967) (lf 1071984270166999238)) (node (node (lf 3556941829) (lf 2064508) (lf 3556941829) (lf 3556941829)) (lf 8855301943827497320616) (lf 14832738445) (lf 62129856897103)) (node (node (lf 3468267126628559306766) (lf 138553498501216) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 4094124059) (lf 119861130453138) (lf 974903)) (node (lf 30239321546759) (lf 11732417495893935570974) (lf 15101321431) (lf 3211529)))) (node (node (node (node (lf 4630585349) (lf 3211553) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 7084410014100092207262) (lf 141302345474257)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 118209782210711) (lf 138549069316126) (lf 118209782210711) (lf 118209782210711)) (lf 32988906012708) (lf 16040845519) (lf 62129722499121)) (node (lf 10625612834976808796176) (lf 68723570860061) (lf 972895731106496662) (lf 68727664902204))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (lf 128104447402149) (lf 141300197728441) (lf 59930162520101)) (node (node (lf 2951695242168969035784) (lf 3252619) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622097) (lf 119310502109321) (lf 1049465172316979368)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 101553901350691461298487368) (lf 9445818464106941382832)) (node (lf 1008894837821505680) (lf 139101174472891) (lf 16846119067) (lf 16040845503))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 11953940561512800755716) (lf 57731273252903)) (node (node (lf 14161191059) (lf 1277980) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 5436448837) (lf 132507057823917)) (node (node (lf 18144022454295) (lf 123158724870216) (lf 18144022454295) (lf 18144022454295)) (lf 855784546461073558) (lf 132505178546321) (lf 2056419)) (node (lf 125906229469349) (lf 9298023808194401697948) (lf 53332690034719) (lf 1157563658807279808))) (node (node (node (lf 900799099506311300) (lf 3293511) (lf 900799099506311300) (lf 900799099506311300)) (lf 15906250925) (lf 56630687883271) (lf 1071983720075411622)) (node (node (lf 85771907383428) (lf 109961632350236) (lf 85771907383428) (lf 85771907383428)) (lf 3959857203) (lf 5436465223) (lf 1648378493358686254)) (node (node (lf 87421577519247) (lf 131956831289446) (lf 87421577519247) (lf 87421577519247)) (lf 8254906427) (lf 5503483924) (lf 2056315)) (node (lf 56628540137479) (lf 106115691405495) (lf 14967070935) (lf 3178765)))) (node (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 113811198713999) (lf 3228003) (lf 113811198713999) (lf 113811198713999)) (lf 11879702671) (lf 57729796874309) (lf 7047028777)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 1712209) (lf 508967238012370992)) (node (lf 10625756967207516209168) (lf 35738221912093) (lf 15034163414) (lf 9445872513900345131228))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (lf 101716705222793) (lf 9445602264933595545776) (lf 486445941139456068)) (node (node (lf 7674566190327676371080) (lf 3309947) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 33537050976269) (lf 125356540198966) (lf 33537050976269) (lf 33537050976269)) (lf 531458844581576726) (lf 132505178595529) (lf 974899)) (node (lf 29139809902597) (lf 106115557138605) (lf 139103053766813) (lf 140753462083774))) (node (node (node (lf 40134925950981) (lf 3309887) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 125907840311429) (lf 4353927054535982596166)) (node (node (lf 7748434236364146507923) (lf 1490998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 14027432133) (lf 139104127590605)) (node (node (lf 52229017165847) (lf 138551887888456) (lf 52229017165847) (lf 52229017165847)) (lf 106115288703145) (lf 712787) (lf 1859763)) (node (lf 125905692565637) (lf 35738356244535) (lf 52232909938719) (lf 3227907))) (node (node (node (lf 95117487743109) (lf 3244363) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 118211393167559) (lf 57731273498697)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 11289668611578937106450) (lf 6375989319) (lf 16175194319)) (node (lf 8191210140627843104910) (lf 12685107355) (lf 52232641372183) (lf 1702428837122097210)) (node (lf 100617059377319) (lf 106115691372703) (lf 14967038111) (lf 3178773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f60c283e5084d 0x25fe23985d90b01 0xc961928755065d 0xcbe07a81db0796) (w 0xc924c0c30106a1 0x16124c1c0f503aa 0x1d0c2b949858abe 0x101412d49878f22)) (q (w 0x1aac25e498987f6 0x162439e85829317 0x1ea43a787a48b07 0x1e962fe85928b13) (w 0x1ea633187490681 0x10443dd82a706ad 0x16241de83d104b6 0x19343a88652931b))) (q (q (w 0x194e3af86708c9b 0x4d24c7c7590f71 0x26460a5815306fe 0x264e39f874b0b09) (w 0x17cc4cac5e909a5 0x266617a833e932f 0x157c2ba499b820a 0xcb411e8328933b)) (q (w 0x4940798148847b 0x17b423f8598933f 0xa8c1a282149343 0x20b6458882c9347) (w 0xfe61fc840304b5 0x1e8a201c62b0cbd 0xab24d2c7810f8e 0x22f443e49a78e02)))) (q (q (q (w 0x26ae3c087a29353 0x26b61e187671349 0x1f143c083cd0f45 0x26c620a825a935f) (w 0x190a4d9c41306a9 0x104c1a849b58e8e 0x236c1ae88e0936f 0x81433949b991be)) (q (w 0x19ca4dec4851377 0x26f446d49bf890a 0x237c47588e511c6 0x16b41bc8122937b) (w 0x236c35589bc9383 0x23824dec8eb11c6 0x1e824e1c8db06be 0x121c2cc49c58f02))) (q (q (w 0x26aa4e4c5ef138f 0x1e141c449cb8f8a 0x273e33e8968939b 0x96a4e8c1cf04b5) (w 0xa4419e49d385ba 0xbd418d49d5852a 0x27662ff859893af 0x20324edc6d30b11)) (q (w 0x225c44047e78fce 0x203612984cb1076 0xd4a4eec70104b5 0xc1419449df8406) (w 0x278e175843e93c3 0xc924f2c487001d 0x1c0439849e7839e 0xf0c3d149e98da6))))) (q (q (q (q (w 0x1fac41e49eb8ece 0x1d24321483d84a6 0xf3c3b387a293db 0x27c61ee842a93df) (w 0x16224f9c27304b5 0x27de2e389f58db2 0x27e6476868d11d1 0x96a4fdc2050ce9)) (q (w 0x1afc47449fd8816 0x280635e858893ff 0x16e2501c55f0aed 0x170430e4a058f06) (w 0x28263a58576940f 0x92241dc83b04a5 0x27ba505c6ab040e 0x1d543cf4a0d8b8a))) (q (q (w 0x4ac2dc498d931a 0x1d3c3de412b8ada 0x284603e80bc941f 0x1d8a509c7590f81) (w 0x1d2c18c4a158f16 0x28660c688d8942f 0x1ee250dc1b90455 0x1844614a1d8f02)) (q (w 0x288645b87de943f 0x1ba2511c007106e 0x2896324864f04fa 0x289e1dd83cd04b5) (w 0x132c0038a2110fd 0x28a64e8832a9443 0x21fa515c2f5062d 0x1d043204a2d916e)))) (q (q (q (w 0x4a42df85b8945f 0x28ce36f86489463 0x1d8a51ac6df0c95 0xcf2185c30b0f0a) (w 0x20c05f4a3785ea 0xef41e8825a9473 0x1fa63f587e89477 0x15cc3f5c7470c7d)) (q (w 0x28fe1838762947b 0x29062b984490c91 0x8aa4f0c0f313c1 0x29163488a438382) (w 0x1d8a523c30704b5 0x3b42ba4a498f06 0x253422789469497 0x293e3ba8580949b))) (q (q (w 0x29460c1838b0885 0x134a527c55f149d 0x1cdc39885090dba 0x1cdc13b872e94a7) (w 0x266e3ba899a94ab 0x295e3978a550dd5 0x1e4a52cc78904b5 0xf141fc4a5b8d8e)) (q (w 0xfe60d18447088a 0x15ca52ec5350c1d 0x147c3084a5f889e 0x298e35e879094c3) (w 0x1f7e3f087df000d 0x1f8618d874b0ae9 0x2996151829b0885 0x1cc439b84e30dd5)))))) (q (q (q (q (q (w 0x29a6093817c94cf 0xd02535c38b0f29 0x15a450a4a6d8e8a 0x24ac227892e942b) (w 0x24fc227893894df 0x29ce26d879094e3 0xc9a53ac0e10af5 0x80412d4a778602)) (q (w 0x14bc34e84a694f3 0x1154228895894f7 0x288e511825294fb 0x94a53fc1dd14ed) (w 0x1d2419e4837906e 0x2a0e1ee87c09503 0x2a162ba87430f21 0x132a543c7410c7d))) (q (q (w 0xecc12d487f90fe 0xf2c1dc825a9513 0x1d6c1c08a288773 0x2a2e3a187949453) (w 0x1a3c2514a8d8ae6 0x4a42dc4a8f889e 0x192a548c7870bf6 0xb245224a938dc6)) (q (w 0x2a56504831a948b 0x192a54bc2790651 0x1f640034a998dc2 0x4940be47d98fb6) (w 0x2a6e1c5843c8fb7 0x2a763c385fb0f81 0x134a54fc5d30c19 0xc1c1c44aa18252)))) (q (q (q (w 0x1dd41f283429547 0x2a9e3c087ba954b 0xcee1a1873f0675 0xbd41a0434387ba) (w 0x9fc1c083d88e7f 0x2aae20987c09553 0x1e52556c0810185 0x2ac618c8aaf8e8a)) (q (w 0x246a559c40d0f81 0x161a48dc937040a 0x3b418c4ab58eea 0x2ae61f28a36956f) (w 0x223a55dc6bf0f21 0x26a62f284cb1352 0x2aca1eac37f07a9 0xa940514ab38f12))) (q (q (w 0x2af6163842c8147 0x2a2255fc3a911e9 0x95c1ed4a89877e 0x1d2432043d787ae) (w 0x138c39843db8636 0xa940524ac18e6e 0x110416b8a889587 0x26c0624ac5888a)) (q (w 0xb943918282958f 0x2c004811c9593 0x2b3604081529597 0xbc2567c70704b5) (w 0x111422082a104ea 0x15a42f3859295a3 0x4442b5859695a7 0x10042f787bc95ab))))) (q (q (q (q (w 0xed41e2825a95af 0x2b6e2fa87bc95b3 0x219a56ec4490ca1 0x7941934867917a) (w 0x111a56fc2570606 0x14c1a94ae18362 0x6e41924ae380a2 0x2b9e2e7861c95cb)) (q (w 0x19c2574c7470cc5 0xb642224aeb8c5e 0x111c1fe8ad895db 0x1af43d04aef888a) (w 0x150c2f6862495e3 0x179c2de862095e7 0x2bde35f879295eb 0x18457cc5330951))) (q (q (w 0x2bf614d844495f7 0x262454482e3088d 0x111a562cac5080a 0x13b430a86e704ee) (w 0x96a30ac7a10f46 0x111c1fb83fd05ca 0x82c1a74aff8882 0x2ba657485869603)) (q (w 0xe22581c3f704b5 0x10041a74b05824e 0x2c2620088de960f 0x2c2e01080230649) (w 0x2b92586c66d0f81 0x1f3456b4b0f81c2 0x1a7c345895a95af 0xd3402782109623)))) (q (q (q (w 0x1b4c3d0434d8546 0x27ce14e89f29627 0x1ae258ac76d1309 0x1d7c1934b178cee) (w 0x1d7c1954b198ea2 0xa843dd4b1b8ea2 0x1ab42a98736963b 0x1fa63f48006963f)) (q (w 0x12a2590c5ef0b31 0xb645444b2380c2 0xff457e834e964b 0x1a6c34a897295fb) (w 0x11141fe8a88964f 0x41448a4b29888e 0x26c0c04b2b9286 0x27f620889fc965b))) (q (q (w 0x2cbe3b481e10655 0x1eec598c2a7069d 0xd4a599c7810822 0x2cd618089810546) (w 0xcaa59bc62b0cc1 0x17bc2ca4a97952e 0x2b961c58ae49673 0x1d8a59dc6ed0f81)) (q (w 0x27f44c04b3d8702 0x2d063158662967f 0x2d0e46182cb11d9 0x14725a2c4011301) (w 0x2ccc513451d813a 0x29643dd4b338602 0x11402580bc968f 0x3400480f69693))))))) (q (q (q (q (q (q (w 0x2d3629988c29697 0x96a5a7c2a114b1 0x2a9a5a8c3c7076e 0x1eea5a9cb510542) (w 0x18bc3374b558eb6 0x25141d188f296af 0x1ef43808a5896b3 0xe8c47f4b5b8f7e)) (q (w 0xf743de4b5d92f2 0x2d7e3a28777067e 0x115c2658a2d10d1 0x2d8635f86c5145b) (w 0x1be455989b116b5 0x245c082894496c7 0x2ca45928afe96cb 0xefc172844695ff))) (q (q (w 0x2ca63ab8650964b 0x296412d840d0f79 0x257c227897496cf 0x9c13d81e496d3) (w 0x2b0e0258ac284f7 0x2682051c04b0145 0x1e6c55449a18b3a 0x2d161ac8b449553)) (q (w 0x27224d7c767135d 0x1b450549c98b3a 0x28d63b28a349417 0x25fa54cc7651531) (w 0x414552497f8ee2 0x28a63a78a28954b 0x2d7a21cc43916a5 0x1e044c64b538e76)))) (q (q (q (w 0x18563e98614931b 0x1a3f2c7e5000d 0x1f8c00347dd8fba 0x1f8e4198252800f) (w 0x94a419c83504a5 0x211417f42539072 0x20e642382fe906b 0x132a17fc84905fd)) (q (w 0x21f4265484590f6 0x212644084ca908f 0x18b2265c8830995 0x228c316487b913e) (w 0x220644e862c90fb 0x18b2441c8a10c59 0x23043bf462d9136 0x227645d877e9137))) (q (q (w 0x215a3bfc8bf0efd 0x22e443748579172 0x1f8e45c87e290df 0x18b2422c8b91089) (w 0x22f440f462d9172 0x213645e884c903f 0x20ca3eec8bd0fb9 0x22f44234833917a)) (q (w 0x220645e8880908f 0x1fc244ec8bd1139 0x22dc40047f1916e 0x208645b88209003) (w 0x21a2415c8b71055 0x22dc4394869916e 0x20d645b883490e7 0x208a43dc8b710f5))))) (q (q (q (q (w 0x22c443a48239162 0x1e458800690eb 0x1fca129c8b104a5 0x225c40247f3912e) (w 0x204e44b8812900b 0x21aa40dc8971035 0x225c43b486b912e 0x222e44b888a90ef)) (q (w 0x1f9244ac8971129 0x225c42447e5912e 0x218643188609093 0x20c2413c863104d) (w 0x218c3fa483190c6 0x201e43188068feb 0x10e242ac86310a9 0x7041ed4439885e))) (q (q (w 0x1e6435e865087b7 0x7044f6831690c7 0xe6c1ce8902912f 0x1a7c34a8958913f) (w 0xbe417b8a229143 0x154c22e84c285f3 0x41419f48a38d5a 0x17cc26948b187ca)) (q (w 0x1b9c13f87a2916f 0x22ee17a83189173 0x24c245ec9fd06a1 0x1cc245fc92b08da) (w 0x27b635488c18df2 0x28743de82a9082d 0x177c4244b5f8f02 0xb342154b6b8bc2)))) (q (q (q (w 0x24fc346894296db 0x2444349890a96df 0x1a3434c895896e3 0x24fc349893896e7) (w 0x19f4346897696eb 0x22e645c879e96ef 0x2de648583e51271 0x25f25bdc3e51335)) (q (w 0x14cc3904b7d8746 0x8143384b7f8d32 0x1abc3178b818df2 0x1efc13a8b4e9707) (w 0x101c22284410f7a 0x70418b4b4f8bfe 0x10e42028444970b 0xb8c581443996a2))) (q (q (w 0x2c0e223844105ae 0xc9a21cc4390881 0x2b7c1818b878056 0xc9413d815295bf) (w 0x19043a0879084f7 0x158c2b08a209713 0x2e3629784a89717 0x1d1c19281b90c85)) (q (w 0x2e3e2bd857301c2 0x288a5c8ca090631 0x1ef25c9c1ed03e6 0x79c1154b958f02) (w 0xc0c56f8328972f 0xb8c16b825a95bf 0x149429584ca9733 0x2e760f88b369737)))))) (q (q (q (q (q (w 0x2c125cfc5d70c19 0xce41174ba18606 0x2e96164842c9747 0x1e0c2fc85691461) (w 0x15ac08780de8bf3 0x28c60798125060a 0x2e9e48881a711a5 0x2ea642488a90da1)) (q (w 0xcfa5d5c4db0af5 0xffc1a84bad85fa 0xc041ac8baf822e 0x2ece0fe822a9763) (w 0xfca5dac5ff1729 0x241a1f7c3ef04a2 0x29da1f9c401080e 0x13b43734bb786b2))) (q (q (w 0x214612988509773 0x25c0c04bbb8762 0x17fc2038b94977b 0x68447a4bbf8f8e) (w 0x7c43314bc19196 0x2f1627687a29787 0x31a5e3c47f0f49 0x12cc46a800f00fa)) (q (w 0x2f2624284870962 0x31a5e5c1ef0681 0x2e525e6c07d00e2 0x101c2214bcf8f8e) (w 0x2ef608a8bbc97a3 0x18425e9c35906a1 0x141438c4bd58a56 0x2f6608b890897af)))) (q (q (q (w 0x2f6e47b848511fd 0x18fa4e3c115138d 0x212c1d64bdd8d7e 0x2f861b88bdf8fc6) (w 0x2e225f1c4010879 0x152c5e64be58d7e 0x2fa6129885c97cf 0x2fb61b58beb87e2)) (q (w 0x2f863cc8be10f21 0xe5c5f7c77b0f29 0x2fce3e389c497e3 0xd925fac9891729) (w 0x2fde192832d0602 0x1b3a5fcc1a317a1 0x9945fdc845114a 0x2f463e58bd097fb))) (q (q (w 0x2ffe16887e3107d 0x221629d88451109 0xca2600c2650d9d 0x2872601c30106b2) (w 0x104c5ca4c058f86 0x302637c8a1c980f 0x2d6a605c7c31729 0xd64200843f077e)) (q (w 0xa1c19d4c0d8f96 0xa2419e4c0f8512 0x304e13087989823 0x305636484531479) (w 0x1e4260bc39117dd 0x306636484d7150e 0x242260dc1a317a1 0xf43314c1d8bfe))))) (q (q (q (q (w 0xa341438b36983f 0x308e37c89789843 0x1902612c3c30659 0x114c5c54c278c56) (w 0x197a614c5750af6 0x300a615c4ff0a0a 0x307a616c7670786 0x17fc3de4c1f8076)) (q (w 0x24dc617c7810826 0x245a618c9531212 0x13646004c338bfe 0x30de1ee833c986b) (w 0x1cda61cc37707e1 0x18ac31f4c3b8df2 0x30fe2fe84d2987b 0x22aa620c401087d))) (q (q (w 0x31166008c43907a 0x311e3e187c712a1 0x311c4bd87cb12a5 0x312637c87be988f) (w 0x1a9c625c4850cdd 0x18ac60f4c4d8df2 0x104c48b4c4f8ed6 0x314e2ff890698a3)) (q (w 0x2ed25a0c76b1681 0x2a1c3c94c558f86 0x2f4e1808bd2950f 0x3a27ec4fd0c1d) (w 0x18ac3a64c57805e 0xe441f0842698b3 0x317600c822c98b7 0x1f5a609c2651825)))) (q (q (q (w 0x317e3de87c10df2 0x110a630c76b166d 0x45c1ab4c638f96 0x135c26c8a3c98cb) (w 0x31a631e879898cf 0x2872635c3e70855 0x1b6c4e24c6d8dfe 0x31c63b383cd18df)) (q (w 0x1d9c4d5c7c31355 0x135c26c898698e7 0x2d6c172844298eb 0x31de3e584070346) (w 0x31e642488a90d99 0x31ee04086db0505 0x166a63ec87310fd 0x1ce263fc7c1069a))) (q (q (w 0x1be43384c818d7a 0xaf441d4c838d4e 0x82c3384c858562 0x1f0c6384c878dfa) (w 0x30341728b5a9913 0x302606c7cb0802 0x21741fa4c8b814a 0x166c3ae866e87eb)) (q (w 0x323635384850df2 0x1f02647c5a30b29 0x27f43de4c918eae 0x324e3c087c318e2) (w 0x15ca64ac13b0b5d 0x1e143d34c978ac2 0x326e3b98b9c9933 0x32763e5898916b5)))))))) (q (q (q (q (q (q (q (w 0xb9416c8989168d 0x14043314b478f96 0x1dcc3158681173a 0x1be45604b9d83e2) (w 0x1be45a38c9f8d4e 0x1e143d04ca18f96 0x28741548b669947 0x19d2652cc71172a)) (q (w 0x14408d4ca78dfa 0x7ac1174ca98b26 0x32b620a8b5a9957 0x242a657c3a30f29) (w 0x17fc4884cb18bfe 0x32d608b89b69967 0x96a65bc6bf0e41 0x262265cc2e505b2))) (q (q (w 0x1d6c1954c7198e2 0x32f60a380f69977 0x32fe07d84650b35 0x2e3e5c7838b1519) (w 0x134a660c6bf1479 0x1dcc5e14cc388fe 0x331616d80c29787 0x130a663cb9b0c21)) (q (w 0x1de43c84cc988b6 0x33361d0842c9997 0x333e26080250971 0x1e62668c4630971) (w 0x2e1c1944cd38716 0x3356154870c970f 0x165266bcb95143a 0x152c25d4ca99952)))) (q (q (q (w 0x166266cc07108b6 0x3a66dc4870232 0xc0465a4cdd8ad6 0x96c20687ba99bf) (w 0x338617382db14b2 0x1eea52bc6ff14ad 0x1cda671c701082a 0x13fc3074ce199c2)) (q (w 0x209c0e44ce58946 0x33962908ce499cf 0x31aa535c77714d5 0x30842154c6b856e) (w 0x1134364863e99d3 0x30ae615860e99d7 0x22a2676c03f08f1 0x33be366845710d6))) (q (q (w 0x33c62ba826f0036 0x1b263648453130d 0x1dcc1f181f50679 0x33d60fb834099e7) (w 0x33de27d84f70cbd 0x11942514c2b9856 0x31400f80c299f3 0x33ee2ee860e803f)) (q (w 0x164a67ec1ff069d 0x9ac0e44cff8bee 0x2e063548b809a03 0x1d043e086ed0cc1) (w 0x340e3b587950eee 0x1242682c39d0f25 0x34263338d078a26 0x1442888591091d))))) (q (q (q (q (w 0x174426785cc9a17 0x1c40581088b9b 0x34360c9860c8ba3 0x2712687c0490149) (w 0x1b4c3cf4d1184fa 0x10e620084389a27 0x2d1a68ac6bf150d 0x113c2524d178df2)) (q (w 0x346e36a87389a33 0x2496490868d1249 0x2a9a21cc7c70871 0x14bc3074d1d8f8e) (w 0x1bbc234865e9a3f 0x348e4c484409a43 0x41458a4d25964a 0x247434489229a4f))) (q (q (w 0x34ae58d864e9a53 0x34b63ec886508ad 0x10f2697c081018d 0x7743254d31878a) (w 0x18bc3254d338dae 0x148440384ca9a6b 0x2cc61548b309a6f 0x84a69cc0f3001d)) (q (w 0x9ac5fd4d3b809e 0x34fe13b843e9a7b 0x21fa6a0c62b17b9 0x2b626a1c1c91042) (w 0x101c22087bf0542 0x29621fcc3f90346 0x27f43df87bd1662 0x351e53084bc9a8b)))) (q (q (q (w 0x35260d38b990879 0x84a6a5c3f713e5 0x352c53b4d4d8536 0x353e2a987389a97) (w 0x2cba53fc3cb14fd 0xb3438f4d5181ea 0x3556227857a9aa7 0x355e315867b0c81)) (q (w 0x10b269cc0f51a71 0x18926acc3a11826 0x15d26adc59d0aa6 0x1c043df45a78b4e) (w 0x1efc15581809abb 0x29760c58a5c9abf 0x35862a9859d0c39 0x19ba6b1c5590c45))) (q (q (w 0x359e3828d658902 0x26426b4c6f90f71 0x17cc3df4087810e 0x16226b6c6ff1ad7) (w 0xd7c1924d6f8792 0x17d43df4d7183ae 0x1bfc30087be9ae7 0x33466678cd09aeb)) (q (w 0x1d943c083c70f41 0x1e045064d778dc2 0x35ee3c08ce29af3 0x10aa6bec18d0c19) (w 0x1bb432f4d7f858e 0xe1c1c187bc9b03 0x360e0d88622870f 0x16526c2c1a90c49)))))) (q (q (q (q (q (w 0x10aa6c3c59300a2 0x362e1f28d89831a 0x192a6c6c1150b35 0x33543de4d8f8da6) (w 0xbb439b4cd58f72 0x1dbc3a2833e9b23 0x344e3b28d129b27 0x122431782070ce5)) (q (w 0x365e3ac8d869b2b 0x271a6ccc2f50e99 0x151c30f45f18be2 0x328e3698ca2938f) (w 0x1ba26cdc29d0e69 0x18bc3274d9d8502 0x28162f38a049b3f 0x16e2589c7651625))) (q (q (w 0x19d26d0c5e90f0e 0xe8452d4da3890a 0x36162fa8d8494b7 0x361a6d2c27f0dd1) (w 0xb2438f4da78ad2 0x36ae07d833e9b53 0x36b63c083cf1625 0x213a6d7c53f0e6d)) (q (w 0x1f0c6bd4db19002 0x36ce3e18ca49af7 0x109a35bc2170d6d 0x1bfc39b4db58326) (w 0x36e62b485949b6f 0x10926ddc78115ad 0x1f0c3cf4dbd87ba 0x36fe3b287810da6)))) (q (q (q (w 0xd4a6e0c2930de9 0x34fc4e24dc3840a 0xc043b4832a9a7f 0x371e1d1842c9b8b) (w 0x1092636c5f318d9 0xddc2134dc986ee 0x373620983569b97 0x37126e7c35b0651)) (q (w 0x295a6e8c35b03ae 0x295e3e484cd0a86 0x2e826e9c9930681 0x96c52c83b9081a) (w 0x375617382db1743 0x16642ca848d19b9 0x170c041814a99bb 0xf7c0658a229baf))) (q (q (w 0x376619e8cf30682 0x376e0eb8303064d 0x161a4e9c2d313a5 0x11c2494ddd8abe) (w 0x124e25c84c30a26 0x19d26efc02d08c5 0xbc0f14de18df2 0x26ee31789ba83c7)) (q (w 0x348228ec5410a39 0x63446346858d0a 0x6ac5e848c7832a 0x1f340d58b4e97a3) (w 0x96c51d8c98969f 0x39c07787e89933 0x378e14080c29a43 0x28162dd85691409))))) (q (q (q (q (w 0x37963ac87c515b5 0x379e29e854709a5 0x37a6344869912ed 0x96a6f5c9fd154d) (w 0x1e8c3cf827f06fa 0xc940a384469bdb 0x35418f830c9bdf 0xbe617c831881ab)) (q (w 0x1942186c56919fd 0x1a944dd431f8dc6 0x41c5e581ca9377 0x20ec41b87e51042) (w 0x37c6135879899ff 0x37ce155851b0e19 0x37d61d38df1062d 0x161a6fbc75b15f9))) (q (q (w 0x37e60838341007e 0x1cca6fdc4f708f5 0x147c0604dfd89be 0x277e08c89de9bff) (w 0xe8c700c185084d 0x381622786429c07 0x3132575c20b15d5 0x1d841954e078c5e)) (q (w 0x382e0ee8a989c13 0x2a9a706c3dd1769 0x1fd40324e0f8df2 0x14d40ca86109c23) (w 0x38563178c4a9c27 0x194a70bc1cf0485 0x13a42304e198542 0x38763ac859a9c37)))) (q (q (q (w 0x1d642ca4e1f8f82 0x388e3e48c489c43 0x2e3e2278693171d 0x376a653c201194d) (w 0x38961af87690766 0x2bb2713c4970c11 0x34945928a891312 0x2c9637f8dae95db)) (q (w 0xd3a692c1d10495 0xe2c5004daf860e 0x13c414086e69c53 0x38b63808b509c57) (w 0x3472717c3071609 0xbc2304e318802 0x38ce36d8588805f 0x38d636c854d0e71))) (q (q (w 0x27da71bc5590c49 0x1ddc3de4e398792 0x36762788d9c9c77 0x30d26efc4e71bbd) (w 0x16742f84c358e2e 0x35de3e38d768be3 0x38e2707c7c31c1d 0x19f45a04e398fa2)) (q (w 0x318633e8c609683 0x29fa627c67d189d 0x1d946514a7f8ed2 0x36b63e18dac9947) (w 0x376a6ebc1af1bad 0x1aa46534ddb8ed2 0x22c63ba88b0994f 0x31aa71ec67d184d))))))) (q (q (q (q (q (q (w 0xd6457f4c6b8312 0x2bb63e58aec95ff 0x2f72638c7cb18e1 0x1db46ee4bdd8d1a) (w 0x37be1e08dee9bbb 0x33326fcc7751bf1 0x1dd46e94ccd858a 0x326e3408c9a9ba7)) (q (w 0x38fe345869512e1 0x32f2720c1c113ad 0x190a65ec009001a 0x34a2721c62b0382) (w 0x287c4714d299622 0x2f665ec8936943f 0x54a722c67d1c85 0x39262c48e479c56))) (q (q (w 0xdac0658c1f1445 0x8ac18d83170512 0x1dcc17a8a370682 0x98418b4e4b83e2) (w 0x7c417a8e4b0456 0x392c009831a9c97 0x7c4340822d05ea 0x71c18d4e4b8c56)) (q (w 0x39363e28a1c838f 0x23d26b1c7c91ac5 0x16fc4f74e4f8b8a 0x222c45449ef8f06) (w 0x394e27485889ca3 0x168272ac4e7005d 0x395e31086230aa6 0x39661b5836d0679)))) (q (q (q (w 0xa24540ca810cc1 0x1e043b14e5b851a 0x397e2e084d29cbb 0x1f1c6b74e618b76) (w 0x39963a385749cc7 0x211c733c88f0bc5 0x1dc423685869cd3 0x39ae360863e8ee3)) (q (w 0x166a226c747089a 0x34b42b94e6d8ad2 0x3fc17e83409cdf 0x39ce53985729ce3) (w 0x3c273ac2930ded 0x129a73bc7d90ffe 0x293e2338a4f09f2 0x73273cc25f0399))) (q (q (w 0x1a4c4ae4e7b903a 0x24ea5b9cb7312e6 0x1f0273ec76d0ede 0x28bc57b4e7f8e0e) (w 0x2b3e5678676945f 0x190c31f826b0d9d 0x41c73b4af78e8e 0x11445c54e8181fe)) (q (w 0x3a0e36285750af6 0x188a742c5ef0b35 0x1c7a743c54d0b86 0x2b6a744c2870526) (w 0x8145834e8b880e 0x9945d44e8d86ba 0x373a747c7190e3e 0xe843ca4dcf8602))))) (q (q (q (q (w 0xcf401d810a9d23 0x14c2cc4e93867e 0x11c2cc4e95809e 0x12145694e978086) (w 0x3a6643c847a95a7 0x153c74dc54509a5 0x3a7e3e28c069d3b 0x22e645c86e10f3d)) (q (w 0x3a86157851f0e71 0x3a8e3f2882f03f5 0x3a9649f867d1281 0x198a70ac6a31c29) (w 0xb0c4064ea788e2 0x24c0b74ea9910a 0x3ab629789549d57 0x19c2757c65306a5))) (q (q (w 0x3ac631782050d4a 0x1b3a759cd210995 0x18ac721864109b6 0x4d40a84eb58382) (w 0x9e005802b004e 0xae13e82730e65 0x209275bc7d90fd9 0x3aee0e58eb98fca)) (q (w 0x7e641b882b03f1 0x1cba75ec52f0e3d 0x134a75fc6d90a92 0x3212760c5c70b7e) (w 0x3b0e213842d07be 0x2c2c762c305001d 0x2b645704ec7864e 0x3b261e188dc95c3)))) (q (q (q (w 0x106446d89c313c5 0x16c428b84d293c7 0x13b464e8d1d1d97 0xf0c3b38bf3135a) (w 0x2e52638cc8918e2 0x13b43e38d1d1d96 0xf0c3b38bf3135a 0x3b362978a2c9d97)) (q (w 0x3b3e1a087490cc1 0x3b4608285db1629 0x101c46c840111be 0x22dc50e4ed39d96) (w 0x1f1c76988e70b76 0x1d9c5f989ad09da 0x16c461f4ed58786 0x3b544724c3f943a))) (q (q (w 0x26b427687c7187e 0x30fe1e1876717e6 0xf0c19280e11339 0x3b5464d89c29dab) (w 0x1064269870511d6 0x2fcc13e89ad09da 0x35dc47483c30ece 0x237c61f86ed1312)) (q (w 0x239a76acecb0802 0x26b476a85bb1da6 0x3b1c6ff86109da7 0x172c65e84d1014a) (w 0x32a430a88e7036e 0xc940c18761060a 0x1f1c22383271bde 0x10144d684ed0f02)))))) (q (q (q (q (q (w 0x1edc76988e50502 0x2fcc13b827d187e 0x100420383c30ece 0x3b2c4c48d7718e2) (w 0x30c687859a8c2b 0x14d447188c3090a 0x61c308851f0a5e 0x27bc66b88e711ae)) (q (w 0x23b426885bb0ad2 0x326c47549ef91b2 0x27bc26987051953 0x239430a89c30862) (w 0x30fc37687b71da6 0x35dc13b828111d2 0x2624203840511be 0x13b46388ecb0802))) (q (q (w 0x1d9c1e189ad17e6 0x236230ac7c70832 0x100420388df1336 0x157c52549ef87ba) (w 0x30fe0c3860c97e7 0x31c62b581110b29 0xc6a65ec4e71ca5 0x38b468e4d0f8382)) (q (w 0x1afc32888e89bdf 0x37fe3af87550d7a 0x2d364768b4d11c5 0x38b6140827f02a5) (w 0xc5c18c80191d75 0x124437c855a9ca7 0x348443e4ebb8a12 0xf4a763c46d08de)))) (q (q (q (w 0x29da765c25504b2 0x12343394ed386b6 0x32c73b4ed5840e 0x17642ea887e9daf) (w 0x22f40ff8a469db3 0x3b45584edb86aa 0x3b7e4fe87c09dbb 0x2882770c39b156d)) (q (w 0x3ac0728ee38896 0x119c2af899d0ae6 0x1a843384ee588de 0x21fc439847a9dcf) (w 0x3bae0f88a369dd3 0x2032776c5350c21 0x7c41174eef8d8e 0xd3c69d83509de3))) (q (q (w 0x3bce3f48e989a77 0x78e32581e30c91 0xd3a77ac0ff0b09 0x9bc3204ef78602) (w 0xe6441e4ef984ce 0x1d541a74efb871a 0x11e43f488789dfb 0x3c061d0880c9dff)) (q (w 0x1cba721c44f1c85 0x3adc0324f038f92 0x11dc0838ae89d6f 0x3c16410883695d3) (w 0x8e41094f078392 0x20f445a4239808a 0x3c2e0dc83169e13 0x355a786c6f11019))))) (q (q (q (q (w 0x1092787c6bf0382 0x15742ba4f118716 0x13602684909e27 0x18fa78ac1b90ca1) (w 0xc5a680c6431a02 0x313c3f24f1785ee 0x3c6e2278c969e33 0x3c760de82bd0461)) (q (w 0x3c7e0e184550c85 0x3c860f984771681 0x1f7a791c5550c3d 0x1092792c83703de) (w 0x7c419d4f278592 0x3cae31e83169e53 0x2f72796c35b1301 0x1092797c62b089e))) (q (q (w 0x3cce1d08f31858a 0xdea79ac4491405 0xfc3f44f3785ee 0x3cee41988289e73) (w 0x7ea79ec7cd0f7d 0xb247884f3b9e76 0x313e6278ddc9e23 0x35ba79fc55f1ce5)) (q (w 0x19326b7c7d30b8a 0xc5a257c4b5095e 0x1d0433044b584be 0x3d0e0f88e709e83) (w 0x22c27a2c1ef1ced 0x264e2ed81051326 0x1f7a7a3c3df1019 0xa5c3304f49820e)))) (q (q (q (w 0x7cc7534f4b851e 0x3d362ff8c5e9d4f 0x109451b8219062d 0x3a4c003880a9e9f) (w 0x3d4e13787209ea3 0x15ca4dac44f1369 0x6546bf4f558936 0x3b843a58a4a9eaf)) (q (w 0xf740f38a369eb3 0x3d7607787de9eb7 0x11ec01c803f045d 0x141427c871e9ebf) (w 0x3d8e01e8ed69ec3 0x157c3b68b150b02 0x3d7c0658ddc9ecb 0x21fc403887301e2))) (q (q (w 0x70c1184f678996 0x3a7e2fa8e9e9ed3 0x3dae215813d0849 0x1f727b6c4ff0b0d) (w 0x1f145ca4f6f83de 0x31d436287209ee3 0x132c22b8c969ee7 0xd46ee4f7590da)) (q (w 0x3dde0f98477045e 0x60402582a50425 0x3dee22985729ef3 0x2cdc5a085010de9) (w 0x22d46008e3d0432 0x313a600cc211156 0x154c2cf4c4f88ee 0x16027bec4bf097a))))))))) (q (q (q (q (q (q (q (q (w 0x1f243df4f7f9bf6 0x1de43ca4f818826 0x3e1644985e29f07 0x21e42658f1b08f5) (w 0x33863e48ce09f0f 0x3e262a986a70df2 0x132a7c5c6cb0f25 0x39c45104f8d9ef6)) (q (w 0x3a7c4844f8f83e2 0xbfa7c8c94b126e 0xa1c0fe437386e6 0x134a7c9c22d0462) (w 0x3e5e2de8f958b86 0x39227ccc03f0459 0x6c43e985c51cae 0x3e762038bce9f37))) (q (q (w 0x24fc4798dad1285 0x3e863bd87929f3f 0x734117824d03f9 0x3e4a7d1cf931cf2) (w 0xabc2214fa59062 0x3ea63bf874c9f4f 0x1f9441488251f45 0x39e41164fab8fba)) (q (w 0x3bcc41281f11de2 0x39e41174fad8fca 0x304c5f04faf845a 0x34b25f0c721056a) (w 0x399a7d8c0170936 0x1c827d9c4ff0fba 0x3a7c4964fb5859a 0x3ede4938905126a)))) (q (q (q (w 0x3ee60e0839b0639 0xbfa428c851075d 0xf247cd42ff8fca 0x31dc1e28b5a9f37) (w 0x168429e84d298ef 0x188c31086df0f06 0x35bc1e487650f46 0x3eee0d887d30b8a)) (q (w 0xeba7dec6a71ef9 0xe847c54fbf849a 0x23bc3e28d789f17 0x35e646e88e711ae) (w 0x1bd471e8219166d 0x23ba5fec2c917fa 0x3e8a30ac8dd0c2a 0x18b443e881d1062))) (q (q (w 0x3f0e3c08d129f83 0x24d449789330f8a 0x3e9443e4fc5925a 0x8aa7d2c22d0cb6) (w 0xe447d04fc7839a 0x34b400e822c9f43 0x3f267d8846d03e2 0x3f2e22884671441)) (q (w 0x20327e6c2cb0a71 0x8aa7e7c47303da 0x2ff27e8c837037a 0xac44248ee91166) (w 0x1dfc1b88dc897fb 0x1d0410c86409b93 0x108417d837b067a 0x1d327e9cc85083e))))) (q (q (q (q (w 0x20ec2128fd586e2 0x7a419c83370c72 0x1b3c7e9822f0462 0x185447046cf9e3a) (w 0x3f4e10786729e3b 0x3f5e1fb83fd04b5 0x4c62e4fd986a2 0x4c00c823098bb)) (q (w 0x3f763538de09fb7 0x3f7e27b85010e31 0x237a7f0c44b0995 0xacc41b4c2d985a) (w 0x3f9613282309fc7 0x3eaa61acc350461 0x22fa7f3c01b089e 0x1944326862f0d5a))) (q (q (w 0x126c2368f92917f 0x3fae05a8eb69fd3 0x9841368fed8462 0x3ac0c385d084db) (w 0x2d5a7f7c0cb0c1a 0x24427f8c6a10df2 0x3fce49f89691d3e 0x31ac7f48eb70461)) (q (w 0x1f9441b8829190a 0xf42e887df0fba 0x11b442488829feb 0x1d944d24ff788ce) (w 0x3fdc4248fa89ff3 0x6242114fa988ce 0x20dc11783e71d6e 0x2e4c3f287df190a)))) (q (q (q (w 0x3ff67e188e89ff7 0x3ffe47983c9126d 0x400616082b5106d 0x3f8a801c9fd06ad) (w 0x171447e42bf857e 0x28ec47f4fe392d2 0x1b4c58986510c5e 0x171447b50058eca)) (q (w 0x1ab4326500792ae 0x171448050098da6 0x9c47fd500b92da 0x1f9417b8311190a) (w 0x393e727894aa01b 0xd9a807c19f1d55 0xbcc1ab83530802 0x2c5407d830f062e))) (q (q (w 0x8b2808c22b03ce 0x20dc15f82871d6e 0xe5478b50138fbe 0xdc462c81fc9e2f) (w 0xf9c41b4c5984a2 0x3adc117501587c2 0x20dc0b7808f0522 0x614211838f0276)) (q (w 0x237280bc7df202a 0x238446f9019968a 0x11b424d8fe6a037 0x406e07d901a9fcf) (w 0xe5c3cb501d962a 0xf9c0fe43978ef6 0xc44642822b084a 0x3d041bd501f85ee)))))) (q (q (q (q (q (w 0xc4421650218dea 0x3adc32d81890e9a 0x1092811c2310456 0x3f2c80a877d190a) (w 0x6ec18983150e9a 0x157c763844b1fd2 0x1f7441487e50fbe 0x55c810502581de)) (q (w 0x109c12882190592 0xc5480a8ffb084a 0x32c3ef81bb0626 0xe641c68ff49ff7) (w 0x3fec80683171feb 0x131426d84dd1de6 0x3bc2e890251a5a 0xf469088b50196))) (q (q (w 0x407c64290229ff7 0x3fd418b874505ee 0x15cc7fd81c114be 0x1f942e8876d0abe) (w 0xf407787dd1052 0xa440b74ff58196 0xa240b74ffb851e 0x40367fd822b0516)) (q (w 0x3aae80683ed1d55 0xa2c144819f02dd 0x2c4168428b857e 0x1c6280fc537201b) (w 0x2d27e6d01f1f9a 0x3adc047829902ba 0x1d3432c828b045e 0x226c5c988370242)))) (q (q (q (w 0xf43ef8819101e 0x3fae7f5822e811f 0xdec32d816302ae 0x2ca80fc03d0e9a) (w 0x24a0adc19f02b6 0x86c0ad816f016e 0x407c3a083790cc2 0x3bcc3ef88190ffa)) (q (w 0x8ba049c251007a 0x2d43a68eb70cb6 0x24c0ae816506ee 0xf477987210dea) (w 0xb2c807409384a2 0x19841bc83770dea 0xdea05bc2510e9a 0xdea0abc15d02ae))) (q (q (w 0x55c058816502c6 0x1d0432c871905a2 0x24c10c8223016e 0x8aa047c08f04a2) (w 0x3aaa049cb932026 0x24c13882bf033e 0x216c17b83110242 0x1f7c40c880f0ffa)) (q (w 0x1d3432d822a816f 0x55e1d7889b04c2 0x2a605580a902dd 0x3e9432d8eb70456) (w 0xdc41b5836f0e9a 0x8bc0ad8ffa82c7 0x16b43be88370516 0x6ec189807b0e9a))))) (q (q (q (q (w 0x3b1c2258fe91f96 0x3b42af849b092e 0x1f7c40c87f90ba2 0xf407787dd1052) (w 0x1e64047415b8196 0x22d40dd8313062a 0x1f7c42188190ffa 0x23e065803d1de6)) (q (w 0x213c04983a702ad 0xc5c0b181578fbe 0x1374779808f016e 0x131426384d709b6) (w 0x34842b9815b1a5a 0x32c01e80ef0ba2 0x157c3b685811fea 0x297a047c0ed162a))) (q (q (w 0x3efc0fe40b78abe 0x237c15f822b2022 0x7044278f931d6e 0x1f744148ff5016e) (w 0x23c07680ef0fbe 0x2c540658581007a 0x56e2af876d133a 0x9bc132901111bd)) (q (w 0x2dc0e08e3d0126 0x160401e808f01de 0x1db44ce8b150196 0x1e3c3a641638abe) (w 0xafc31a90110622 0x56c75b8b8911be 0x15cc0e081631f26 0x1f7c3ee8829016e)))) (q (q (q (w 0x160401e808f01de 0x1db44ce8b150196 0x2a475b415b8abe 0xdac1b78a43045a) (w 0x56c17b831718b2 0x20a404781c1016e 0x32c07785d10fba 0x1db42c0803d133a)) (q (w 0x15ca047cb150abe 0x109a054c55f1fce 0x4054642815b871e 0x6143f287df202e) (w 0xaf41cf842c82c7 0x17440c2816302cb 0x160401e80cb1eca 0x58e58a855f0eda))) (q (q (w 0x58c0cfc01b0ae5 0xf44ce80cb0152 0x2c542af876d0b02 0xb2c75b40a9811e) (w 0x2a4047901c82c7 0x2a60f48836811f 0x275414c42718456 0x32141f181e90517)) (q (w 0x112c7e5877d19fe 0x267476385730e9a 0x157c233846d0de6 0x1fa445a87e50eda) (w 0xa660dd81c105ea 0x39ba1b7c1f11bb1 0xdc444d4379898a 0x23bc5a88ff886f7))))))) (q (q (q (q (q (q (w 0x1d943ce86508b5b 0x3964800822a98b3 0x245c2e288f09d57 0x3efe0f4822a9f4b) (w 0x275a7fad01304e1 0x2e8a7fcc0ef037e 0xb242b984250936 0x3fe42af8299062a)) (q (w 0xa6607f8107133a 0xe641c68c8504e1 0xa64138c2f5062e 0x41c7fc87e50fbe) (w 0x86c51b429981fe 0x28dc144822e9747 0x132c3be8cff03d2 0x6ec2b9849b0896))) (q (q (w 0x3fee23382f50abe 0x15cc130849b0461 0x3fec18b8371075e 0x3fee07682f50abe) (w 0x3fec3bc8fe10ae5 0x157c17a8ec70e9a 0xa6452f8467109e 0x1f7c3f4876d0abe)) (q (w 0x3fc083899d1ff2 0x3f3603d8fcc8533 0x1c627f0c2950129 0xddc168874d0cb2) (w 0x396c1118cff0162 0x135c26d84dd1fd6 0xdbc0cd85731a5a 0x210c40c82f50376)))) (q (q (q (w 0x3bcc7758fe103e2 0x1ff42af80ed06f2 0x396480940b18fbe 0x8ac18b8cff84c2) (w 0xde477981f10162 0x4032058c55f05ea 0x18d438c8fed043e 0x39647fdc3710e9a)) (q (w 0x9b403d83af04a2 0x66c22985010a06 0x9c42b98ef31bf6 0x2c40e08e4b062e) (w 0x21e43f2855f05ea 0x210c40c87f90fd2 0x2c607687df109e 0x10941bb83e3106d))) (q (q (w 0x66444182c70e9a 0xe740dd8ec306de 0x3b0e40c82f504e2 0x1ec3bd80a91fd5) (w 0x220c26285030e9a 0x21e43f28ef31bf6 0x2a63ef87f90fd2 0x15cc806c4db0f31)) (q (w 0xa2441b500f9cde 0x157c18a900ea023 0x404c04980a8a02f 0x405c18b8395074e) (w 0x157c17a8ec30336 0x3b43ef88190fca 0x140c8098fec8153 0x37ec03d83950336))))) (q (q (q (q (w 0xc5c1388df51de6 0x2a40e08e4b0d92 0x267407682990162 0x1f9443c87f91032) (w 0xbd47fc87e90fbe 0x41c08280ff0eda 0x24442fa8b628153 0x244a058c97312e2)) (q (w 0x31643178a271af6 0x1d9458986d3117e 0x2d9c3858e4c8533 0x18bc62c450389a6) (w 0x22fe7aa82308ff3 0x48c75b818f0281 0x34b426284c71f5a 0x203c082855f0ae6))) (q (q (w 0x48e08380ff0fbe 0x1db42c080a91e39 0x31662af808f162a 0x326a761ce6111cd) (w 0x1fa445a8ef30dea 0x40761bb874ca02f 0x86431c901f867a 0x32543cb502185f6)) (q (w 0x3e3c11587790c7a 0x1db42c08ef303e2 0x7a41cb8836a047 0x8c411781bd0c7a) (w 0x23ac7de88eca04b 0x11cc812805711c6 0x1604232857d2046 0x41c07f87df0eda)))) (q (q (q (w 0x15cc2248c15162a 0x405a7dec55f1eca 0x23b280bcef31842 0x5025e8c8d917a2) (w 0x10943a6819d1382 0x3ebc0598339066e 0x2542b9849b092e 0x7341338269049a)) (q (w 0x206440787fd117e 0x22fe3f288250fbe 0x1d34642877d1f95 0x126c2258faf066e) (w 0x220c45f88250ae6 0x3d9423387e508da 0x41c2c080a9133a 0x23c58a80ff020a))) (q (q (w 0x502811c76d0abe 0xafc1308263033a 0x1d344e0877d106e 0x3f2c7d781e9066e) (w 0x408c2b9849b0896 0x119c2368883117e 0x2a44ce8f65020a 0x203c2af876d0b02)) (q (w 0x1f9441287df1032 0x23c58a810701fe 0x1374133812284c7 0xf7c696822b106e) (w 0x3dac2b9833907c6 0x41c07f87df0abe 0x157c3b685811e3a 0x3eb2091cb151eca)))))) (q (q (q (q (q (w 0x3fc1638eb706f2 0x26741318123020e 0x157c3b685810152 0x502091c08f162a) (w 0xbec72c833d06ea 0x7c475b80ab057e 0x131426e8ef31f5a 0x3a2a055c7df1a5a)) (q (w 0x48c78e42638f9a 0x157c3b685810152 0x3252091c08f162a 0xdd62af8f830ef2) (w 0x403c0f883ab1f8d 0x34b405584c51ebe 0x48c2b983751dca 0x1604054899d1eca))) (q (q (w 0x1fa443c855f0eda 0x41c07f87e5104a 0x3f42091c08f162a 0x3dac19c83e307be) (w 0x3d9409187df1e3a 0x1db42c080a9133a 0x2c5407f81070abe 0x408471e4467811e)) (q (w 0x30841608713106e 0x1f7c77990171936 0x109c09c86ce8efb 0x321475b83df071e) (w 0x22ac3f282c70592 0x2dc2298c590fd2 0x2a44ce8f650246 0x41c2af876d0b02)))) (q (q (q (w 0x119c0478b1501fe 0x3ef209cc55f0ae6 0x140427b80b70e3e 0x3fc08387e90996) (w 0x1b247b28375162a 0x119e2af876d0b02 0xcf4367c7450f21 0x7a4144863d101f)) (q (w 0xafc6428bff2026 0x2fc42338c132002 0x48c05b81390ae6 0x3fc7b287df0fca) (w 0x1604054899d020e 0x23c58a855f0eda 0x23e2af899d033e 0x254c4a68fc312a1))) (q (q (w 0x160471385728153 0x2542091c55f0eda 0x23da09cc9472012 0x67e8048b130792) (w 0x5f42df860109a5 0x110c65c8127029a 0x23f4488894d0792 0x135c304446792e6)) (q (w 0x15cc06580ef1a5a 0x1db42c0803d0aea 0x23c0918b150abe 0x24d46df89328247) (w 0x135c30548bf925e 0x3f9c2e88d2d030e 0x24d601e801b0196 0x311c45f89eb0151))))) (q (q (q (q (w 0x182c0c88eb68153 0x34b426284d71f5a 0xf47b289351c4e 0x32c2b985810036) (w 0x23c2af876d162a 0x3d8a091c123133a 0x2c542b985810036 0x3fba45fc55f0eda)) (q (w 0x1db458a8581007a 0x6342e849358abe 0x1f943ef82710c1a 0x157c3b68581007a) (w 0x30047c949eb962a 0x400c46f4c018462 0x9bc0f3831705e6 0x38f475a8a4304ba))) (q (q (w 0x62c3058dfb015a 0x3ec2e88c011d6e 0x20a445588790382 0x3922056c03d0fba) (w 0x383a600c9011d82 0x31664ad890b080e 0x32561158e59057d 0x300462c8fdd11d5)) (q (w 0x2da47ee89789803 0x32540f38c0112f6 0x182c0c1819711c2 0x3bcc6fd838b09ea) (w 0xbd40828e4b062e 0x292c3198c47015a 0x348443c80e108ca 0x39c4f587df1032)))) (q (q (q (w 0x2c5401e857501de 0x297c0e0876d0b02 0x157c047857308a6 0x30d471e40ad8246) (w 0x182429a8dfb1d6e 0x3bc0e08a5f015a 0x3484455887901ce 0xf404781230aea)) (q (w 0x2c542af876d0b02 0x132c1ca8f82815b 0x1b2c27b8dfb0126 0x1b245c48a5f0c12) (w 0x34840738879015a 0x160401e857501de 0x157c3b681c1162a 0x3bc2056c123011e))) (q (q (w 0x13dc6fd8eb70efa 0x24d430686090322 0x11547b287e910f2 0x48c0478a5f0ae6) (w 0xf4056899d0196 0x2c542af876d0b02 0x2b649a88be811f 0x250c37089fd1729)) (q (w 0x1d943c08d130f3e 0x1f143e1896c8247 0x24443e18c068c17 0x40223bec93f12e6) (w 0x112c18b90070372 0x1f9464284cb05ee 0x5a408184230fd2 0x112407380ef02be)))))))) (q (q (q (q (q (q (q (w 0x108e2ef85e101da 0x24d6225846f1f95 0x2d6c50e837d13b9 0x1e04589900904f2) (w 0x27ae49a858684f3 0x39c2af85df0846 0x1c0432f90048847 0x194439a86290dda)) (q (w 0x129c15781b90a3e 0xec01a822f045a 0x1d943c0857f0ba2 0xc4c7f44c018da6) (w 0x16a43ee874d1052 0x161c49a8ec708de 0x9e480384231802 0x174c2af8b130716))) (q (q (w 0x11243c080e701de 0x23a4091900b01da 0x48e07685d30c16 0x108e4858c071271) (w 0x9e42118c0113d5 0x11242e9855f0f86 0x60428d87c08847 0x1df421188ec93d7)) (q (w 0x15cc09185db0baa 0x3bc07685d30abe 0x40c690412381ce 0x112c49a84cb0b0e) (w 0x17842ef80e70abe 0x1db409188ee9803 0x243a091c08f133a 0x3e6261ac93d180e)))) (q (q (q (w 0x40c2c38c598072 0x17842ef84cb1a42 0x301c46c4c958abe 0x174c2298c9511be) (w 0x301c48a4dfb8382 0x37ec2b94e279286 0x244a6fdc55f0c16 0x250275ac7c31812)) (q (w 0x3c8475a8c071812 0x15cc2298ed90fbe 0x176c2e9855f0f86 0x3bc3b68dfb11da) (w 0xd41164c0981ce 0x302660488ee9bf7 0x37ea75ac08f133a 0x316662c85870076))) (q (q (w 0x2e52091ceb50245 0x401a6fdcf9107e6 0x30047fe8fe304f2 0x112407685d31bf6) (w 0x23b42b98c4711de 0x108c7134dfb8abe 0x174c2af877d0ae6 0x37ec2ed85d511de)) (q (w 0x267407680ef01ce 0x3eec4744423988e 0x1f7c453477d91ae 0x108c6048574914f) (w 0x157c3b6808f0246 0x108e26d87208247 0x37ee5168c0989ae 0x177c0778f611802))))) (q (q (q (q (w 0x3ad62af85731c4f 0x272c3de838b1b79 0x36f63b282c90f02 0x17147d28e9f11e5) (w 0x239a61acc351b7a 0x3b42e98c350f8a 0xb2475a88ef1fe6 0x2e6c21184ca986b)) (q (w 0x1c8426d8ba88847 0x6ec18a842d0c0e 0x3d842118d2118b2 0x1db42af85750592) (w 0x36f62af85730baa 0x157c3b68575186a 0x2f3a61ac123011e 0x24fc4a68eb58802))) (q (q (w 0x3d8c3b287a29ec7 0xfcc5e74f658f02 0x22e27d2cf911f33 0x2e5420089fd1c9e) (w 0x171449e48b98f02 0x22e47ff88f31eca 0x177c6008a2d09aa 0x174c3b28fa50bc2)) (q (w 0x252a45cc0ef01da 0x15ca727c7c70f8a 0x23bc4748e4f1172 0x22e6387855f133a) (w 0x3e6449b8c071211 0x3d943e388e09ecb 0x3e6602b822e9ecb 0x176c47785d31ec9)))) (q (q (q (w 0x48c047876d1172 0x1df447348b9986a 0x30d617b80928efb 0x38f42d4874d0d86) (w 0x13fc77984cb0c56 0x114c64a85d10b0e 0x348407380ef089e 0x157c0e08c59133a)) (q (w 0x48c45c85730eda 0x129a091c08f0abe 0x13e41bc83df1746 0x22642f1889b09fe) (w 0xdbc43e874d0b52 0x1db445882710376 0x39c3ef87e51a42 0x157c17a8df9133a))) (q (q (w 0x7c477948b99ff2 0x30042c38ba38682 0xbd42af81050bc2 0xa5c37a4f6581ce) (w 0x220c0f88eeb0cca 0x16a47ba874d1d8e 0x157c17a84c9098e 0xddc44d4fa5916a)) (q (w 0x28dc332887d0e9a 0xdec3a64fad85ea 0x7c410d887d062e 0x14141bc84a71f5a) (w 0xbd42f184ff09f2 0x393c3df43799132 0x254c79e896e86f7 0x19941ee86ed06f6)))))) (q (q (q (q (q (w 0x3b1c44181f11dd6 0x131c2d48f750e9a 0x34842e983790992 0xbd47b280e70fca) (w 0x1db445c85730abe 0x37e47fc808f133a 0xde6091855f05ea 0x3eb419c82190849)) (q (w 0xdbc23d86f30b0e 0x36f413881bb062a 0x175445a88790fca 0x34842ec85730896) (w 0x39c3ef876d1db2 0xbd46fc8ff9133a 0x15fc5d1437b8abe 0x4e609c894c8de7))) (q (q (w 0x24445d3840708cd 0x67c7ce8b2a88cf 0x67e07d813908ce 0x101c233c6f90f75) (w 0x254c4bd8b6512f2 0x2cc38e8c47033e 0x28dc0dc821b0432 0xddc37b8095062e)) (q (w 0x1ddc44d825106e2 0xbd4198887d0e9a 0xb2c0cb419f916a 0xa5c37a8bd50e42) (w 0x67c0f88eeb0cca 0x13741bd86f30b0e 0x112422584d709b6 0x175476c84d50ae6)))) (q (q (q (w 0x1fec1bc85db0bb2 0x1f743ef88b5102a 0x3b40738d210fb2 0x23c2e9899d01c2) (w 0xbd46fc876d1ff2 0x3f320cfc1230abe 0x9b403d8fed043e 0x1f6441f87f70a6e)) (q (w 0x14e4165871a8437 0x39d404a821b0e32 0x1fec0e08e4b03d2 0x66c22784530fba) (w 0x290a04ac7d9102a 0x25210dc1c119fe 0x132c2d4874d0c6a 0x86c22988b5111a))) (q (q (w 0x2562af82f5089e 0x9b403d8ffb075d 0x25427c85070a0a 0x3d940cd821b03d2) (w 0x157c17a844f08a6 0x1fdc69080ed0382 0x1f64425883f102a 0x1ee2af857301ce)) (q (w 0x9c403d8f7b1db1 0xc5c07387e50fbe 0x37e40cf81c113ae 0x1db409182f51ff2) (w 0x1b3203dc08f0abe 0x48e26580959ec2 0x203402e8c851955 0x1f8a0cdca2d1092))))) (q (q (q (q (w 0x1b3411788a50562 0x161c6d480350076 0x66c27f84f90a0a 0x17447f485868337) (w 0x1e5c26d8c951a5a 0x1f7441483110e8a 0x3bc2af831318b2 0x157c3b6857301ce)) (q (w 0x136c091419f933a 0x32147c18df50f32 0x48e455839d182e 0x3b1c10dc5a90e99) (w 0x30042e88587126a 0x87e2af80e701de 0x9b631786f91dcd 0x1e62138c4010f79))) (q (q (w 0x57c05a4313862a 0x8ac03285870522 0x24c8098f9308f6 0xc5c1ca83a71076) (w 0x1f943b685e30626 0x1f7441487d90fda 0xe540ab8ef28127 0x17448078587062a)) (q (w 0x136c26e80930bb6 0x115c26284c709ae 0x21e444c8123043e 0x292c69087e510da) (w 0x157c0cf80e701de 0x66a049c99d0eda 0x305c7c1879909b6 0x399a0abc55f0eda)))) (q (q (q (w 0x3bc51688471802 0x400436687988337 0x18b4454874d0ef6 0x115c432886b10d2) (w 0xec253822f0cca 0x13e42828587006a 0x6ec077819b09fe 0x40342af8c59062a)) (q (w 0x24c62c83151f06 0x26743b6855f033e 0x1b320cfc08f00f6 0x11bc02e88a914f6) (w 0x1e6426d8a2d1092 0xc540cf85d90baa 0x3bc0498c590376 0x157c047807b133a))) (q (q (w 0x4242c340938eda 0x132c40584ff0bc2 0x3bc2af8d21000e 0x24c2b9410981ce) (w 0x1b2c61a40938abe 0x3bcc3158e3d0e9a 0x297c26485a90b0e 0x39c64a81090ba2)) (q (w 0x305462c899d01de 0x157c3b680930382 0x1992049c07b011e 0xc54755419f83e2) (w 0x1d3443e8f8303e2 0x1f7c3f285a91f4a 0x26746908ff901ce 0x1db42af82f51bf2))))))) (q (q (q (q (q (q (w 0xafc7df883a843f 0x1e640cb8315072a 0x135c26d86111bea 0x226417a84cb0bc6) (w 0x88c04a87988523 0x131417a83170376 0x28dc144822a812b 0xc541d3883b03d2)) (q (w 0x21f43a6877b012a 0x141422b84a7033e 0xa4426284ff09f2 0x15cc0918f65043e) (w 0x1f7c43688ab102a 0x39c69087d90fca 0x1ec525808f133a 0xbd46fc876d1ff2))) (q (q (w 0x28da04ac0930abe 0x20ec0f48a430512 0x39c1ca83a70fca 0x2540e089d7062e) (w 0x24c17a8ff91bf2 0x1ee2af876d00f6 0x161c3b8849b1f45 0x239c72b88ec8127)) (q (w 0x48e03d8f1c812b 0x209210fc26b0461 0x129c7d7845710d6 0x13e42c380350076) (w 0x161a148c00109fe 0x11bc02e8faf0076 0xa444248a2d104a 0xf747b543778002)))) (q (q (q (w 0x170463684d286f3 0x1f147e289330b76 0x9bc5d4437b925a 0x36a4212871b09ae) (w 0xf74376837b0592 0x1e043e287bd0f72 0xddc510437b925a 0x24a1d7c5df0bc2)) (q (w 0x24e0658825105e 0xebc5b58377145a 0x14de2ef85e10036 0x250a379cc9311d9) (w 0x1bcc49f893904f2 0x157c29b844b0c16 0x1fde22488ef0ba6 0x1fdc1648c090a6d))) (q (q (w 0x1db42f085df06f6 0x157c47785730ba6 0x301c649891486f7 0x17447f385868fef) (w 0x241a3fdc01b0abe 0x182c3fb8943194a 0x23c23fbc8ef1f6e 0x1e0474f87bd06f2)) (q (w 0x1fec69648158f8a 0x20fe1ee8ada9053 0x205447989071ed6 0x1e0447387c5141a) (w 0xdec7db87f70592 0x9c21bdc8ef0ba6 0x1fde49389290f02 0x1fdc40acc2d11c1))))) (q (q (q (q (w 0x174c477837b1c9e 0x24c3fd437b81c2 0x6c22583771092 0x3f6c6fd80938abe) (w 0x6c0498a2c8fef 0x1ec1bd808e9097 0x1fdc2b9437b933a 0x1f0c49489330592)) (q (w 0x24142098c07179e 0x176c2e9855f124e 0x1fda435c5d50bb2 0x174c37987f78592) (w 0x1bce2ea85d90bb6 0x18440c987f71f3d 0x176c379884b09ae 0x157c2b985d50bb2))) (q (q (w 0x21ac40a876d10d6 0xdec47780e10eda 0xdee03d808f133a 0x1bce3e987811d15) (w 0x289c3fbc7071c99 0x2c46898977102b 0x1e043d1879f04fe 0x344c4b6486b8ece)) (q (w 0x1e04305886b12d2 0x22e6350864890d7 0x67c43582c91ec1 0x24b62e984ff0a0a) (w 0x253a56dc0ff1759 0x1d9c4d689cb102a 0x7400b822c902b 0x39da4d6ce710fd2)))) (q (q (q (w 0x2cae1648fdb1ed6 0x24bc498826d1265 0x6c49a8ef2925f 0x7bc0f885731267) (w 0x161c1f28aa515b6 0x3c742af876d020a 0x2d964ce85e10bbe 0x7bc5d1c0391f5d)) (q (w 0x7bc5d18586974f 0x2e8e40f87dd020e 0x1c825d4c07b11b9 0x1dc44358bad8592) (w 0x7c423d4c01892e 0x21945d389ad10de 0x131c7ba8457104e 0x1e7c35e8c009813))) (q (q (w 0x25da600c7810ece 0x6e414c832d0ff2 0x2cac118825d0162 0xccc0f48c851076) (w 0x1d347d782f305f6 0x1f643f2887d103a 0x1d9c070876d0fd2 0x1f143c0801b0892)) (q (w 0x2b6c41f88f08533 0x2834600829901ca 0x11bc3b687810f8a 0xa6624d855f0ee2) (w 0x1c8411886bd1e29 0x32245b143338592 0x18bc199860b12da 0xa644b4890f12d6)))))) (q (q (q (q (q (w 0x302424b87710936 0x174c2af876d0afe 0x16a400d84490ece 0x1d3419a8b2a8533) (w 0xcce065887d10d6 0x1bb43a48c370f7d 0x1fe60f8819f0cc6 0x2d7c41fcce316cd)) (q (w 0x1944326862f0d72 0x9741dd879d0162 0x8ac0dc81cd065a 0xcdc19a8c851656) (w 0xccc3a682f305f6 0xcc43e287f910fa 0x11243b3841901c2 0x1f6440e87e50fd2))) (q (q (w 0x2c63c0801b0196 0xdbc390826b0455 0x182c3a484a10592 0x7c43fc86631f5e) (w 0x286c32843358036 0xbec19b86df190a 0x25ac3a685cb0c5e 0x25a419a887d0666)) (q (w 0x1d9c04785d30162 0x4dc3f287e90892 0x1f6440e807b1d02 0x1db42c381070196) (w 0x34b424a801b0abe 0xa642c380cb020e 0x1db426385a50b52 0x6c03d808f0abe)))) (q (q (q (w 0x39a4225847a8163 0x3fc738858703e2 0x224c5d18875000a 0x1db405885e3111e) (w 0x6c03d808f0abe 0x13d4761892c8163 0x2d944ce876d0162 0x2ea4047807b06f6)) (q (w 0x2c6477855f0ae6 0x393414cc70509a5 0x239c199c5c111d6 0x1c7219ac92f10d6) (w 0x20dc19a9001043e 0xbec0f381e91cea 0x21f440e874d1f5e 0x126c3f487df0fb2))) (q (q (w 0x16a4604846f092e 0x223c45685e30b4a 0x87e2e9855f1746 0x87c56d83dd1729) (w 0x87e727801b0ba6 0x39c40038c091f09 0x87c0f884770ee2 0x87e00d855f0afe)) (q (w 0x2a63c083330151 0x73413482670281 0x67405490010456 0xcdc7d7806111ce) (w 0x16ac696874d05f6 0x178c26385a50b52 0x205c447887d103a 0x2e8c3f487df0fb2))))) (q (q (q (q (w 0x1fe406581071d02 0x174c2af821f0b0e 0x24a2054ce4f0036 0x20520cec9050de6) (w 0x1fe4473819d1cc2 0x393c05484f509fe 0x18bc45c40a98ba6 0xafc12f8bfe833b)) (q (w 0x3d7c17d8821181e 0x24d46fc8c59174e 0x157c5d188711266 0x2084800421f8036) (w 0x37e45d38f5f05f6 0x2e8c499893510e2 0x15ca199c01b0abe 0x2d943b6855f0152))) (q (q (w 0x1e341bd899d0162 0x2a610b808f00f6 0x4e219ac2fb0e99 0xcdc11581b9184a) (w 0x407a09cc76705e6 0x4e43a6436f85f6 0x3adc1b7889b057e 0x1f7c3f4878d1f5e)) (q (w 0x8c209cc7d9103a 0x5040c88eb705a2 0x27041278371039a 0x7a419b874d1136) (w 0x20443f4878d0272 0x4e63ec881d000e 0x1c64390828d0ded 0x112c26d84dd0272)))) (q (q (q (w 0x21f4265858709ae 0x176c73b87e91266 0x23c05485d50bb2 0x22b4420844901c2) (w 0x1e341bd801b1746 0x1db42af821700f6 0x161c199821e8273 0x1db42af8139020e)) (q (w 0x17643c6837b00f6 0x85c04780a90baa 0x24147ce89288273 0xdc661c874c85a3) (w 0x21c443c888110c2 0x3fdc80e8fa88de7 0x7a4379847b0896 0x3347388adb0b0e))) (q (q (w 0xb4409c800501fe 0x174c03d876d0abe 0x17642ed878d06f6 0x85c04780a90baa) (w 0x1d2414b833c8273 0x7c40cf86630dea 0x3adc0c8861085a3 0x176426584d70896)) (q (w 0x39dc04780a90baa 0x1f6440e8faf135a 0x1ec3b68e7115d2 0x1e341bd801b03e2) (w 0x157c2b98139042e 0x9cc55f0aea 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,7674638256168252850309),(19,544759510679549850211432243333),(21,8892402627796626940069),(23,112163609419941),(38,1035941177416278159),(61,756661917841793065),(67,4462669916623847844076646281920645),(71,756661918311833641),(73,88307583796793063756702975854234442854310578865029141),(74,77379443800614570726129760),(81,113260906021007),(84,9334520930640304201769),(85,88307583796761754621664619201965478567462199508385796),(86,3579091736497005953045),(88,415985333737669005947242553385),(91,6778708041),(106,837771247731761301),(132,2393559569042402349379250429272070),(145,6198664512300646924329),(149,9224371956933029240979),(156,9334520930639700033577),(171,1393938148990080048393001680256567389678788612),(173,292768064599228445),(177,279796211351214582156813713412),(178,292758717542432797),(205,160629894483976823965189721367753957744661),(206,9003096605238333579460),(207,35667370430758767548620841),(227,454892702778163205),(241,604186074354943536044875022504),(252,17531416839961858464342022),(269,4353873006391846387762),(271,48548009361724964306642607187139884979156387643168856291483492370),(284,1035925232752582793),(286,73751411787513494880026761),(297,220455974060076),(305,137454054547615),(310,132506655170726),(312,1153058958460068023),(316,77380587593330983391797444),(317,4624934140076169162931527503552660),(325,292187097019033137788999819302),(328,1315885540795222867401556191796951071764848647),(332,131407143452876),(351,1783457341564592145),(360,7423654102639543060800165913223209),(380,18135842856281024290144260),(383,17531416866987303042596868),(389,9335151503865019850899),(390,120411020517574),(393,563009330606284821),(399,73752924623204367514050724),(402,846777897163456660),(407,828761848849604741),(409,723422461428327074648271767399538615949228350344125390866),(410,4501537032622733484087),(413,34088551759894),(417,105007051751446),(422,105014636109975),(439,4353872999242873102374),(440,6450098437432210679411619372843038),(441,14905252968024146075666),(442,4612109406825978503189),(443,1315885540795222874830707695464215449885286407),(444,860223266177130517),(445,50779459684774047973294121),(451,140752388055195),(459,68726724976669),(471,10779734350194465729753547416247927484652175114244),(476,103915996954781),(490,9298023808193998979227),(491,1135012671898681500),(493,3984965149811403989012),(503,1432179870104207390),(505,106115690315806),(506,14757679017633627095070),(508,9445732870971788091549),(513,4353927054535982620742),(529,1010193228048634083570570797104),(540,1139516820946346144),(550,4169432590550513066057),(563,1153058959735447742),(585,591805464962424588981524570308),(599,8707894637619850805385),(602,270245118056210477),(613,224306412503116),(638,436900846203305999),(641,633901772974240078190685290655),(654,71939277553794800009076881),(667,10779734350194465729753547416247936497899415003157),(705,51682885550102),(708,1153060608667254972),(723,6376087572),(726,1031445273900335228),(742,138553499295900),(744,1992383480595044417540),(760,1013428127148531847),(764,1139531116677685405),(773,141304223629408),(778,12953026612),(790,213861857525859),(806,1062977070777794724),(809,1071984270166614182),(834,4353940564784773193801),(859,1049465172316979241),(868,8389435469),(871,8389492787),(927,531454996156563478),(952,463918595878494230),(958,76472749408870452182122524),(959,1819522427433730106),(978,972895731106570438),(980,35667149065308140458000406),(1004,213856219611140),(1005,67102393472023290916814995),(1006,216055242866692),(1007,218254266122244),(1008,3557064724),(1009,213858904293420),(1010,222652312633348),(1011,3318039),(1012,224851335888900),(1013,486445941139333188),(1016,3252489),(1017,3318025),(1018,3350793),(1019,1139537714419056815),(1021,1315885538634781116665482670286118048858521606),(1024,3252501),(1026,3318037),(1027,3350805),(1030,3320765255823988736044),(1031,4612217502561206722598),(1033,3318043),(1037,3318049),(1039,3219749),(1040,3252517),(1041,3285285),(1043,3350821),(1044,88307583796782172394447370399465327840577795177627652),(1045,3252519),(1046,3285287),(1048,3350823),(1049,216057927548972),(1050,14646976032994075500562),(1051,217707194990636),(1052,14757656497436332810258),(1053,222105241501740),(1054,224854020571180),(1055,9445858998152183775391),(1058,213861052039244),(1059,216060075294796),(1060,222657145061452),(1061,88307583796793063756702975855141137219021550746058773),(1062,3219773),(1064,37479061866046405432672284),(1066,3350845),(1067,3187007),(1072,3350847),(1073,73752924623199417563848764),(1075,3219781),(1076,3252549),(1079,3187015),(1081,3252551),(1082,3285319),(1083,3318087),(1085,218259904036963),(1086,224307217989731),(1087,217709342736460),(1088,216060880781411),(1089,222108194734179),(1090,33853243727977340482420752),(1093,3318097),(1098,3318111),(1099,3837377668281373466665),(1102,1769982831532654650),(1103,1134992872366907445),(1104,125357748199465),(1105,72846230253995843654844549),(1107,200662080077828),(1112,391848905400533023),(1115,123710025187532),(1117,32989040254996),(1118,828762948696899734),(1119,423386197218525205),(1120,9445818463007429943472),(1123,711647912471830561),(1165,8523260544995784310824),(1170,1080989266169634856),(1177,2069028635076556340179292817342470),(1178,3320805786572240232466),(1214,292766964819157021),(1215,463924093772251215),(1216,855785096552554646),(1217,6936804533563372576901),(1218,64877494984726),(1219,8389492804),(1220,12953575596),(1221,69823140833611887920095368),(1222,77380587570808034835013782),(1223,140753462083795),(1224,544759509646406076895413289100),(1225,436896996973273119),(1226,123710025089228),(1227,15101321420),(1228,531458844581601302),(1229,391847256133115935),(1230,712724),(1231,56826191963905616159858828),(1232,1013428127551529110),(1233,1035932930072174726),(1234,1139544860908855484),(1235,8892186424225972928654),(1236,3505286745255513260062),(1237,1139544862318362812),(1238,8295797713178085907367099583741958),(1239,1139534415548293293),(1240,105015844110495),(1241,828762947891486870),(1242,468429892154368036),(1243,828762948696793238),(1244,101709120978984),(1245,1040457421293019305),(1246,8338387735762541396008),(1247,8560329705974398525606),(1249,101716972797992),(1250,1153060609204256956),(1251,68010268698602297154412704),(1252,1013428127148458119),(1253,1139544861244620988),(1254,9334908288592877338778),(1255,1026943867390058592),(1256,837769048171552933),(1257,106115355779241),(1258,531454995955310607),(1259,30240126828564),(1260,972895730300870806),(1261,9445872508951536042172),(1262,132507191689388),(1263,7932928714643804070023),(1264,9002857885867424587923),(1265,77380144655278989490167848),(1266,968384434159108228),(1267,6936804533563641110676),(1268,77380587593332633128796335),(1269,75566055012632637669105814),(1270,9445818463007362384041),(1271,106115690586165),(1272,105007722922016),(1273,105015844151461),(1274,9445872508950931939516),(1275,9445872508949925167261),(1276,16107995241),(1277,8781695141206178586793),(1278,12819292332),(1279,125352715100269),(1280,1153060607593250925),(1281,5839028244),(1282,1139534415481462938),(1283,77380587521269540660576461),(1284,4563820564),(1285,8523301086745796616327),(1286,9445872513899069612189),(1287,140753931845822),(1288,53198639728292136364343429),(1289,130856783601854),(1290,9003029041897000100018),(1291,45633759518740),(1292,86867928686625),(1294,140754468847838),(1295,109960826789897),(1296,3320765255821304053764),(1297,2140029502323630850052),(1298,623995533130310267332200071364),(1299,139100905971886),(1300,75867068878839691840135316),(1301,32989040255012),(1302,30226466255621554296102916),(1303,37783101313563761207377956),(1304,968373436358566035),(1305,76473561146694288360972484),(1306,9335097462319832735908),(1307,531458844581601318),(1308,62871706505693199774892168),(1309,139100905914525),(1310,59380608049220),(1311,9224471039422762541239),(1312,9003074085041039229010),(1313,3837377660034230853670),(1314,4169419059958408093734),(1315,100617327853740),(1316,9335151503865624019122),(1317,5503361053),(1318,1026930679088717888),(1319,3837314623934776664072),(1320,9445602264932789231649),(1321,633898146676441616215547707565),(1322,9445818464106941382829),(1323,9298244508218461790415),(1324,16845750444),(1325,563017031214440493),(1326,508960090515300369),(1327,6778667081),(1328,14026547232),(1329,15905824890),(1330,9445602263833211363488),(1331,633901471333153050184327233708),(1332,67102393593621030745907350),(1333,16845873277),(1334,554007629043908630),(1335,1026930678283411508),(1336,1026930678417629238),(1337,68727664648261),(1338,1220676),(1339,9002857885867559002276),(1340,1040433780048076967),(1341,4169401049959085973512),(1342,125357747904517),(1343,8449437548707872874653),(1344,35667370430758767011749926),(1345,137454927200319),(1346,8389492756),(1347,4612172464368527114300),(1348,106115557138606),(1349,8389287996),(1350,8389165116),(1351,508962288599375942),(1352,990912328638914717),(1353,73753035317191154129543332),(1354,37386952409108),(1355,9002839869819446468756),(1356,9335097462319832473764),(1357,7121298997547969544253),(1358,130856582103199),(1359,14966071328),(1360,927853684095951003),(1361,9224227824150620070042),(1362,391848905400434719),(1363,140754468847806),(1364,1130533811484336284),(1365,1126030763625996447),(1366,62870636653085369849487502),(1367,8389099571),(1368,68723503702036),(1369,130856783405215),(1370,391858252256043030),(1371,32988906012701),(1372,4353724365611360108575),(1373,68727664943205),(1374,292766963879641105),(1375,7084252354570109820981),(1376,9445818464106941358256),(1377,113260906135695),(1378,9445602261634590703761),(1379,62870636662092569238446216),(1380,596759340850327303037004316812),(1381,117658348609669),(1382,66497856833787026402869393),(1383,8523413684433733386406),(1384,5192891141994123632034088530215056),(1385,8523409192380991725769),(1386,972895730301067411),(1387,1126023616330735799),(1388,106115557081245),(1389,531472588946726931),(1390,9003074083391569952837),(1391,73752887558569537844977832),(1392,77379554359465331444269213),(1393,896317493198864519),(1394,828761847171096613),(1395,5192920848324896149784143588851868),(1396,35667149065317486306836487),(1397,8781695141208258961583),(1398,1085473625417883808),(1399,77378373727311667630702749),(1400,9445872513900344737901),(1401,77380144799408473029337248),(1402,77379554476576516559077533),(1403,901257829432703996034072281156),(1404,4169432575156343152648),(1405,4169432575156343349265),(1406,77378373727311667765043360),(1407,9445818439364641202336),(1408,8523251547150365376687),(1409,77378373745326616365760657),(1410,75564874335441879278280861),(1411,869295895434641574),(1412,12953575478),(1413,846777897163235461),(1414,9224412490427845296295),(1415,846777897162416149),(1416,126457259827241),(1417,9445872513900143747260),(1418,6308945942),(1419,594283158540450264216363139238),(1420,1022420481855627428),(1421,1022418282630906004),(1422,1153058956312453295),(1423,77380144857962415681773744),(1424,1013428677844189334),(1425,3837283095438514528273),(1426,9445818460806728720560),(1427,131956697014313),(1428,9261364533069014925476),(1430,67102393539577835217404049),(1431,8449437547608159715461),(1432,1076461478293684399),(1433,9445872480361213518005),(1434,828762948898250902),(1435,4353927054535982620710),(1436,1013428677844287638),(1437,137453853196399),(1438,9003029036947452944562),(1439,828762948898226326),(1440,56631627399206),(1441,131951059410985),(1442,106115154485398),(1443,132507124637873),(1444,6494006103054195196039),(1445,10470203527),(1446,131954818285649),(1447,1013428126611865759),(1448,139101174472878),(1449,1153043558652370966),(1450,140753461821619),(1451,1071984270167023814),(1452,9297978754048064987190),(1453,1153054010657718444),(1454,9298194926832661831741),(1455,77380587507742247090569374),(1456,309519165997544756919897989124),(1458,37480205681270916871692319),(1459,1153043562075881631),(1460,1135032463845720133),(1461,1824010081726464031),(1462,508942496181780497),(1463,1080989267109158966),(1464,1026930676807311390),(1465,131956697792617),(1466,1026930678417924150),(1467,131956831232101),(1468,7379517371482253041727),(1469,391848905400557599),(1470,562985691240456221),(1471,508966136420106257),(1472,1085494518957400233),(1473,1085494519158726825),(1474,454896551270432809),(1475,9002857885867424759941),(1476,563009334029361188),(1477,373841655125557252),(1478,4169432588350818648072),(1479,828761845627920457),(1480,37387422310420),(1481,31131979875570177766735876),(1482,140754468716734),(1483,752158315597078564),(1484,106115355779217),(1485,1837530776884428881),(1486,463926292258414633),(1487,53332421115935),(1488,815247201609703581),(1489,534943489022271305158343104555215197716484),(1490,508942496047636512),(1493,7315496980),(1494,4169450606598088564777),(1495,7932969247590541836447),(1496,968380035039142047),(1497,5963285945831363328468749115490310),(1498,1153060607257723039),(1499,9002880406064719110308),(1500,1080994217999442092),(1501,37478951172067865758367772),(1502,67103315944335515105501319),(1503,139102650900639),(1504,7084274891259944075280),(1505,3837386691973973729321),(1506,77380587633871627382005948),(1507,972895731106570441),(1508,36059670601442674507880189687623368720),(1509,4353679326865501896711),(1510,62871559003799854209179781),(1511,139103120662718),(1512,8301904131263285821470),(1513,869299193969549462),(1514,62128917159968),(1515,4169450606599095320655),(1516,7932964725840985636894),(1517,7932996253789706584092),(1518,563012082607079492),(1519,19345063877848428137775132),(1520,2535581007550171711621010968354844),(1521,7121289990349184696480),(1522,563012082808430628),(1523,61964864639088882328150149),(1524,175375997321260),(1525,2361467000100271521822),(1526,2361467001749538963486),(1527,8389099579),(1528,8389091357),(1529,5838905373),(1530,1153060607727509676),(1531,73751559392992931148497044),(1532,9445602263833278406813),(1533,37480832969667857997201452),(1534,11327953574855458891011099371614608005430279217158),(1535,33852284393686771224117264),(1537,9002880406064719110292),(1538,139104396099806),(1539,1153060607727427743),(1540,10779734350193801115745750229145236469480161615876),(1541,139104395968702),(1542,1085489568940482741),(1543,30239858483222),(1544,4353679326866038972454),(1545,8389009453),(1546,68726456885325),(1547,8389140539),(1548,563007134804615245),(1549,8892199941621991858333),(1550,1004420927289032734),(1551,4353900032388126400519),(1552,4353900032388327940143),(1553,1135039613288546406),(1555,486445941273698340),(1556,454906444660129796),(1557,35667149065323536439697440),(1559,1153060607257665695),(1560,77379185420047264759857182),(1561,1135029716073283614),(1563,860252403705200678),(1565,9445818460808339390640),(1566,486445941273698372),(1567,53332622434333),(1568,9445602263833815474352),(1569,200664764760108),(1570,307042983687456031321362907180),(1571,141295566585920),(1572,1153054011261960382),(1573,8781695141208057897161),(1574,1085494518957662409),(1575,56631627538439),(1576,1135012121739755550),(1577,1004420926617862174),(1578,1139543211305844895),(1579,108312969494662),(1580,35667148993257142550298631),(1581,562985691508899871),(1582,468396903785209861),(1583,76171551048213166906933438),(1584,60480052568102),(1585,8892199942722308931744),(1586,7932955736241568268447),(1587,57181383303245),(1588,563005483389517861),(1589,35737282273297),(1590,1153060609002840271),(1591,9445872510601608528045),(1592,999917878961954963),(1593,1139543211641372853),(1594,8389271629),(1595,77380144785885028085391517),(1596,33853944789827131569438764),(1597,626470504595802700874704461969),(1598,179776191578188),(1599,619041958920279965994392551591),(1600,9445818460806795624557),(1601,1085494518957547686),(1602,1819489987478298665),(1603,8892375605650314944687),(1604,139104395632813),(1605,4219251282054889266484086431613062),(1606,8892371097102147199126),(1607,8265141262350749859990),(1608,130857119236286),(1609,1139543211775549621),(1611,745540),(1612,76473561164703735578198173),(1613,495452590638030889),(1614,132506050896044),(1615,9445818460256838688944),(1616,1085494517548261569),(1617,9445872508951535780027),(1618,9445872508951065960607),(1619,1085494517078286505),(1620,1035888394213187625),(1622,9445818455307022860447),(1623,68727664549917),(1624,1004420927825969182),(1625,1026943325016195102),(1626,968375087236792479),(1627,4612194982366664065072),(1628,132504104681649),(1629,9261364504478491115668),(1630,1153060606586691772),(1631,999917328869679127),(1632,563012082808430660),(1633,981902929958609095),(1634,72845455265533976401526924),(1635,1837530776884428832),(1636,70125667467949770584162437),(1637,8389492827),(1638,563012080190726176),(1639,8560262142083443769477),(1640,70126110225837986101665990),(1641,12684599404),(1642,9445858997602965242062),(1643,9445872508401847353550),(1644,7969916788280344584325),(1645,8191327264457543311495),(1646,8523395679932774531204),(1647,968375087236817055),(1648,72846562326919316090642577),(1649,1153058959734988959),(1650,3837359659931050475552),(1651,15089670863666976956420),(1652,292185285143143903719556767776),(1653,4612154448320548937801),(1654,12027664488512367419431),(1655,277331515718200808123054522372),(1656,277331515718227831920043532349),(1657,463906499438460975),(1658,4353895502396998729735),(1659,4353900032388126875727),(1660,896273505820680260),(1661,436893149621911583),(1662,7010591510958326538409),(1664,722988418740655753939327975428),(1665,67102393314367063764467750),(1666,563017030878896181),(1667,1076486768202145926),(1668,1076488417469587590),(1669,122608969900183),(1670,53332622712861),(1671,454892702778335252),(1672,9445872510598051635365),(1673,9445872513900143747292),(1674,4612194982366663966780),(1675,132506654875825),(1676,468429891483254792),(1677,77380144830940816776732848),(1678,139104194404542),(1679,508960090515644448),(1680,224853684822022),(1681,9445602263833815384224),(1682,70124486732196270763475077),(1683,51682885427231),(1684,126457260343401),(1685,604184865318294815096062640276),(1686,30225949719762040749342724),(1687,62870636653085369849487496),(1688,58337681387912967379746973),(1689,73753367372096930460377261),(1690,9003074085041173471396),(1691,10219933115482406223945),(1692,99516339626118),(1693,69520245219352135872135336),(1694,37480832969667857997201445),(1695,633901773675085733208218075309),(1696,4612194982366798454852),(1697,222852783928990245327164710916),(1698,9445732866023918813356),(1699,70125114020586610859188256),(1700,58337681405932864185557137),(1701,604173076889564994062798725297),(1702,1035925232349929606),(1703,77380144848956865694474416),(1704,8449437547608159789189),(1705,4169459613797343305745),(1706,6778593300),(1707,508966138433806372),(1708,68723839180832),(1709,77380144799411771564171424),(1710,1153054010657718447),(1711,77379443665485141428658326),(1712,77380144799411771899830473),(1713,8892344075504718184593),(1714,8781695141208057831625),(1715,1044962122311262409),(1716,1153058959735447774),(1717,1153052361591742654),(1718,1153054010859184318),(1719,1139540463197888669),(1720,8449478083853298245780),(1721,1153052361591603359),(1722,1153054009651085471),(1723,139103590424749),(1724,68176163799068),(1725,139104395583647),(1726,53332622712863),(1727,292768063391268881),(1728,8818075149170713051206),(1729,77379554490089513994952861),(1730,9445746394416664535185),(1731,999917878962176135),(1732,436884902143983647),(1733,436884901674221599),(1734,8191322758108935348359),(1735,76473561187228334476247204),(1736,77380144857964063808102545),(1737,67624126308374),(1738,8560329707622726180999),(1739,1130525566757953671),(1740,4501537032622733451317),(1741,77380144857966262831538351),(1742,138554573168781),(1743,9003056070092773687460),(1744,1013430877135978650),(1745,8781695141207319584934),(1746,1135039063399170237),(1747,999919528296767623),(1748,4169459613797343305769),(1749,680108419080183858),(1750,1139543212245295261),(1751,855786745887121574),(1752,2597141),(1753,1139543211775533215),(1754,436884902144081949),(1755,9445818460806795878576),(1756,999919528296767638),(1757,1139534415212847287),(1759,139104396026076),(1760,1648379043718479911),(1761,8523224525002509721750),(1762,8449437548707872800916),(1763,562985690770702365),(1764,14905527725537117085744),(1765,553978492321488928),(1766,824256599485046934),(1767,9002857885317668872340),(1768,1031424932129874068),(1769,423386197419933718),(1770,8892145892378008592529),(1771,8301958157414907936913),(1772,19608202186965514929376544240745627652),(1773,8449455565305607004329),(1774,5839044630),(1775,125359158239381),(1776,1085495069048881318),(1777,71636529450430094686429326),(1778,1139534414944387231),(1779,123709689569481),(1780,131956831232073),(1781,1153060608801169580),(1782,77380587633871626241040558),(1783,1139543209829449917),(1784,68723503636517),(1785,131957436235919),(1786,68723033915437),(1787,77380513590157164810723488),(1788,391858251249369095),(1790,72846562344937562689806512),(1791,7231929911395786563693),(1792,292768064666329117),(1793,562985691710218269),(1794,468429893161000996),(1795,1085494519158989001),(1796,9002961468658854166676),(1797,9335097462319832539309),(1798,1153060607257468991),(1799,139104396042430),(1800,15089760920264280948740),(1801,62128917061649),(1802,1071983720276877513),(1803,70124486754715918436475046),(1804,8560329680133324923046),(1805,130305551278212),(1806,1130525566690705558),(1807,8781650096413811916950),(1808,1130525566757953686),(1809,1085494518890610878),(1810,1031430430090764457),(1811,160632054641741632194246641221797943697429),(1812,1153060607592603709),(1813,131957302001805),(1814,8744747577974843482260),(1815,75564874335441879613825181),(1816,139104194404535),(1817,9445872508950931800237),(1818,77380587593332632860598448),(1819,77380144799411771630944401),(1820,1139543210634780829),(1821,140752388079739),(1822,59380540940324),(1823,126459138875433),(1824,454893802491289620),(1825,3837386693623442481193),(1826,463926291520200745),(1827,594282856124500891624589729940),(1828,5192923328738667914020240177209492),(1829,3800484172986658922532),(1830,139104194666718),(1832,2990417),(1833,247606143699950350403966746630),(1834,121509458256037),(1835,77380144799411771899822240),(1836,531458295094239270),(1837,35667149065299893718212646),(1838,1139544861311647922),(1839,1139534415615705294),(1840,139103322218702),(1841,1139540462862344349),(1842,811028),(1844,3542202753600092471326),(1845,4169432590551519699012),(1846,999919528229519510),(1847,30226171098706973040885764),(1848,531472588476825619),(1849,68727664689229),(1850,1648378493358686247),(1851,1918587496001439842308),(1852,10773348927599706152964),(1853,14315123789751604518916),(1854,14362787959),(1855,1126026915335356591),(1856,26296165952668867930267652),(1857,37783101318053065304211462),(1858,1013428127752831126),(1859,77380144799411770892746909),(1860,508963937866604583),(1862,1040437629077045417),(1863,2515298598550983041090666382344268),(1864,68727664549933),(1865,688330328327469298499432202258),(1866,999917878961823879),(1867,999917878961578119),(1868,15053002574194771812358),(1869,1013429776953213073),(1870,123709689569425),(1871,139103321907359),(1872,9445818463007428714545),(1873,30829305680793252013326340),(1874,1035953270835454006),(1875,35667149065323534828773383),(1876,18611017558423014092934938014148599854),(1878,7896107245602079424593),(1879,71939646596753318401589398),(1880,1071983720276615337),(1881,3320765255823652986886),(1882,139103120662711),(1883,2656412220204165152772),(1884,161079661477892),(1885,72241029379841192283472006),(1886,4169459613798484222000),(1887,77380587593335931865243849),(1888,139103053660317),(1890,99517815898244),(1892,139101174472756),(1893,864795044384989340),(1894,2292159902540267738383500297412612),(1895,35667370430758766541848598),(1896,53332152868895),(1897,9002857885317668872356),(1898,8560329705974398263431),(1899,1918587497101152796676),(1900,1783478785128718412),(1901,7010591510957923836054),(1902,68723503702045),(1903,1126030763625996460),(1904,35737685082141),(1905,27203708962205362278154244),(1906,405371800118681629),(1908,30830929165428868883472390),(1909,4353895506245625225257),(1910,62128916791313),(1911,309519165997544756920166334510),(1912,3837386668332997222408),(1913,30830486416546749686530052),(1914,4353854987594686193683),(1915,855785096552554662),(1916,468429893160902701),(1917,1842007985816510510),(1918,1103486374659940518),(1919,25994783138088232987705348),(1920,309512213530320782689804173358),(1921,8892402629997261234384),(1922,161082346160172),(1923,17531343052985563626119172),(1924,201764276387884),(1925,90713736257586),(1926,279808000370424894123485380652),(1927,4612194981816908029993),(1928,851242456342577193),(1929,1728532),(1931,68723436593188),(1932,14942326625993236824068),(1933,6778740809),(1934,8322023476),(1935,468429893160738821),(1936,463926292795170823),(1937,68010268698602296885641361),(1938,143617668984422448746939432964),(1939,508942496182009897),(1940,463904850170945558),(1941,4021845109568224796722),(1942,855784546662424726),(1943,563012082741321801),(1944,508942496182009901),(1945,563012080190865453),(1946,13221158932),(1947,4501284810151336255514),(1948,1842011282874712068),(1949,30829748429675369062522886),(1951,68727664730189),(1952,4538430527368699109414),(1953,4353895519989520474131),(1954,136189121869855490242397749252),(1955,222852783929048802568687697964),(1956,14647106637931078631428),(1957,4353900032388126728239),(1958,623997346186962259453308027039),(1959,292173496603584993958035865641),(1960,2393537277658033766504393810690052),(1961,4169432579004164341805),(1962,45084876267529),(1963,436884902143926289),(1964,4362510365),(1965,860279345967980597),(1966,1787958190533656582),(1967,807168341448865030987638505513),(1968,508963938873499696),(1969,9335079444064575684662),(1971,9500898103172103058312315274605533783402658045956),(1972,3837377657284981751813),(1973,292768063861006357),(1974,4353859491194313760790),(1975,14499388562457818710020),(1976,139103322226878),(1977,563012082808234032),(1978,15052993566995785515012),(1979,3837386685925183266823),(1980,569519520464782982939780833430),(1981,6778667085),(1982,72846340884912443473035400),(1983,6612357715470792687868834457649158),(1984,8892402623949275848863),(1985,8389353532),(1987,123314197191389660987318278),(1988,8892371098750474772625),(1989,563017030409134125),(1990,1837524179344834638),(1991,19608202248872189333364267682101248004),(1992,9334917245206341795870),(1994,1013431426824650909),(1995,123709890871453),(1996,617050326775963686),(1997,626466576952155202909187055764),(1998,139103120662687),(1999,76471273520681237493497884),(2000,68726725025851),(2003,9445602264933595349041),(2004,168799662134187121256359732244484675026994),(2005,17282032998587809092419628023616159748),(2007,722988418703555085364703068164),(2008,30225949715258441121996806),(2009,237713202851742565558676144132),(2010,4169450606598088564753),(2012,3726535066004918345748),(2016,17282032998601409581726821136954605572),(2017,1153060609002873052),(2020,141574580478012516496840492885108947304454),(2023,2089311044680134223620899460161575),(2025,8560329705973257527431),(2026,4353872999243007352882),(2027,106115691372716),(2028,7121271975400583823510),(2029,468400752277233669),(2030,1085494517279801510),(2031,508966138500735047),(2032,9961593115210722435078),(2034,4021858607171692167176),(2037,1159747652645032722915952963726920701702094852),(2040,132506655170758),(2042,539024550627188839164164020146809614680068),(2044,30240126869509),(2048,1783487578738401321),(2049,824256599887757462),(2055,309515235992425754702242693124),(2056,1783460090947706924),(2057,17281424422311224789912552945005674500),(2058,1783461190794838047),(2060,106115154231348),(2061,35187996393495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c26584d70c21 0x1bce00d8e770fd2 0x112c308841f1ebd 0xddc2c3833b09ae) (w 0x21c4379810703de 0x1ec3b6855f1746 0x17542ec878d06f6 0x2a409c8217011e)) (q (w 0x22743a6471d8036 0x112c7d447f99102 0xf7c3fc887108f6 0x3fc0668adb0b0e) (w 0x1db42af871d000a 0x17542ec878d06f6 0x4e410b808f0152 0x1fe617d8fd48e3b))) (q (q (w 0x15d42af871d0ae5 0x1284696471d8abe 0x15cc3088faf09ae 0x39dc3ec8193103a) (w 0x39c4574857518ba 0x2a409c871d03e2 0x1db42af878d06f6 0x2b6a054c21700f6)) (q (w 0x1fa40f480cd06e2 0x4e6430801b135a 0x132c76c887b06ee 0xdc62ea85d90bb6) (w 0x3a0409c8e990b0d 0x1d143a0813d1bf2 0x23bc79f87990c22 0x157c26b844b09b6)))) (q (q (q (w 0x176c054807b0eda 0x6c10b808f0bb2 0x23c3b6855f06e2 0x2eca1b8c21700f6) (w 0xeb41268c1304ce 0x21c443c884d1062 0x1c7676b858708f6 0x204640188230399)) (q (w 0x1462c80f104ce 0x18443bd813d0e3a 0x135c26d8f3f0f32 0xdc41bd80931096) (w 0x176c03d876d0abe 0x85c04785d50bb2 0x2bb447643718036 0x20c613581cc902b))) (q (q (w 0xdc62af83710ae5 0x18b43a6836d1071 0x3e0c418881d1046 0xdec42585a91996) (w 0xa4462c80050036 0x157c10b808f00f6 0x126c7e048398eda 0x32c06685870e9a)) (q (w 0x1ec3b6855f0ff6 0x1d323fdc01b042e 0x115c06688650c5a 0x212c2d487fb1cde) (w 0x1ec047876d0abe 0x18b641c801b042e 0x3db42e8c0cb0ba1 0x6c04788390c5a))))) (q (q (q (q (w 0x18b62af876d042e 0xec3fdc0351f5d 0x316473c8f5f0b0e 0x210623d85869073) (w 0x207c43a88390ba2 0x112c2f1888f1126 0x157c31684c5098e 0x85c03d808f0eda)) (q (w 0x4f40b6462d8036 0xd6446f413b8276 0x2374544832502db 0xe5c3f1828511c2) (w 0x209412f880501e2 0xfc7d7822f103a 0x40c0dc85870072 0x2136070800518b2))) (q (q (w 0xe5c75b82bf0169 0x59c76b8fab0fbe 0x1e6205ac0cb02be 0x22043a6877b0e3a) (w 0x11ec07280cd10e2 0x213405a85871266 0x135c22584db09ba 0x18b42f085df0a6e)) (q (w 0x23c3b6855f0036 0x85c03d837106f6 0x1bdc15a8720816b 0x2d42b941678e32) (w 0x11bc60440b58abe 0x157c08383770b0e 0x85c03d808f0eda 0x1a842ac8ce0857f)))) (q (q (q (w 0x253c46589510df2 0x1b32237c94d1212 0x1c763c88f8304de 0x8aa426c1ab1c6d) (w 0x1c7480081671062 0x1ec19b8faf0942 0xbec10b808f0b52 0x1e5c1358fe4866f)) (q (w 0x3ebc0f4883b0756 0xbec19b85871f62 0x132c40e85a90e9a 0x1f9469688ab10fa) (w 0xafc3f487df0fb2 0x1ec5d188ad011e 0xcde3b6855f042e 0x230c2d087cd1099))) (q (q (w 0x239c23788d911da 0x3d845f8900088df 0x1254527806108de 0xcdc14887df1a5a) (w 0x1db42af857d01ca 0x85c04785d300f6 0xcde00d80b506e2 0x21841f8836b0f29)) (q (w 0x39a42d4874d10fa 0x3347388adb03d2 0x161c27f82bf1cee 0x1db42af83371d02) (w 0xdc410b807b011e 0x2a4477801b016a 0x21d441c8138857f 0x224c44c881f1102)))))) (q (q (q (q (q (w 0x112c00d85e3111e 0x157c15f84c5098e 0x85c03d808f0eda 0x1c7a15fc0b506e2) (w 0x9b44a882c18582 0x25b219bc94d129e 0x11be4b4896b04da 0x11be23787cd16a5)) (q (w 0xfa441d83370582 0x39d43a681e703d2 0x3347388adb092e 0xebc51688b31106) (w 0x178400d85d316d6 0x23c03d83710bbe 0xafc0828587042e 0xb062af876d016a))) (q (q (w 0x21c423788810e99 0x334738847b03ce 0x17842e9821f000a 0xb0422588e10bbe) (w 0xafc0828587011e 0xdc42af876d016a 0xcca10fc21700f6 0x177c2f08be101ca)) (q (w 0x136c26b81050b0e 0x23c15f8b650582 0x1db410b807b016a 0xcd205ac21f0abe) (w 0x2d42b9421f8ef6 0xeac36640b58abe 0x29ec3a087910f2a 0x11b402e88a5183e)))) (q (q (q (w 0x28b442287e90ee2 0x4f43cc42bf8996 0x135c26d86110583 0x17542ec80e5057e) (w 0x15cc00d8217011e 0x3c215fc76d0abe 0x28b440387710196 0x39e2199c01b0996)) (q (w 0x200c62c8f771046 0x1db42af80f11cee 0x8aa19ac21700f6 0xc9421e81b9055e) (w 0x23840b68814866f 0x60c19a8f4311ba 0x135c26d861117c2 0x15cc00d82bf0666))) (q (q (w 0x2d403d876d0abe 0x85c04785d50bb2 0x161a15fc0a911de 0x1f7423b81f30ff6) (w 0x303447641f3903e 0x23c2e9837191be 0x6ac46c446f842e 0x2e4c19b471d91ce)) (q (w 0x3e0c5f886c70716 0x23c2f1846f1996 0x3ac0f9888f01c2 0x157c3b6807b01ca) (w 0x85c38e83f302da 0xa442e8858683e7 0x2382148c4c509fe 0xa4415f80b503e6))))) (q (q (q (q (w 0x23c03d80eb0ae6 0x23742af876d042e 0x34ea0f9c21700f6 0xcde180840115fa) (w 0x20843ef81cd18b1 0x157c7b98c132002 0x11be10b807b0eda 0x11bc46e837111c1)) (q (w 0x7cc29b84db072e 0x23c2e9807b0eda 0x15cc07580e5042e 0xf0460141f38abe) (w 0x23843b488df11ae 0x1ec0f988dd11d2 0xfc20f9c0e1042e 0xb445f8833d0de2))) (q (q (w 0x67c33185050e92 0x30242f142d183e2 0xafc16884ff08da 0x2e8c456888f10b2) (w 0x317473b8573011e 0x39c4574821700f6 0x1db40f980b503e2 0x2ac7f542bf8abe)) (q (w 0x135c26e816102d6 0xebc19d87710b0e 0x39dc047855f020a 0x2ba410b807b18ba) (w 0xafc3b681f11ce2 0x2d42af81f30ae6 0x3ba2055c0a911de 0x157c1bb89351f92)))) (q (q (q (w 0x85c03d808f0eda 0x2ae055899c816b 0x21bc0b5c1ed1ebd 0x161c3f787ed1066) (w 0x8ac11885d100ca 0x5ac11741f398b2 0x1406580650b0e 0x1f8c3f9880501e2)) (q (w 0x73440e882510de 0x6541d0842103e6 0x136c30887990326 0x1ec425809309ae) (w 0x23c2ea85d90bb6 0x6c0558217182e 0x24e2af876d0ae6 0xe8c3798d5902ad))) (q (q (w 0x176403d80e50326 0x85c055808f0baa 0x55e2af85730036 0x5ae3b68f430669) (w 0x2b6c19d81ef0de5 0x8c4418879883e7 0x2084642849b0742 0x3b644248a2d101a)) (q (w 0xafe60b85d50bb2 0x136c308841d0f31 0x7cc1f182bf09ae 0x24c0ab8e810b0e) (w 0x17642ea85730036 0x1ec047876d0abe 0x20a2049c0ab042e 0x1e6426d853706ee))))))) (q (q (q (q (q (q (w 0x3ac1d185731f06 0x23c3b6855f01ca 0x55e055821700f6 0x20cc0e681ed0455) (w 0x207c64287990742 0x39a4447889509b6 0x1ec047862d0bc6 0x15cc00d8c170126)) (q (w 0xafe2af82170156 0x3c2168c1031dad 0xdc60028c591022 0xcb43de81dd13f9) (w 0x23b418087690f92 0x174c47388df11d2 0xe2c5d688dd01c2 0x136c79f87990eee))) (q (q (w 0x23c3b6853709ae 0x2ac2b9809300f6 0x8aa1d7c55f042e 0x209c41e88310562) (w 0x1dc43a68f750cb6 0x32c0668e910b0e 0xcd426385a91996 0x1db41d7862d057e)) (q (w 0x55c049807b011e 0x2ac2b9801b182e 0xa420abc55f042e 0x15cc00d81570bc2) (w 0x1ec047876d0abe 0xce41154157842e 0x207464288311ed6 0x13fc3ec87e50b0e)))) (q (q (q (w 0x223c3a285e31bf2 0x2e8c7c187950f32 0x3ac5be8bf10746 0x23c3b6855f01ca) (w 0x24c055821700f6 0x86c2f1429182ae 0x94c41b889310f6 0x39dc0668e7103d2)) (q (w 0x3a042c384ff06e2 0x1e6426d8e688437 0x24c10d83a11f06 0x161c27f816b182e) (w 0x1ec2b9801b1d02 0x1db405581570522 0x24e10b808f0abe 0xf945528adb1e89))) (q (q (w 0x157c2b9801b0126 0x85c055807b0eda 0x157c2ba829102ae 0x55e1f1883a8127) (w 0x135c07283770de5 0x64c30885750ae6 0x176403d876d0abe 0x24c058808f0baa)) (q (w 0x3ea210dc0ab042e 0x161c51680b5019a 0x6c74081f307be 0x157c2ba85730436) (w 0x2c404785d50bb2 0x24c1bd876d00f6 0x19ba058c0ab042e 0x257c4bd86a30df2))))) (q (q (q (q (w 0x135c22584db175a 0x25e4232862f0162 0x6c740816b0b0e 0x1db42af85750ae6) (w 0x2ac4ba837b00f6 0x86c04980a9042e 0xad415988848127 0x2ae19288dc8153)) (q (w 0x2c611780350b0d 0x4f430880a91ebe 0x18f4406879903d6 0x1f7c7908c59037a) (w 0x17642ea8ed910e6 0x1e62054c76d17e2 0x1afc05acb8915ca 0x161c1448f5e82d7))) (q (q (w 0x24479081030276 0x39a440688730fbe 0x1d32048c76d10fe 0x18f431a8c5905fe) (w 0x1e62081c5a91996 0x31640de863d0122 0x1db45f8887f0fbe 0x13fc80d85868123)) (q (w 0x1ec05481030122 0x3ac0728217011e 0x15cc0498a5f182a 0x2463b68bf10abe) (w 0x23b2054cef90759 0x23841f987bf0f96 0x3f3c59b86ed0ba6 0x2a43cc86cb0d7e)))) (q (q (q (w 0x3ba4315874d0ef6 0x1406580cd0b0e 0x132c400885501e2 0x115422784531db2) (w 0x176c2ec85d50ae6 0x23c03d876d0abe 0x40e0488093042e 0x20347e78c210455)) (q (w 0x3b5c2c384ff1dd2 0x1dec31e86cb18b2 0x23c7c187950f32 0x297c60a821700f6) (w 0x157c3b6857308aa 0x1dec054413b8126 0x3ba4315874d0153 0x161c0788005019a))) (q (q (w 0x132c168880110aa 0x39da0f9ce6910fe 0x18d462c874d019a 0x86e2d48ccb0c7a) (w 0x18f442980a90f21 0x3c462c88050c72 0x17842c380cb0ba2 0x4ec10d81f309fe)) (q (w 0x24410b808f00f6 0x115452f8c150206 0x24c2af876d0ae6 0x8ba048c55f0aea) (w 0x40e01d80a9806a 0x237a0f9c5a10c39 0x2384148c8dd181a 0xa5c7ab8064857f)))))) (q (q (q (q (q (w 0x140f68b37045e 0xe840788f67107a 0x4ec3f88801190a 0x212452f8c1708aa) (w 0x15cc4ce8ed90996 0x1db42af85d90baa 0x24c60a807b011e 0x19411741ed842e)) (q (w 0x39a43f88c8518d6 0x3f3c43f8849101a 0x32c2c384ff1dd2 0x7ac05842d1800a) (w 0x21143f18c8509fe 0x3c473b87ff100a 0x11541d0821b05a2 0x297c2b98c170276))) (q (q (w 0x23c3b6855f133a 0x85c0498c1500f6 0x1f2404a40b183da 0x2c4048409591da) (w 0x8ac14788368277 0x316480987df1ed6 0x394075863d0d96 0x267452f85730f32)) (q (w 0x157c09d83a317e2 0x24604880930eda 0xfc431a836b0f2d 0x177c2d488610272) (w 0x7a40f88ee91f0e 0x1db40028e7115b6 0x15cc52f8575182a 0x13fc2af80930122)))) (q (q (q (w 0x8ba09cc217011e 0xbec19d81bd2022 0x37e40f78c590072 0x4e40788e771002) (w 0x15cc22a8e810b0e 0x1ec3b6855f0aea 0x4e60498091042e 0x18d4365821f1fe9)) (q (w 0x1f7c7fa413b8fbe 0x1d041d5879683d7 0x4ec1cb864103d6 0x2f4209dc76d18b2) (w 0x238447688eb1a2e 0x332c43f41eb91ce 0x4ec3ef8c150c7a 0x15cc2ba80e501d6))) (q (q (w 0x24c2af813914be 0x40040f541ed8122 0xe2c09e813f1fd6 0x141c2f08b9d0f32) (w 0x20dc0f481ed09f2 0x305404787df1db2 0x1db431c821f037a 0x394075813b0c7a)) (q (w 0x15cc10b8a5f0aea 0x24c04881390abe 0x7ac3678df883d7 0x394075813b0c7a) (w 0x4e42ba8a5f0ae6 0x4e604980910abe 0x3ac1d18c690275 0x297c2b980b101ca))))) (q (q (q (q (w 0x24c048855f0aea 0x85c09140918272 0x3e3c42040b18122 0x20ea091c00501fe) (w 0xcec0de8f5f0512 0x3164790858705f6 0x1f7c0838df903de 0x3b6442488730246)) (q (w 0x48e3b685d90baa 0x3c847bd8f1f1f1d 0x1db42af862b173a 0x37243a641398126) (w 0x3345fe8ee90c56 0x1db42e886f30b0e 0xe3c6e5413b9092 0xdcc0ad41eb8efe))) (q (q (w 0x64c0f5874d106a 0x1462c80f10c72 0x3b6442488010276 0x297c2b9845508a6) (w 0x1ec3b6855f0aea 0x17642ed80910126 0x2c410b808f0baa 0x115422981228277)) (q (w 0x23c2af8a5f0ae6 0x48e09d82170126 0xde209dc09111dd 0x1f144768b950592) (w 0x239c6bc88df1926 0x3b7c5988a2682b7 0x174c03d815a83d7 0x15d40918091011e)))) (q (q (q (w 0x4ec2af82170162 0x24610b807b11ba 0x39a477481ef1549 0x297c04881230272) (w 0x157c058857308a6 0x85c04784ff0126 0x13e46d488ec82b7 0x393473486ed0df2)) (q (w 0x56c4758587020a 0x23c2e9876d0272 0x15cc229813b0122 0x239c049855f0162) (w 0x2fda048c2170246 0x1034513825b1a22 0x177c46c8b95082a 0x239c3b387c50122))) (q (q (w 0x23c2e9807b11ba 0x38409d81230832 0x85c058855f0aea 0x12ea047c8db00f7) (w 0x68c462409180ea 0x722049cbc1034e 0x1afc5f2879904ce 0x278c3808a888163)) (q (w 0x2c447687cb0f7e 0x1154229887f1042 0x23bc46c84070ae6 0x17642ea830f11c2) (w 0x2c62e9807b0abe 0x111422083b313a5 0x239c38e84070f9a 0x48e4e188e111b2)))))))) (q (q (q (q (q (q (q (w 0x2c6047807b0162 0x73c1df874f176d 0x4e61808d4504e2 0x3ac07284770fbd) (w 0x30542ba887f0b0e 0x4ee082876d0abe 0x2b040adc78709a5 0x1aa437c8a570f72)) (q (w 0x6c446b813b11d6 0x23bc31982eb15da 0x23c3e6813911be 0x267407080b48273) (w 0x239c09c88ed0d7e 0x1ec4e188e111de 0x4e63548de0816b 0x17842ed85d30169))) (q (q (w 0xc4a058c0b10bbe 0x1f2c4768be50d7e 0x267407688d707f2 0x23bc46c88dd1372) (w 0x2d605885d300f6 0xbd42298df91d65 0x157c46e8573133a 0x7b62ea85d90277)) (q (w 0x2c40f680b511c1 0x11143c489d2816b 0x237c38e87cd04e2 0x1ec1f988e71372) (w 0x16f426941ed811e 0x23b404a8e870dfe 0x13e42f1409591ce 0x25435f87191996)))) (q (q (q (w 0x292c69088d71132 0x1efc6fc86ed0aea 0x1c7420387cd05ea 0x23bc46c88e711ba) (w 0x7b42e9855f0afa 0x2d605a80b10ba6 0x2c1c47581e7166d 0x1efc3ad86ed1d1a)) (q (w 0x26e446f840104e2 0x3acc2ba421b8f9a 0x86c17a8df9182a 0x1ec47788e711ba) (w 0x157c3b688e1011e 0x2d42ed85e10bbe 0x2c62e980b111c2 0x2f5a05ac2f51bf1))) (q (q (w 0x1afc6658e6909f2 0x13fc27c84a28437 0xbfe05a8d2085a3 0x111422383bf1311) (w 0xb745448d228627 0x3b32189c31305a6 0x1e6219ac61117aa 0x1da41c5832b1bfe)) (q (w 0xd7c4748d7103ae 0x1abc3b48d2a8673 0x112419c437183ae 0x384047855f0ae6) (w 0x35c41df8c9c86e7 0x174c1b988ed11d2 0x2c4477808f01c2 0x1c0456c4373933a))))) (q (q (q (q (w 0x1f2c17587bf1836 0x29647174377880e 0x2f8c16982dd13a6 0x3bba1bcc1a3080e) (w 0x1e64142877b09b6 0xdee1c58ad90f2a 0xabc46f82ff0845 0x15cc047843d06f2)) (q (w 0x235c0d184070abe 0x20ea1bcc8ed01da 0x20641ca81970576 0x1f7c3f28e530846) (w 0xbd405a8df51a42 0xcd41bd83791372 0x39c46b837711da 0x23642b980ed01de))) (q (q (w 0x1ec2af88ef11ba 0x176c2ec85d5011e 0x1b5c4c443778ba6 0xbac35787bf0e62) (w 0x6c43e688ed012a 0xb745b3409591ce 0x394c1c5844305a6 0xbd405a84071bea)) (q (w 0x237403d81ed11b2 0x23c47381b10f9a 0x110a0f6c55f11de 0x389c1bd82af13de) (w 0x15cc0f685e10bbe 0x39c46b81b1012a 0x239c46e87cd01da 0x174c2be88ef11d2)))) (q (q (q (w 0x157c3b68377011e 0x262204ac0b106e6 0x2c6220844705ba 0x1abc0e986d70c95) (w 0x157c04a857483db 0x16e02d84a6812b 0x65a1b9cdf51ca5 0x97c21142bb8576)) (q (w 0x2d418b8d211ca6 0x39c03d855f05ea 0x74c36b864c86ef 0xe2c43143798d5e) (w 0xdee3b483251636 0x1d7c35e8cd30659 0x23821cbc64f0c9a 0x75c1bd4095812a))) (q (q (w 0x206415d883686f7 0xebe4fe8b5a8577 0x3e321fcc78d0c29 0xfe446f80b51a42) (w 0x1f1c3c082710abe 0x157c2ec85d50aea 0x235a237c5d3012a 0xfe407688e71f36)) (q (w 0x18cc2e9857d01c2 0x2542af846f0aea 0x174c7ce88d888df 0x185224dc0950bb6) (w 0x15d43c6877d01da 0x174c2af857d0936 0x111204ac46f012a 0x1c62237c98913a6)))))) (q (q (q (q (q (w 0x254470449b89b6 0x141e644883e812b 0x14de3b38b331b9d 0x39222d0c30316bd) (w 0x16243b28e4d0e4e 0x18b631187810f46 0x1d6c18189dd0f81 0x23a462788ea8efb)) (q (w 0x29bc3f8cd210f2f 0x317c3e087290926 0x167c20c87d70892 0x157c17f47f38afa) (w 0x1fee46f88dd05ff 0x10ac3ef8107181d 0x200e3b683e315b6 0x2da4402cd591075))) (q (q (w 0x1ca412d849306d2 0x1d3c62f87c10e02 0x1f5c224877d0652 0xbec41e477d8832) (w 0x109c3ef82611bf2 0x1df41ee8adb0856 0x3b6426588491006 0x15f428f84d70c0e)) (q (w 0x176430285d30eda 0x1df62af85730baa 0x1d42ab86b30985 0x65452f88c311c6) (w 0x15cc224861111d2 0x256c59b8a2c9023 0x130c24b86ed102b 0x8d411b85870f82)))) (q (q (q (w 0x3ec3a781e7040a 0x2cfc6e789fd069e 0x135c3be88df0602 0xdc40e788110a3e) (w 0x17542ec85d3064a 0x15cc00d844901c2 0x1f5c4ce855f0eda 0x15f42cf808f0832)) (q (w 0x1fec26542358c0a 0x8de2ea85d909ae 0x2d407382f506e5 0x23bc09d88dd073a) (w 0x17542ec807b11be 0x296209dc55f133a 0x18cc3f9875b19fa 0x3ec2c38497145a))) (q (q (w 0x6c3b6855f1db6 0xdce26b84cb0a3e 0x1d5c5c087f111b9 0x132c1b983790fe6) (w 0x1f5c224851f09ae 0x1dc451643738832 0x3b6c3cc80fb09b6 0x2e0c1bc839d11d6)) (q (w 0x204447788dd0c66 0x236409d841306e6 0x17542ec85db0ba6 0x157c2b9801b0892) (w 0x23c20c87d7133a 0xdce302857d0b3e 0xb0c5b484951109 0x109c1ef883b1ab2))))) (q (q (q (q (w 0x267400d8803085a 0x157c2b984d71092 0x1ca424988148587 0x161c3e084970dda) (w 0x7fc10280fb1452 0x15f41a7835103ce 0xc0426b851f0892 0x124c20988d88927)) (q (w 0x181c76c82c311be 0x8d4408838b09ae 0x176c2e9837306e2 0x112407085d50bb2) (w 0x157c3b685730036 0x10643eb870f133a 0x18142be859f011e 0xb0e60b8804846b))) (q (q (w 0x212446f880311de 0x176426b86071db2 0x157c2b9801b0baa 0x1abc3b4839686e3) (w 0xdc440888ef03ae 0x11244ce80e106b6 0x167c047855f0ae6 0x4221b8c6050afa)) (q (w 0x1d5c5c088dd0f2e 0x1f5c2e9876d0fe6 0x340a1b9c3310832 0x23bc475803b073a) (w 0x237424b81090b0e 0xdcc3198b83145a 0x174c28f84d70996 0x15cc00d85d50bb2)))) (q (q (q (w 0xcc4047855f0eda 0x176c4ce88d90826 0x18143eb837106c2 0x19321b0c419046a) (w 0x1e5435e87451e16 0x1abc1ce879906e7 0xd8440888ef11ba 0x23c2cf823506e2)) (q (w 0x157c2b984490afa 0x8d620c86050fae 0x1bca1b0c8030585 0xdc62c380cb020e) (w 0x1dfc1cbc6cb0f31 0x196c41d83330e9a 0xf8c1ef841d03f6 0x1417e8adb1ce2))) (q (q (w 0x2124400882b01e2 0x6c2ea85d91db2 0x124e3b683338326 0x109a379c07d0061) (w 0xb0e161842d0512 0xcce74083330b0d 0x2514394c39d0f31 0x10746c9477d924e)) (q (w 0xcca3bfcf3f0f32 0x8d404a43338326 0x237c1998360846b 0x1db476c884911de) (w 0x15cc00d85d50bb2 0xdec47443338abe 0xdee224845311de 0x35142098a0f152d))))))) (q (q (q (q (q (q (w 0xdec199830111b2 0x3842ed85d300f6 0x2544ce855f0ae6 0xdee187808f046a) (w 0x1dfa3cbc0e50fd1 0x1dfe2af857309b6 0x4ea3f8c745062d 0x1e523f9c09506f6)) (q (w 0x1fee46e88ef073a 0x236420987bd0eee 0x176c2e9837b0fe6 0x1dfa1bdc235012a) (w 0x23bc46f81931d02 0xc3c19984d70c22 0x157c2b9801b00f6 0xdda199c095133a))) (q (q (w 0xdde17f84230842 0x4ee04a83330275 0xdec199c35b011d 0x8d471d437b8276) (w 0x174c46c87fb0826 0xdec09d80950bb6 0x8d67c488ec8277 0xfc3f183e30675)) (q (w 0xdee0788e770ffe 0x18d432d883d10f9 0x2b6c738874d07c6 0x3ce42c34423819a) (w 0xf940828aa515b6 0xd8232dce690996 0x178c3bf8891112a 0x1d141d188b11d02)))) (q (q (q (w 0x131400d8f3f0f32 0x157c2b984db098e 0x238c10d823486c3 0x18c4758a4f08ae) (w 0x1d040c7865f1186 0x1e543f688650586 0x239c1d187d90fca 0x23640658e81020e)) (q (w 0x13fc28285e10b0e 0x15cc00d809500f6 0x86e4ce855f0eda 0x3a042c3842306f5) (w 0x332c7c18e910746 0x237c10d865b0b52 0x15cc00d830f0276 0x1db460b899d0abe))) (q (q (w 0x1d7c327421b812a 0x1da4358838b065a 0x24e43cc891903ae 0x112c26d8361127e) (w 0x25403d821b08a6 0x2674070830f0276 0x86e2af85730892 0x23ba11ac6a51b3d)) (q (w 0x1a944a0421b8436 0x13fc282864d0cbe 0x6e431e819b127e 0x3e0c3a28741062e) (w 0x1df41ce86bd0f2a 0x4ec03d8919124e 0x86c2b984490aea 0xdee2af876d012a))))) (q (q (q (q (w 0x37d418b863d1ca5 0x2d417a8729073a 0x157c2b9857501ce 0x86c03d837b11ba) (w 0x1ca41b0437b812a 0x4ec1bd84db0efa 0x25410d85730aea 0xe6441d421b8abe)) (q (w 0x86c4774361871a 0xc9413f8d4e8437 0x1f246a281cf05c2 0x5ac47188ed0d66) (w 0xc0447388e914be 0x4ec2e9808f1ba2 0xccc2af899d01c2 0xe74795421b8436))) (q (q (w 0x1fec46e87450e52 0x86c04a857306f7 0x1a9447544238abe 0x14140dc865f0c9a) (w 0x66c35e831709fe 0x1d143a08729073a 0x4ec3fd88dd11d2 0x2542b98449133a)) (q (w 0x23c10d855f0eda 0x1ca446e413b8846 0x157c2b9813b09b6 0x1fea09dc21b012a) (w 0x86c04a813b0b52 0x66e3f887948277 0x230a09dc13b11dd 0x1d4476821b9c26)))) (q (q (q (w 0x147c25c84bb0d66 0xc3c23284930c22 0x17542cf83710892 0x1db42be86050bb2) (w 0x289c4e24371861e 0x393438c87070d7a 0x23644758ca511da 0x13e428285e10806)) (q (w 0x1f143b385d309fe 0x190436188368847 0xcac51381b9050a 0x1f7c17982fb0652) (w 0x157c3158c4f0e9a 0x37b23bec7670eda 0x2e5438387051cbe 0x1df4475877f9c9a))) (q (q (w 0x16a446c8ca511da 0x108c32d85a50bbe 0x1e043b385d30eda 0x239c3e2801b01c2) (w 0x238c1b88d7901ca 0x23c2b9845314be 0xc3c09d878d00f6 0x108e2af80950aea)) (q (w 0x23b45138af10e31 0x23ac72686f90e0e 0x13fc27c85050806 0x1f143c087670ba6) (w 0x20ec1428a268efb 0x1d9c35e86c3138a 0x1c840c785388fe7 0x9a4133825f0282)))))) (q (q (q (q (q (w 0x20743f986410392 0x1f643f282fb1112 0x18ac627874d0fbe 0x297c187807b0eda) (w 0x3942b984530036 0x2e520a0c55f0aea 0x9a6779803f0686 0x8f439b8701144d)) (q (w 0x1acc2a98f7d047e 0x5043a688ed05e6 0x11942bf82690c56 0x23c3b385d30afa) (w 0x15cc224801b01c2 0x3943e28a5f11c6 0x239c3be855f0aea 0x1e043bf423d8eda))) (q (q (w 0x5046e0423f8f8a 0x8fc47584031682 0x161c08387df115e 0x16942d485ab047a) (w 0x394211877d0cb6 0xdc44738d790f8a 0x1e342e9807b0eda 0x23c09d8767061e)) (q (w 0x15cc22985750036 0x157c04a8a5f11c6 0x107c390414191be 0x124c17984db067e) (w 0x3a041e78587065a 0xcd40c9860711ae 0x1d9c187807b0eda 0x50447481d70276)))) (q (q (q (w 0x15d400d80e1011e 0x17642af88df0ae6 0x193211ec0950baa 0x3eca19ac6af0da6) (w 0x1c6423b865d154a 0x24d426b84db04d2 0x6c2e9876d0cb6 0x2542af85730aea)) (q (w 0x15fc09d88e70f8a 0x11dc3b88d2c84d3 0x131c2d2823f11d6 0x4ec2e9857f04d2) (w 0x157c2b985750036 0x1b84281426991ce 0x1d9c4e587a10b82 0x134a1b8c7c50f02))) (q (q (w 0x10545ca44238dbe 0x178c2d28371144e 0x41c46c87df1122 0x1db41348587020a) (w 0x1f1400d87670ba6 0x8f46bc80e511ce 0x15cc224833511da 0x23c0a088e903ae)) (q (w 0x15d4187813b0f1a 0x1b42134c55f11be 0x1c641628107114e 0x13e42828f610b0e) (w 0x39413484c509fe 0xcd4476823d1af2 0x15d42b9801b0892 0x157c46f88e903ae))))) (q (q (q (q (w 0x4ec3c680950eda 0x5060a0808f061e 0x3846e78a9703d5 0x23c3b38781133a) (w 0x174c0a083330602 0x177c32d41418276 0x4fc05741eb8bc2 0x2db41668fe1085a)) (q (w 0x9a63158642847b 0x1efa249c4151abd 0x1f0c13c4503882a 0xddc47188ed04f3) (w 0x132c229844b11d2 0x8dc30888dd05fe 0x11242e985d90baa 0x157c2ba88df0ae6))) (q (q (w 0x235c07688dc846f 0x69451d8e4886ef 0x2e5415485c50f8a 0x23640d28e571c9a) (w 0x15f4319845303d6 0x3842e9876d0abe 0xddc2e287c50036 0x140c51d41eb91ce)) (q (w 0x188c28f87190dda 0x140e2e287c5034a 0x15fe1f2899b11b9 0x3f0c46c850311d9) (w 0x272c3cf86bd0afe 0x174c0f588e90eca 0x1f143c088df0ae6 0x8dc47383770b8a)))) (q (q (q (w 0x157c04a81410aea 0x105473f41eb8276 0x140e37687be846f 0x230a2bfc49316cd) (w 0x16ae30885a98a6a 0x134a2efc1830342 0x49c094825b0116 0x28ec7608153029a)) (q (w 0x5363c082370e0a 0x12ec084851f0935 0x119423b88e300e6 0x4342c38771001e) (w 0x37cc0c080fb0226 0x1bb42ef814d11d6 0x104c3e187c111da 0x167c46c88dd180e))) (q (q (w 0x174c2be808f06ee 0x176c30287810662 0x11244ce80e10baa 0x4262af876d0ae6) (w 0x17144fe8a3b1c65 0x15d41bb88e711da 0x157c3058b950822 0x6bc5b688c2829b)) (q (w 0x104451d862d0306 0x17143e28b9507ba 0x2674070837711ce 0x174c084814d829a) (w 0x7ac0a0813b012a 0x42635f8644812b 0x4ee3b481d70469 0x10444fe83b913cd))))))))) (q (q (q (q (q (q (q (q (w 0x7ae0c488c28283 0x2c41da83c508dd 0x28ec31640b18f9a 0x11442bb43b58f8a) (w 0x126e1ae80b088df 0x177e16a82e104b5 0x72a2f0c1a511b1 0x6c424d45e3903a)) (q (w 0x235c46f88e10937 0x182e7c889528c0f 0x18b63b481d71da5 0x1026207840904b5) (w 0x2b604a80ad1339 0x100476d82dd1a61 0x237c0c180fb1372 0x26743068b1506ee))) (q (q (w 0x2384187808f00f6 0x174232dc095015a 0xf44ce8d7d01de 0x2c542af876d0b02) (w 0x2b604a80ad0cb6 0x2bb4476816b0671 0x183407084490306 0x3c744e1899d0ae6)) (q (w 0x1ec2af88dd11c2 0x1acc25c4339811e 0x125c29a88e311da 0x183430481970a3e) (w 0x18142be859f011e 0x1f7c40c844908ca 0x292c2ba857301de 0x41407f85810abe)))) (q (q (q (w 0x157c19c80b5162a 0x24447143398eda 0x65428f84971186 0x15cc30686090892) (w 0x18142be859f0abe 0x2b419c858108ca 0x2543b6855f011e 0x2b628987b88123)) (q (w 0x289a19cc9fd1db5 0x3afc3d087390542 0x125e3b386d90a92 0x167e7ee8f5b1c1d) (w 0x2c52303c60711cd 0x48a32dd01b012a 0x23c32d88dd1a4e 0x48e048809500f6))) (q (q (w 0x23ba32dc8bf1339 0x38404788df0a6e 0x30842144537933a 0x174447488eb030a) (w 0x196c1ee88370746 0x37444c08dc304ba 0x305c46f83010672 0x1f7c070808f0246)) (q (w 0x6c0658581007a 0x1db44ce855f0ae6 0xce604a8b1501f6 0xce429b87c511dd) (w 0x235a19cc09111ce 0xce446e44299a72 0x14de3bc85ae8673 0xce446e833311bd))))) (q (q (q (q (w 0xce616688c28667 0xe2c0c181a9085a 0x17d44d789cb0afe 0x16be47687c50ece) (w 0x155403a898b11d5 0x238c43f88c308e6 0xb0c77284db031e 0xdd43ef87e50f32)) (q (w 0x22fc07584490746 0x119404785750ae6 0x3fc2af876d0b02 0x2444738b15020e) (w 0x63e04a81230666 0x23642fa850711d9 0x230a161c7c50f02 0x23640c181a9047a))) (q (q (w 0x38f41b888e88353 0x9744e281c90d7a 0x6a4249857f144e 0x23ac27a846d00ce) (w 0x16ec2e0823f09a6 0x2074161870f0b5e 0x1f743ec87fd0fde 0x157c2ba80eb0fbe)) (q (w 0x1d9c46c85f500f6 0x23bc6bc87c511ba 0x41c07f80fb031e 0x4142af876d0b02) (w 0xccc4738123162a 0x27c203dc091012a 0x2444734123855e 0xe640e28316831f)))) (q (q (q (w 0x8f62998d528353 0x157c0488a4b0c0d 0x110a161c07b011e 0xcce56c812713a6) (w 0xccc1b8c3770ae9 0x27bc2fa817d0926 0x3ec08288d90e3a 0xb0c4708b150f9a)) (q (w 0xc3c04880950abe 0x23e047818f00f6 0x1ca449a84db08ad 0xc3c2af857306f6) (w 0x21b41ce8f830f1a 0x32c161c0ef1a42 0x14e2199c03d133a 0x297c7ef8719059a))) (q (q (w 0x23b447486ed0e36 0x1b9436c86df1bd6 0x17cc2f484d309aa 0x1af43e2855f029a) (w 0x22342e287c5131a 0x348446f837711de 0xf407d818f061e 0x157c3b685810666)) (q (w 0x1ec0478095162a 0x2462af85750122 0x1db42c0803d0585 0x2c5404880ff0abe) (w 0x53604a807b011e 0x1f142e284930769 0x3ec070814d11de 0x3b8446b81a50bea)))))) (q (q (q (q (q (w 0x41446c818f05ea 0x24403d808f162a 0x1ee2af8575012a 0x370a047c6f10e3d) (w 0xae421540918602 0xa3c0fd409587c6 0x63e7388adb029b 0x92a0fdc4510949)) (q (w 0x75c71286b113a6 0xcce5138a768587 0x96a1bac4511dc5 0x183a1bdc40914d2) (w 0x98425a43b58a3e 0x11ce6ce803088db 0x116c25d44938c9a 0x174c59d445b8a8e))) (q (q (w 0x12d66f9817e894b 0x19c2283c1d31531 0x176c6be45478dfa 0xb5438187348aff) (w 0x344a2d7ca270f3a 0x1abc32545d18f9e 0x1b8412d46078da6 0x1c0e0d6843c8cb7)) (q (w 0x1c6a38ec03f1de5 0xb470d477184be 0x96a3bec64f0c96 0xc0c4e8477f850a) (w 0x19823cec329064a 0x1fee37887f383ea 0x3a3a3fec6c51ddd 0x3a2475148038dda)))) (q (q (q (w 0x1c8427d871a900b 0x20561e5832c9023 0x28ea411c70b0f81 0x76423048298552) (w 0x20e66568b66906b 0x39322d7c5430b5d 0xb5458f483f8e0a 0x116432648418e02)) (q (w 0x10342ef484b8daa 0x13b42d885ca909b 0x2186232858090a7 0x1f02431c705091d) (w 0x1932435c1811be6 0x11cc35881d908ba 0x2e42239c1d908ba 0x13fc38e486f803a))) (q (q (w 0x157c2c389850682 0x21ee571800e8e3b 0x220628f82af0e3d 0x1b32441c28f17d9) (w 0x103453448899886 0x223e7bf8608911b 0x1ce2207c40f06ad 0x6c405848918a92)) (q (w 0x20ae4158ed88163 0x1c7a449c1f71445 0x6545b648998a6a 0x22763588d949137) (w 0xc6418d83990395 0x22be78281ca914f 0x2ad2458c81f0fdd 0xf8c511447788ee))))) (q (q (q (q (w 0xf7c0ab48b987be 0x171451d89ca82af 0x17443ab8606917f 0xe2c0a948c58eca) (w 0x241637089c49197 0x150c48cc54d09a5 0x239c45f8376924f 0x1fdc2dd8dec9253)) (q (w 0x8fe3c08b95047e 0x2c8a23bc10708ed 0x1d2432f492d8a62 0x24ce6bb8988925f) (w 0x145c5ca49358f7a 0x2e624c2c7810f76 0x69c5818445076e 0xa9c1aa41a787fe))) (q (q (w 0xc7471483da9317 0x289c4828b6687b7 0x12f2482cb95082a 0x1b6c4c4498d88c6) (w 0x26b6582825a9337 0x26be70786db13f9 0x2706707899b1389 0x1be4707899b0e61)) (q (w 0x784327499b9a2e 0x108c4e249cb88ba 0x1c1c2d68b510b62 0x26245ca8d1d130a) (w 0x1a3447487651aee 0x1e34475899b11da 0x21e2211c07b0cf2 0x157c2ba888f1a42)))) (q (q (q (w 0x14fc39c45ad8eda 0x1e0c65c845909a6 0x1a544b4453f8c92 0x1d946c7488f923e) (w 0x2496593892493a3 0x14fa4eec9d30491 0x1d945898ca30eae 0x1c1c68e453f8da6)) (q (w 0x279e383867093c7 0x23b24f7c69511d1 0x2712507c8db0d36 0x76411a485390a6) (w 0x1f1c2114a1b88ba 0x28a6150870c8847 0x238c476853f11d1 0x19f4623807b0cf2))) (q (q (w 0x108c3c6807b0d06 0x2d444e989e88a7f 0xedc46d88ed11d2 0x1a0c34586790a7e) (w 0x311c211807b0cfa 0x108c3c6807b0d06 0xedc344807a876f 0x26244f143b78846)) (q (w 0x134a211cb51078e 0x1a0c4b8453f8db2 0x328c65c497392e6 0xede1db88e093c7) (w 0x279e12d8a7913cd 0x2b1a4f4c4591465 0x4b42dc4a3385b6 0x3592527c7530e9e))))))) (q (q (q (q (q (q (w 0x38bc12d4a698df6 0xf443808dea94df 0x1a046134a999476 0x2b1e0ca8064956b) (w 0x1e044e28ce31475 0x192a571c6d30eca 0x26c20f1c1e304e6 0x142c39749b1881a)) (q (w 0x16fc5af870109a6 0x2b8c51d83bd0b8e 0x34d21dec6d311e6 0x150405f450b8d42) (w 0x2ba63868aa695cb 0x31c05f829f05dd 0x2bf63f2836095e3 0x29ba32dc7850cb5))) (q (q (w 0x29be3d386e10812 0x2c9e36f85c70f3d 0x1622595c1af0189 0x196e51d87a30cb6) (w 0xf4a574c98515d1 0x1b942c443d386fa 0x103a59bca3b04b6 0x3a7400f440f8416)) (q (w 0x2cfe17a8ee0803f 0xd825b1c05d14f5 0x1c1c5754b658572 0x2dae3778f0c96d3) (w 0x171c2a5808309e5 0xc5a279c6df08b2 0x16d42b74b818376 0xc1c51f838901ba)))) (q (q (q (w 0x16d602e822e81bb 0x2b4a11cc29b0471 0x17dc7364ad38b3a 0x2461ad80909723) (w 0x31b2425c6ad1095 0x1a3c2264b958f8a 0x2e8e3e78e34889b 0x2b6a5d3c7751ce1)) (q (w 0x1d943034adb8eea 0x272e3b489ca8c0f 0x2c9a534c6a714d1 0x17fc6d94b278eca) (w 0x2ece1328c449753 0x3bc2217c42f1a95 0x1a5c7214bc18d16 0x2f5e3b98eea97a3))) (q (q (w 0xb0a0cfc773033d 0xd7c18942c386be 0x1fee3b987fa8627 0x2bea239c07308e5) (w 0x1f244204afb8d3a 0x266e3e5899a9083 0x196a54cc7c31531 0xc042d0465b8eca)) (q (w 0xcde1ac83368b43 0x2b8a0a0c35b0281 0x7d472d4ae38f86 0x2f8e2038c7697c3) (w 0x16ba0c7c005031d 0x70472545af8f9e 0x29be3b28a6e97fb 0x39ba600c7731bb1))))) (q (q (q (q (w 0xd642174c099716 0x303e01c8fb0885f 0x2f82610c3a91db9 0x1f2c5f14be18ee6) (w 0x63e3ba818e97c7 0x5aa537ca3b14dd 0x1dd438e416b8d1a 0x309622785768e3b)) (q (w 0x96a482c5f51209 0x29bc3ab87850a0e 0x2e547308dbe8f0b 0x30b63ad8356984f) (w 0x1efa61ac88d13cd 0x213637f8b25109a 0xdea61cc26f0e35 0x289a204c409165a))) (q (q (w 0x153465e872f0dfa 0x142c32481e108c2 0x1f3c3b386a10c5e 0x2f144e246fd8da6) (w 0x1804382851c965b 0x2f16343822a8a3b 0x5f237bcf090ded 0x377c25d4c438252)) (q (w 0x313e0c988d6988b 0x3b7a62cc1f112ed 0x1a8c1ab86771a16 0x96c5b4820b0e0e) (w 0x31a64fe862f01ba 0x208e30084151045 0x1efa635c2a304d9 0x1cc42e5829d0b62)))) (q (q (q (w 0x344c36986ad092e 0x2c4c51387011b5a 0x2b9224bc7c30f02 0x31b60408ae5813a) (w 0x105a63bc1a50c45 0x32567658ae906fa 0x20f2651c6e509a5 0x279a652c2c50572)) (q (w 0x228448e4cab84b2 0x248433e8922923b 0x1a2c4b549239c7e 0x1a2c475491f923e) (w 0x236a65ec8db195b 0x289c6344cd393de 0xc043b3878116d2 0x383a634c62f1c16))) (q (q (w 0x2482670cc8913fa 0x338e450891d0d26 0x2486349869f1241 0x12ae25584df08c1) (w 0x154c51387010e5d 0x1e043e184971626 0x218433744978da6 0x64c73b4cfd8ba6)) (q (w 0x16b4306801b0196 0x160401e85730aea 0xedc3b6855f0b0a 0x35a42e989210caa) (w 0x1ec49187810f86 0x223c5ca89948b5b 0x1be46b48ebf0b5a 0x248c33c87810f86)))))) (q (q (q (q (q (w 0x16b603d8921123a 0x1ec33c81e31181 0x16b431786d30eca 0x11242b941e38f86) (w 0x1d943178a40911f 0x1ec33c855f0da6 0x135c69648c18b5a 0x160430480cb007a)) (q (w 0x112413c85d30b0a 0x12542ba85730036 0x157c4608d29123e 0x16b4319807b0eda) (w 0x170437f84d284f3 0x154c6df872f0b76 0x1f3c36986791a52 0x78c24b86fc9183))) (q (q (w 0x16b403d86791182 0x283c03d41e384f2 0x279a0f1c1e304f3 0x35a22d6c5df14a6) (w 0x1e043e186f919fa 0x1db403d86790abe 0x96c36d89ec8dfb 0x383c6bd840d0bbe)) (q (w 0x3bca460c1e30f86 0x32c24c801b09ea 0x16c42ba85730c06 0x119401e8ca71bda) (w 0x35a42e985850b02 0x1d4446087c31c1e 0x157c2be86fd0eae 0x1db432a81e300f6)))) (q (q (q (w 0x1d447308dec8b63 0x1604232866f194e 0x1be46b48b950ba6 0x16c43e787811c1e) (w 0x1ec33c876d0abe 0x273c4b546fd83c6 0x247633e88ea9183 0x1bf448fc8e900f6)) (q (w 0x24862af85728dfb 0x1bf45f98ae311ad 0xe2c51583bc9247 0x6e43e18dbf138a) (w 0x2fcc4908449066a 0x78c20c807b0cf2 0xedc37e86d30eca 0x2a642bf88f0877b))) (q (q (w 0x1d945f987c3138a 0x239c1db86fd0da6 0xef646e83bd1246 0x16ec2e08b9509a5) (w 0x36fc2e283709247 0xdc61de86fd0abe 0x16c41dec91d11d1 0x112449045b180f6)) (q (w 0xdc40eb8335123b 0x256a19ac1e30b62 0x25c22d8c6930cfa 0x16c62d889590d12) (w 0x1d5c58985af09a5 0x231430385bb0b82 0xcd43e786fd03ae 0x25ca19ac1e306e2))))) (q (q (q (q (w 0x1d443d1437196ee 0xcd44fc45af8eae 0x1a0c476460780f6 0x2da43c246fd91d6) (w 0x26ec75885131d82 0x11942c085db11b2 0x1ec33c855f1376 0xddc3b6860703c6)) (q (w 0x23b4473868311d6 0x1e1619a807b133a 0x6e446e89d711bd 0x8d65018449046a) (w 0x134c007856d1521 0x286c44e89e91d82 0x264c47188d91ace 0x23b41bb88df0d32))) (q (q (w 0x78c03d8679046a 0xedc19a87850eca 0x8d647386070c5e 0x1ea1dbc68311d5) (w 0xcd411a87858dfa 0x93c1c68e52846b 0x26746558928913b 0x141c11a86050eca)) (q (w 0x19e430381e30c5e 0xcd403d86fd00f6 0x181c48e813a846b 0xcd43c281e3046a) (w 0x2574341895a83c7 0xcd60e083da846b 0x7f21edcc071221 0x10044c241fd806e)))) (q (q (q (w 0xf240c888d68a0f 0xffc0d384411186 0xf2458141a78306 0x61c0c588d71186) (w 0x69e0c181a711b2 0x3212303c4231349 0x82c12d4785871a 0x109c5b2842a918b)) (q (w 0x5dc74e80be923b 0x2740c041778252 0x94e12983f4813b 0x190214ec29d04b5) (w 0x6940bb43f59766 0xe7c41d417780fa 0xe9441d439f871e 0xe6c46b49298726))) (q (q (w 0x264e183835692e7 0x10b24cac2f70631 0x26961cc831d04be 0x27da4e7c12b09a5) (w 0x1b9412d49ed9532 0x180a50dcb050dcb 0x2fa301c4cd099e 0x16a520c029004a)) (q (w 0x161202dc1990a66 0x159c77a41998aca 0x159e04b80be8acb 0x2b8e26f850d09a5) (w 0x1f92083c1071795 0x24a649480e301d2 0x142a56ec6bd15b9 0xbd45c24b058eca)))))))) (q (q (q (q (q (q (w 0x3a607481c696cb 0x269a4e0c4231381 0x144424749a78136 0x2ece3b0834e96ef) (w 0x10fa19ac0e10669 0x37ba5e5c2eb06be 0x105a5f9c3c71312 0x37b2653c25504ae)) (q (w 0x35a2655c781082a 0x101c6ba4cfd8bd2 0x8d66f4823499ff 0x3e62688c53d0c39) (w 0x17cc41f4d2b855e 0x34c652a89fc907f 0x22b464d8b9d0de9 0xb6e16d825a9a6b))) (q (q (w 0x64646b81911185 0xd3a6a5c0371d6d 0xa5c1294d53841e 0x109c16281569abf) (w 0x18bc35c4d65885a 0x6e46b8c6510c9a 0x1c8411884490d7a 0x125416580611646)) (q (w 0x35d635186489647 0x21246b28095073d 0x363e07f8f489aef 0x10b21cfc39f1ac9) (w 0x3ad44844d659d42 0x1acc4264d95920e 0x20be43b882e909b 0x367e4a186991271)))) (q (q (q (w 0x160e6e986570b05 0x24c649886891255 0x36ce475868911c5 0x32ae3e28cab1bc9) (w 0x38026dec11306ad 0x6bc7914dc18736 0x227617b889c9b87 0x2eea551c3f71545)) (q (w 0x13a43d34dc99df2 0x36f61078dbc9b97 0x373e102835b1ded 0x19b46e9c5130e19) (w 0x1d64616859b054e 0x33026ecc7bd0f7e 0x17226efc68f089e 0x16742c945c98b66))) (q (q (w 0x294c12d4de58bde 0x1e1c3c48c870cde 0x1be468b87bb0eae 0x3792529c4010f96) (w 0x37a656b8c878eb2 0x38126f5c1af0c45 0x2d5a6f7c1c10d2e 0x1f546c14b578df6)) (q (w 0x38063a985929bf7 0x3c9250bca170ae9 0x1af46824e0b83d2 0x1a7634e8ebc9c37) (w 0x183a713c4db0d99 0x1a4438d460f832a 0x14c10846918d7e 0x335a717c6710cde))))) (q (q (q (q (w 0x50c0974e338f8a 0x50e0b880d906fe 0x23921bfc1e1001d 0x18840b881e31b72) (w 0x32ac2dc4e358b76 0x32ae2dd87831c6a 0x16e40b8859511c9 0x1e0c0f18cab0ea6)) (q (w 0x23920b8c5bb0c42 0x2b4c66b4cab83c6 0x18742a984d11956 0x361c2484cd78b76) (w 0x113c67c85929c6b 0x239447485690d26 0x78c30e851f11c6 0x16ec3c185d119ae))) (q (q (w 0x33e63b286e68ba3 0x4bc3d1858904ae 0x28146dc80d90286 0x17442ad81af1956) (w 0x1e0c26784d119ae 0x5c42dd86210c3a 0x50e0298356825f 0x5c636d83c70b11)) (q (w 0x164a138c5e904e1 0x17b4688455b88fe 0x335e2278c3c8ba3 0x2392688c5130e69) (w 0x156a6ddc1e31b76 0x2c5a2adc5ed0b3a 0x3a58bc4650dda 0x11fc66d8c71199e)))) (q (q (q (w 0x38de2f6859d0a7a 0x231631788c50ced 0x38f62c9875d0ced 0x19ba721c5e7025d) (w 0x3a725c7050916 0x395e08c8e4f8222 0x396e36386bf1ca5 0x1f247f88b770f7d)) (q (w 0x356460b883696ef 0x39a62f78f709ccf 0x9b2736c7810f4d 0x2e02029cff100a6) (w 0xae44424b81874e 0x305c7804885856e 0x44406f4e6f951a 0x164a06fc56b0612))) (q (q (w 0x1ec4a44e718ec2 0x2c8e2998b229293 0x39d641e88ab0da1 0x39e63bd87790ff9) (w 0x193208ec0d30239 0xc640dc87451c36 0xc5a70dc39d063a 0x17dc2694e7f873a)) (q (w 0x20ca746c5fd1d17 0x11e45c5887106de 0x2ad4132822a86df 0xbec4194ab5837a) (w 0x1bd460f88ad0682 0xdbe03d876f06de 0xcf401c80d11dfd 0x2f847a58bc10676)))))) (q (q (q (q (w 0x3792068c1f10ede 0x1092456c5ef131e 0x1b4c5824e8f873a 0x3a660c68426960b) (w 0x128a74ec5ef1c99 0x1942234ccf708d2 0x1f0c5894cf78dbe 0x170c4e34b138f02)) (q (w 0x39c0778f50938f 0x210c1674ea185ea 0x145428d8e1e859f 0x3d72755c1811087) (w 0x11c43324eb381ce 0x15d2761c77303ee 0x5843084ec78ac6 0x12442cd41618c12))) (q (q (w 0x3b3628484909d97 0x1822769ca8b0ae9 0x1b144c34ed98bba 0x31f423c4edb8896) (w 0x1984676865e98fb 0x3b7608b8dcc99db 0x2a1e35f844f150d 0xffe08b83ff06ad)) (q (w 0x331a204c1170811 0x1a6c03d4cc7973e 0x17b62f68d869dc7 0x19ba772c5e71b0d) (w 0x1d5c3c387890b5a 0x1f246b486f90d52 0xc8455486508b5b 0x95420283d89553)))) (q (q (q (w 0x80c12043d986fa 0x1f140974ee786b6 0x3ba62a584bc825f 0x372a775c74314bd) (w 0x372e3a8875709ce 0xd645a2804f160d 0x3bac3c84eef8602 0xc6407781ca9dd7)) (q (w 0x3b840768a089de3 0x18ac7a58ce89dc3 0x159e035856699d3 0x2af2557caaf1709) (w 0x6242164abd832a 0x20ac2b24ef3858e 0x26d42b9418f831e 0xca470c879c8acb))) (w 0x20ae2458b568f3b 0x2f24dac1f10e7d 0x6b4287c0c70a1e 0x16af))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(15,68010120926460533521105029),(19,544759510679549850211432243333),(21,8892402627796626940069),(23,112163609419941),(38,1035941177416278159),(41,132506655170695),(45,47854500018062729147864713368164335623),(61,852055),(67,4462669916623847844076646281920645),(71,4169432591649823129647),(72,1040432131384615062),(73,725166955476254736),(74,508942495712141344),(78,67103020796430335752716433),(81,113260906021007),(84,3837138962656239214599),(85,846777896022474804),(86,1153058958460182727),(88,1013416031379857565),(90,391858251249393671),(91,6778708041),(104,141574580437445222013958393579326310522884),(106,837771247731761301),(110,619043772456578825932416442551),(111,968374535534575763),(116,454892702778236933),(129,468400752277250055),(131,4353823444802960957447),(132,4612194982366663966756),(142,963857191810539654),(145,105015239254048),(149,9224371956933029240979),(151,1139534415682822360),(156,1085494517078237350),(157,1040457421158785193),(160,7047480494406002516116),(161,7342659925882862485639),(166,10847144917140509089798),(171,1819489987813892140),(173,16846012620),(176,53331683172383),(177,279796211351214582156813713412),(178,292758717542432797),(179,906206264896267624863316426793),(181,6789217052029919043685),(182,106115288703030),(184,9445872508950931841197),(187,557121078272726585324201902213),(199,292184680458810123172515741715),(200,85771571437601),(204,531476439183843350),(205,68723503702052),(206,9003096605238333579460),(207,4058752127206894788649),(211,77380587377133459648290849),(212,454899300049502253),(227,454892702778163205),(241,2072663),(245,79169199546399),(246,9003096601389706879145),(249,77379554490089514397728968),(252,17531416839961858464342022),(253,468414498118631429),(254,10847144912193109417993),(269,79172421296193),(271,4612217497064990793783),(282,131956832010345),(283,1126026915335233695),(284,126455716831369),(286,4169459613796873543697),(287,9445872510600937742558),(297,2324550991755692310558),(305,137454054547615),(308,468430992873914404),(310,132506655170726),(312,9445858989355889598647),(316,16107503703),(317,4624934140076169162931527503552660),(325,292187097019033137788999819302),(328,1085489568939425844),(332,131407143452876),(334,105015844151468),(349,8032113996839893140672429026426908),(351,1085489560282382388),(352,563009329264042005),(353,8449514115399096279176),(359,119687788433222472697184272),(360,468426593351049284),(365,1085469776657350801),(380,18135842856281024290144260),(383,1842020080041762837),(389,9335151503865019850899),(390,120411020517574),(393,1153027619627016352),(399,73752924623204367514050724),(402,846777897163456660),(407,828761848849604741),(409,76473560930496214459596964),(410,633901772789443812001715757097),(411,77379738826905519119466656),(412,79172421034033),(413,34088551759894),(417,105007051751446),(422,105014636109975),(432,1819489987679658030),(439,83818490218491243023856135620567292389526567418904580),(440,131956832239721),(441,70126147029208504864309301),(442,3320765254175459262470),(443,12080873493),(444,1085493417432424617),(445,549700692219197856098387468438),(447,1031423831544316038),(451,140752388055195),(459,68726255222829),(463,122105677038002420440104989),(471,1153054010657661100),(474,114905475432480),(475,15435964521),(476,103915996954781),(478,15436906601),(489,7084410015749225414812),(490,9298023808193998979227),(491,1135012671898681500),(492,1135012122142826652),(493,77380587534780337327210526),(503,1432179870104207390),(505,106115690315806),(506,20605305822063862181305002000046735396),(508,16980123700),(511,7932969247040450379935),(513,4353927054535982620742),(516,549710363957796166458557046929),(519,8523220018653901873302),(529,139103724642493),(532,99515802632220),(535,9002880407713986551985),(540,1139516820946346144),(550,508962288800735305),(557,68010047270111171421732997),(563,1153058959735447742),(564,35667149065323535231688772),(566,29140413980717),(567,45084875849733),(569,76171182104311845520310405),(571,463918595878346759),(585,5111761501465224958596606862622853),(587,9335137996365947805877),(589,1013416031312748701),(594,137451705065567),(597,114912321380484),(599,8707894637619850805385),(602,594283460661206683532781674650),(613,224306412503116),(633,9335083938325132976273),(638,436900846203305999),(641,140752388079727),(643,1153060606720876727),(645,9003096605238333579428),(647,7637744768020833730696),(654,8523328117690885988497),(667,563001636575395866),(671,1139543212782469326),(675,8892375605650314879142),(685,1013428127752904905),(690,468429891483238436),(691,62871558931741709610090631),(703,53332152950815),(705,3874280177923510427670),(708,1153060608667254972),(719,626470506182335294945217667125),(720,77380587507742246755000478),(723,6376087572),(724,79172421296209),(725,79172421296160),(726,1085494518890610857),(727,1153060608063275196),(728,126459139653737),(730,3837251556495415623687),(740,1135030266232406171),(742,138553499295900),(744,77379554481080116186833097),(751,132503634845865),(752,123705863938078),(753,14315123785353289572356),(758,8302007728900404797575),(760,1013428127148531847),(764,1139531116677685405),(769,1008928926440464542),(771,1139544861647274177),(773,7084108223439115304990),(775,436900846270685201),(778,12953026612),(790,1031427681043259561),(806,1062977070777794724),(809,1071984270166614182),(813,9445872502353861918877),(834,4353940564784773193801),(840,4612194985665198686249),(846,4169459609948582707241),(859,1049465172316979241),(868,8389435469),(871,8389492787),(882,1139541011611467950),(889,59243416400319521383055493),(891,4095636594410358423596),(894,16108011625),(897,58337681405931764137042065),(910,252566064807373066346919247876),(916,68726725025845),(927,531454996156563478),(952,4169459615997977010213),(958,73753035317191153793925269),(959,12483657775),(962,14905261979071758606377),(971,1841988191922470916),(974,40546159962453105763689113651246317716),(978,972895731106570438),(980,35667149065308140458000406),(1004,213856219611140),(1005,67102393472023290916814995),(1006,216055242866692),(1007,218254266122244),(1008,3557064724),(1009,213858904293420),(1010,222652312633348),(1011,3318039),(1012,224851335888900),(1013,486445941139333188),(1016,67623992074276),(1017,35667370430758769427669039),(1018,3350793),(1019,1139537714419056815),(1020,4353872999243007352887),(1021,4169432591651031146543),(1022,37783101318059662709833774),(1024,3252501),(1025,4847802938558483782921619941998668),(1026,2292169807571370176393482675994628),(1027,3350805),(1030,3320765255823988736044),(1031,4612217502561206722598),(1032,508966138500735024),(1033,3318043),(1034,73751153519582914949652628),(1037,3318049),(1039,3219749),(1040,3252517),(1041,137452846440607),(1043,3350821),(1044,1139542110183596189),(1045,8892375605650516533455),(1046,3285287),(1047,2679079),(1048,10773389486384832880644),(1049,216057927548972),(1050,8449527630047342829733),(1051,217707194990636),(1052,1153054010657570975),(1053,222105241501740),(1054,224854020571180),(1055,139103724904655),(1056,8892362091551220162729),(1057,8191322756459130962063),(1058,213861052039244),(1059,216060075294796),(1060,222657145061452),(1061,1085493418036633764),(1062,77380144785892725405065375),(1064,37479061866046405432672284),(1065,633901773675225362940823044252),(1066,3350845),(1067,3187007),(1072,896281203341713490),(1073,8818584116408255832198),(1075,3219781),(1076,3252549),(1077,619042563678369192688057835670),(1079,270245117183557637),(1081,3252551),(1082,3285319),(1083,3318087),(1085,7342632904285098229892),(1086,224307217989731),(1087,217709342736460),(1088,941349636483694696),(1089,2361467001749404704798),(1090,222853690697250034379781447727),(1092,33853944789819433645621292),(1093,3318097),(1094,8191196629828961018006),(1095,1613906),(1096,77380144848956864352297136),(1097,255033179546521786635035754500),(1098,3318111),(1099,3837377668281373466665),(1100,4169459613798484017169),(1101,508960088569397265),(1102,30225543832836829366861830),(1103,1134992872366907445),(1104,125357748199465),(1105,72846230253995843654844549),(1107,722987208486467894123423760388),(1110,9445804946160092782790),(1111,30225285519868054475153412),(1112,2400521),(1115,123710025187532),(1116,19647369106213181461676036),(1117,32989040254996),(1118,828762948696899734),(1119,1139544861244244125),(1120,1035953273654026336),(1122,71939609694265668510605484),(1123,711647912471830561),(1125,8117288054694178029629),(1154,77380587606841782475071647),(1164,1085491219885859022),(1165,8523260544995784310824),(1166,14905478154053499658272),(1167,15436906583),(1168,712772),(1169,139104395993309),(1170,131956697530473),(1171,132506252427473),(1172,2250741493063529701382),(1174,3837359656632179826705),(1175,4353927054535982366771),(1176,1035937877538447412),(1177,139103590424767),(1178,9445872513899338383553),(1188,117660629925952),(1209,85766269542453),(1214,292766964819157021),(1215,463924093772251215),(1216,855785096552554646),(1217,6936804533563372576901),(1218,140754468593854),(1219,8389492804),(1220,12953575596),(1221,8818399452329718177942),(1222,574473094674898860917516206212),(1223,140753462083795),(1224,544759509646406076895413289100),(1225,855786745819873430),(1226,32989308690452),(1227,15101321420),(1228,531458844581601302),(1229,1139543212447031489),(1230,712724),(1231,56826191963905616159858828),(1232,1013428127551529110),(1233,1035932930072174726),(1234,292763115857379348),(1235,72844791187259170231672977),(1236,3505286745255513260062),(1237,1139544862318362812),(1238,619027450555899340452879655069),(1239,1139543212782575799),(1240,12819202207),(1241,828762947891486870),(1242,4353895502397200211990),(1243,828762948696793238),(1244,101709120978984),(1245,1040457421293019305),(1246,8338387735762541396008),(1247,8560329705974398525606),(1248,9445872510601608880321),(1249,101716972797992),(1250,1153060609204256956),(1251,68010268680581851062206621),(1252,1013428127148458119),(1253,8560320698774204096645),(1254,9334908288592877338778),(1255,75566055071188231870718099),(1256,9335137996365948010660),(1257,106115355779241),(1258,531454995955310607),(1259,30240126828564),(1260,972895730300870806),(1261,9445872508951536042172),(1262,70124818818631641123307656),(1263,7932928714643804070023),(1264,9002857885867424587923),(1265,77380587593330981445533873),(1266,968384434159108228),(1267,8560329705972452130985),(1268,76473561146694288360972489),(1269,75566055012632637669105814),(1270,9445872508949925126301),(1271,15301681193),(1272,105007722922016),(1273,105015844151461),(1274,9445872508950931939516),(1275,9445872508949925167261),(1276,16107995241),(1277,8781695141206178586793),(1278,12819292332),(1279,125352715100269),(1280,1153060607593250925),(1281,5839028244),(1282,1139534415481462938),(1283,77380587521269540660576461),(1284,4563820564),(1285,8523301086745796616327),(1286,9445872513899069612189),(1287,16107503721),(1288,53198639728292136364343429),(1289,130856783601854),(1290,9003029041897000100018),(1291,4026966036),(1292,86867928686625),(1293,42041906555944420478323907749364359325),(1294,140754468847838),(1295,109960826789897),(1296,3320765255821304053764),(1297,2140029502323630850052),(1298,623995533130310267332200071364),(1299,139100905971886),(1300,1080995317645164721),(1301,32989040255012),(1302,30226466255621554296102916),(1303,37783101313563761207377956),(1304,968373436358566035),(1305,72845455265533977341075592),(1306,9335097462319832735908),(1307,531458844581601318),(1308,62871706505693199774892168),(1309,139100905914525),(1310,59380608049220),(1311,9224471039422762541239),(1312,7674732831760427630725),(1313,3837377660034230853670),(1314,4169419059958408093734),(1315,100617327853740),(1316,9335151503865624019122),(1317,5503361053),(1318,1026930679088717888),(1319,9039904516195933970589),(1320,9445602264932789231649),(1321,1085495069048840375),(1322,9445818464106941382829),(1323,9298244508218461790415),(1324,16845750444),(1325,563017031214440493),(1326,508960090515300369),(1327,6778667081),(1328,14026547232),(1329,15905824890),(1330,9445602263833211363488),(1331,633901471333153050184327233708),(1332,1085494518957596873),(1333,16845873277),(1334,554007629043908630),(1335,626473226191728011716364329117),(1336,1026930678417629238),(1337,68727664648261),(1338,1220676),(1339,9002857885867559002276),(1340,1040433780048076967),(1341,4169401049959085973512),(1342,125357747904517),(1343,8449437548707872874653),(1344,35667370430758767011749926),(1345,137454927200319),(1346,8389492756),(1347,4612194982366664007740),(1348,106115557138606),(1349,8389287996),(1350,8389165116),(1351,508962288599375942),(1352,990912328638914717),(1353,73753035317191154129543332),(1354,37386952409108),(1355,9002839869819446468756),(1356,1139543209560957085),(1357,7121298997547969544253),(1358,130856582103199),(1359,14966071328),(1360,927853684095951003),(1361,9224241334949502181530),(1362,391848905400434719),(1363,140754468847806),(1364,41709477842739876053441254036644208796),(1365,1126030763625996447),(1366,62870636653085369849487502),(1367,563005482785480745),(1368,68723503702036),(1369,130856783405215),(1370,3837386693621563334694),(1371,32988906012701),(1372,4353724365611360108575),(1373,68727664943205),(1374,436884902009708561),(1375,7084252354570109820981),(1376,9445818464106941358256),(1377,113260906135695),(1378,9445602261634590703761),(1379,653661659850430338636724617220),(1380,596759340850327303037004316812),(1381,117658348609669),(1382,66497856833787026402869393),(1383,8523413684433733386406),(1384,5192891141994123632034088530215056),(1385,1040455223679312073),(1386,972895730301067411),(1387,1126023616330735799),(1388,106115557081245),(1389,47832917008403),(1390,9003042556540749717573),(1391,73752887558569537844977832),(1392,77379554359465331444269213),(1393,131406270963909),(1394,62569327476838052316414088),(1395,5192920848324896149784143588851868),(1396,9445872508401847091374),(1397,8781695141208258961583),(1398,1085473625417883808),(1399,77378373727311667630702749),(1400,4868293345967529398097962876371080),(1401,77380144799408473029337248),(1402,77379554476576516559077533),(1403,901257829432703996034072281156),(1404,4169432575156343152648),(1405,508946894631018513),(1406,19647295310230786880356356),(1407,9445818439364641202336),(1408,8523251547150365376687),(1409,77378373745326616365760657),(1410,1139543212379906212),(1411,869295895434641574),(1412,12953575478),(1413,846777897163235461),(1414,9224412490427845296295),(1415,846777897162416149),(1416,126457259827241),(1417,139104396026044),(1418,6308945942),(1419,594281647124804217713315405895),(1420,1022420481855627428),(1421,1022418282630906004),(1422,1153058956312453295),(1423,77380144857962415681773744),(1424,1013428677844189334),(1425,4949502223727066353885304951480337),(1426,9445818460806728720560),(1427,9445872513899338244253),(1428,9261364533069014925476),(1429,68009751991577410062631048),(1430,9445872513900344877244),(1431,8449437547608159715461),(1432,1076461478293684399),(1433,9445872480361213518005),(1434,828762948898250902),(1435,77380587498742194661343389),(1436,1013428677844287638),(1437,137453853196399),(1438,9003029036947452944562),(1439,35737819324445),(1440,56631627399206),(1441,131951059410985),(1442,106115154485398),(1443,132507124637873),(1444,6494006103054195196039),(1445,10470203527),(1446,131954818285649),(1447,1013428126611865759),(1448,139101174472878),(1449,1153043558652370966),(1450,140753461821619),(1451,62569032400989367489888392),(1452,9297978754048064987190),(1453,1153054010657718444),(1454,9298194926832661831741),(1455,77380587507742247090569374),(1456,309519165997544756919897989124),(1457,4169401049959085973511),(1458,454896551404675113),(1459,1153043562075881631),(1460,1044962122512392367),(1461,34156250045217882449068076),(1462,508942496181780497),(1463,1080989267109158966),(1464,1026930676807311390),(1465,131956697792617),(1466,1026930678417924150),(1467,4888650043762668118140310682845318),(1468,7379517371482253041727),(1469,391848905400557599),(1470,562985691240456221),(1471,508966136420106257),(1472,562979093835259945),(1473,1085494519158726825),(1474,454896551270432809),(1475,9002857885867424759941),(1476,563009334029361188),(1477,373841655125557252),(1478,4169432588350818648072),(1479,828761845627920457),(1480,120410953269398),(1481,31131979875570177766735876),(1482,139104395993295),(1483,752158315597078564),(1484,106115355779217),(1485,1837530776884428881),(1486,463926292258414633),(1487,53332421115935),(1488,815247201609703581),(1489,9335137996365679403184),(1490,508942496047636512),(1491,47832447107091),(1492,1139543211305771167),(1493,7315496980),(1494,4169450606598088564777),(1495,7932969247590541836447),(1496,968380035039142047),(1497,950363987329343654),(1498,1153060607257723039),(1499,9002880406064719110308),(1500,1080994217999442092),(1501,37478951172067865758367772),(1502,67103315944335515105501319),(1503,139102650900639),(1504,463901001410486280),(1505,3837386691973973729321),(1506,4169428057811008667684),(1507,972895731106570441),(1508,36059670601442674507880189687623368720),(1509,77380144655278989490167977),(1510,62871559003799854209179781),(1511,139103120662718),(1512,463926291855745065),(1513,869299193969549462),(1514,62128917159968),(1515,463904850171043881),(1516,7932964725840985636894),(1517,7932996253789706584092),(1518,563012082607079492),(1519,19345063877848428137775132),(1520,468430989786751023),(1521,1085489568940286109),(1522,563012082808430628),(1523,61964864639088882328150149),(1524,175375997321260),(1525,2361467000100271521822),(1526,2361467001749538963486),(1527,8389099579),(1528,8389091357),(1529,139104395731133),(1530,1153060607727509676),(1531,73751559392992931148497044),(1532,9445602263833278406813),(1533,37480832969667857997201452),(1534,463926290647785513),(1535,33852284393686771224117264),(1536,2089249138005804045390101610545156),(1537,9002880406064719110292),(1538,139104396099806),(1539,1153060607727427743),(1540,30226023524754383364472836),(1541,139104395968702),(1542,1085489568940482741),(1543,3689691127350883926025),(1544,4353679326866038972454),(1545,8389009453),(1546,68726456885325),(1547,8389140539),(1548,563007134804615245),(1549,8892199941621991858333),(1550,1004420927289032734),(1551,4353900032388126400519),(1552,8389042205),(1553,1135039613288546406),(1554,55530840727572),(1555,139104396026081),(1556,454906444660129796),(1557,35667149065323536439697440),(1558,1130507972356915350),(1559,1153060607257665695),(1560,77379185420047264759857182),(1561,1135029716073283614),(1562,38552297673997003336499990401490591894),(1563,860252403705200678),(1564,4169459613796068098093),(1565,9445818460808339390640),(1566,486445941273698372),(1567,53332622434333),(1568,9445602263833815474352),(1569,67103463518288104782012566),(1570,564567459035597412695129890952),(1571,141295566585920),(1572,1153054011261960382),(1573,8781695141208057897161),(1574,1085494518957662409),(1575,85768417058849),(1576,1135012121739755550),(1577,1004420926617862174),(1578,1139543211305844895),(1579,108312969494662),(1580,8855473044871222468647),(1581,562985691508899871),(1582,468396903785209861),(1583,76171551048213166906933438),(1584,60480052568102),(1585,8892199942722308931744),(1586,7932955736241568268447),(1587,57181383303245),(1588,76473118420332918898876597),(1589,1085494519158792367),(1590,512567931169877181789862240392),(1591,9445872510601608528045),(1592,999917878961954963),(1593,1139543211641372853),(1594,8389271629),(1595,77379554490089513994674333),(1596,33853944789827131569438764),(1597,626470504595802700874704461969),(1598,27204004132632391682940934),(1599,619041958920279965994392551591),(1600,9445818460806795624557),(1601,1085494518957547686),(1602,1819489987478298665),(1603,1130527215958171846),(1604,139104395632813),(1605,4219251282054889266484086431613062),(1606,8892371097102147199126),(1607,8265141262350749859990),(1608,130857119236286),(1609,1139543211775549621),(1610,42540427909027770981550462414351483036),(1611,745540),(1612,76473561164703735578198173),(1613,495452590638030889),(1614,132506050896044),(1615,9445818460256838688944),(1616,1085494517548261569),(1617,1139541012484047021),(1618,1842034374364053553),(1619,864796144030818462),(1620,1035888394213187625),(1621,2072790),(1622,15435898921),(1623,68727664549917),(1624,1004420927825969182),(1625,1026943325016195102),(1626,968375087236792479),(1627,4612194982366664065072),(1628,132504104681649),(1629,9261364504478491115668),(1630,15436415081),(1631,999917328869679127),(1632,563012082808430660),(1633,981902929958609095),(1634,72845455265533976401526924),(1635,1837530776883953695),(1636,70125667467949770584162437),(1637,8389492827),(1638,563012080190726176),(1639,8560262142083443769477),(1640,70126110225837986101665990),(1641,15302197353),(1642,9445858997602965242062),(1643,486445941273698377),(1644,7969916788280344584325),(1645,8191327264457543311495),(1646,8523395679932774531204),(1647,968375087236817055),(1648,1139543212379529397),(1649,125357748715625),(1650,3837359659931050475552),(1651,15089670863666976956420),(1652,35667149065325183559393312),(1653,4612154448320548937801),(1654,6612357717889013334045957464637512),(1655,277331515718200808123054522372),(1656,277331515718227831920043532349),(1657,463906499438460975),(1658,4353895502396998729735),(1659,76473561133181838802059428),(1660,9335156015163040694444),(1661,436893149621911583),(1662,9445858998152788189403),(1663,1153054009651110047),(1664,722988418740655753939327975428),(1665,67102393314367063764467750),(1666,563017030878896181),(1667,1076486768202145926),(1668,1076488417469587590),(1669,122608969900183),(1670,53332622712861),(1671,454892702778335252),(1672,77380144848943670346965168),(1673,9445872513900143747292),(1674,4612194982366663966780),(1675,132506654875825),(1676,468429891483254792),(1677,77380144830940816776732848),(1678,139104194404542),(1679,508960090515644448),(1680,224853684822022),(1681,9445602263833815384224),(1682,70124486732196270763475077),(1683,51682885427231),(1684,126457260343401),(1685,797212457570738214),(1686,30225949719762040749342724),(1687,62870636653085369849487496),(1688,77380144857964063808282807),(1689,73753367372096930460377261),(1690,118478862856832460708495401),(1691,10219933115482406223945),(1692,99516339626118),(1693,69520245219352135872135336),(1694,37480832969667857997201445),(1695,633901773675085733208218075309),(1696,4612194982366798454852),(1697,222852783928990245327164710916),(1698,9445732866023918813356),(1699,70125114020586610859188256),(1700,58337681405932864185557137),(1701,2656506796896321347588),(1702,1035925232349929606),(1703,77380144848956865694474416),(1704,8449437547608159789189),(1705,8523251547150365376647),(1706,6778593300),(1707,508966138433806372),(1708,68723839180832),(1709,77380144799411771564171424),(1710,1153054010657718447),(1711,4095460943029506244638),(1712,77380144799411771899830473),(1713,8892344075504718184593),(1714,633898146602654564595169460256),(1715,1044962122311262409),(1716,1153058959735447774),(1717,1153052361591742654),(1718,1153054010859184318),(1719,1139540463197888669),(1720,604187283428337088971148689572),(1721,1153052361591603359),(1722,73753182900152593737654468),(1723,279801652587471656091822325789),(1724,68176163799068),(1725,139104395583647),(1726,53332622712863),(1727,292768063391268881),(1728,8818075149170713051206),(1729,77379554490089513994952861),(1730,9445746394416664535185),(1731,999917878962176135),(1732,436884902143983647),(1733,436884901674221599),(1734,8191322758108935348359),(1735,1787976884513071108),(1736,77380144857964063808102545),(1737,67624126308374),(1738,9335052387280023371806),(1739,1130525566757953671),(1740,4501537032622733451317),(1741,77380144857966262831538351),(1742,138554573168781),(1743,1080973873946370102),(1744,1013430877135978650),(1745,8781695141207319584934),(1746,1135039063399170237),(1747,999919528296767623),(1748,4169459613797343305769),(1749,680108419080183858),(1750,1139543212245295261),(1751,855786745887121574),(1752,2597141),(1753,15436677225),(1754,436884902144081949),(1755,9445818460806795878576),(1756,999919528296767638),(1757,139103321989303),(1758,8523251546600273862791),(1759,139104396026076),(1760,292768064196567069),(1761,68010268698602296885616785),(1762,8449437548707872800916),(1763,562985690770702365),(1764,2515276312909971273525938507595804),(1765,1139535514053419196),(1766,824256599485046934),(1767,1040435979809628329),(1768,1031424932129874068),(1769,1080995317645107374),(1770,8892145892378008592529),(1771,8301958157414907936913),(1772,77380107892408975294390422),(1773,8449455565305607004329),(1774,5839044630),(1775,68727060865097),(1776,1085495069048881318),(1777,71636529450430094686429326),(1778,1013428127752855750),(1779,123709689569481),(1780,8302003217603390611639),(1781,77379554490089513994657937),(1782,77380587633871626241040558),(1783,454917443333562409),(1784,68723503636517),(1785,131957436235919),(1786,68723033915437),(1787,77380513590157164810723488),(1788,391858251249369095),(1789,72846082666534654589804701),(1790,72846562344937562689806512),(1791,7231929911395786563693),(1792,1103503968993730758),(1793,562985691710218269),(1794,468429893161000996),(1795,1085494519158989001),(1796,9002961468658854166676),(1797,17531453724441157293981700),(1798,1153060607257468991),(1799,139104396042430),(1800,15089760920264280948740),(1801,62128917061649),(1802,1071983720276877513),(1803,70124486754715918436475046),(1805,70126147029208501911461908),(1806,1130525566690705558),(1807,8781650096413811916950),(1808,1130525566757953686),(1809,1085494518890610878),(1810,1031430430090764457),(1811,13429734148748914237484),(1812,1153060607592603709),(1813,131957302001805),(1814,8744747577974843482260),(1815,71939646596776408078729384),(1816,139104194404535),(1817,9335133491666540544206),(1818,569519521424225367597751271623),(1819,8560302678328783478967),(1820,1139543210634780829),(1821,140752388079739),(1822,71939609662750368669941926),(1823,126459138875433),(1824,454893802491289620),(1825,9445872500154771898583),(1826,463926291520200745),(1827,594282856124500891624589729940),(1828,5192923328738667914020240177209492),(1829,1044962122311327951),(1830,139104194666718),(1831,968374535333134468),(1832,2990417),(1833,247606143699950350403966746630),(1834,121509458256037),(1835,118209782145156),(1836,531458295094239270),(1837,2535581007850779731441294495596550),(1838,1139544861311647922),(1839,1139534415615705294),(1840,139103322218702),(1841,1139540462862344349),(1842,811028),(1843,1783494176277905440),(1844,139103322169534),(1845,4169432590551519699012),(1846,1139544861982818492),(1847,37782252628212986369548334),(1848,999917878962077875),(1849,68727664689229),(1850,37480722248663321169739820),(1851,1918587496001439842308),(1852,4612240023311276949550),(1853,14315123789751604518916),(1854,14362787959),(1855,562985691106394148),(1856,26296165952668867930267652),(1857,37783101318053065304211462),(1858,1013428127752831126),(1859,77380144799411770892746909),(1860,508963937866604583),(1861,122609976590540),(1862,14967038156),(1863,562985691710398512),(1864,68727664549933),(1865,688330328327469298499432202258),(1866,999917878961823879),(1867,999917878961578119),(1868,436884902144081951),(1869,1013429776953213073),(1870,139104194666711),(1871,139103321907359),(1872,292179843464115451662010851334),(1873,30829305680793252013326340),(1874,1035953270835454006),(1875,35667149065323534828773383),(1876,18611017558423014092934938014148599854),(1877,67103316020913201512439958),(1878,7896107245602079424593),(1879,71939646596753318401589398),(1880,1071983720276615337),(1881,218256615055366),(1882,139103120662711),(1883,2656412220204165152772),(1884,161079661477892),(1885,72241029379841192283472006),(1886,4169459613798484222000),(1887,77380587593335931865243849),(1888,139103053660317),(1889,4058752127207096115207),(1890,99517815898244),(1891,163859),(1892,139101174472756),(1893,569519521387309359252768997510),(1894,1035942826683719814),(1895,35667370430758766541848598),(1896,53332152868895),(1897,8389099540),(1898,8560329705974398263431),(1899,1918587497101152796676),(1900,53331683303455),(1901,68727060668489),(1902,968374537145335967),(1903,1126030763625996460),(1904,37387757854749),(1905,7584014377),(1906,8302021240249378291847),(1907,55315034761450421757214855),(1908,70125261608051102956265608),(1909,68726725320777),(1910,62128916791313),(1911,106115154485383),(1912,722987208302000453386596843557),(1913,292766963879632913),(1916,468429893160902701),(1917,1842007985816510510),(1918,1103486374659940518),(1921,8892402629997261234384),(1922,161082346160172),(1923,17531343052985563626119172),(1927,4612194981816908029993),(1928,851242456342577193),(1929,1728532),(1931,68723436593188),(1932,14942326625993236824068),(1933,6778740809),(1934,8322023476),(1935,468429893160738821),(1939,508942496182009897),(1940,463904850170945558),(1942,855784546662424726),(1943,563012082741321801),(1944,508942496182009901),(1945,563012080190865453),(1946,13221158932),(1947,4501284810151336255514),(1949,30829748429675369062522886),(1951,68727664730189),(1952,4538430527368699109414),(1955,222852783929048802568687697964),(1957,4353900032388126728239),(1958,623997346186962259453308027039),(1959,292173496603584993958035865641),(1961,4169432579004164341805),(1962,45084876267529),(1964,4362510365),(1968,508963938873499696),(1969,9335079444064575684662),(1972,3837377657284981751813),(1975,14499388562457818710020),(1980,569519520464782982939780833430),(1984,8892402623949275848863),(1985,8389353532),(1989,563017030409134125),(1994,1013431426824650909),(1995,123709890871453),(1999,76471273520681237493497884),(2000,68726725025851),(2003,9445602264933595349041),(2007,722988418703555085364703068164),(2010,4169450606598088564753),(2012,3726535066004918345748),(2025,8560329705973257527431),(2027,106115691372716),(2028,7121271975400583823510),(2029,468400752277233669),(2031,508966138500735047),(2040,132506655170758),(2044,30240126869509),(2049,824256599887757462),(2055,309515235992425754702242693124),(2058,1783461190794838047),(2060,106115154231348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1270cc2d715b1 0xb247474bc58592 0x3bde3fd87fc9deb 0x1662523ca471fb1) (w 0x10b228bc5130a2e 0x19ca132c26f04ca 0x3640a44eff8c5e 0x16cc09a4f0181a6)) (q (w 0x3c261ca8e0a826b 0x3c2e244806b0979 0xeac786c6c70f31 0x39fe17a8e7e9e2b) (w 0x184430684f90a75 0x52c1ea81529e43 0x2c1441a819c8297 0x179c6dc43d58eca))) (q (q (w 0x36961e18da4906b 0x30ea6bfc1891afd 0x31d43084f238f92 0x224636e88909e4b) (w 0x3cae36a86af0e71 0x21a79cc4e109a5 0x292043c4cf0b86 0x2b443dd42ab8556)) (q (w 0x3cf6154825a95a3 0x3a0b9c1730c49 0x3d0e66e8115021e 0x1ce439b827f1e79) (w 0x19ec61e4f3d86fa 0x1eec514843e987b 0x3d1656c84429453 0x2f8a7a4c2fb1c15)))) (q (q (q (w 0x38645814f518bfe 0x3441b74aef95de 0x2c0e2a48d1a81a3 0x278e16c8b5113c5) (w 0x12425a8c6d50339 0x166a68dc30d1b4e 0x146c1554e19822e 0x3fc4029848e8557)) (q (w 0x158c70583408a37 0x1f2c6b44f578e96 0x12d625a87c09eb7 0x2f23d2c98f0f49) (w 0x14243d24f5d9732 0xf9479447a58a1a 0x307e60f8cf49e53 0x28b24f1c7d113c5))) (q (q (w 0x1bb46764cf58036 0x3d9649989849ebf 0x15d249ac7c71269 0x3d9267ac57319ea) (w 0xd2c2cd4f678f8e 0x17bc719434b8ec2 0x155c3598d909c67 0x1bfc2fe8c049b23)) (q (w 0x114400c85769ed7 0x112c2b94f6d839a 0x20ae350882a9ee3 0x3b52204c1a10811) (w 0x1ce276ac62f0d4a 0x4441a94f738f96 0x3be47834f758612 0x3dde13386449e0f))))) (q (q (q (q (w 0x33527bdc2610855 0x1f2c6244f7d8f0e 0x37b41548a1c9893 0x33ea6f6c7810f7a) (w 0x1a3c11e4f7f8a42 0xa427584609f0b 0x1afc3f58c248053 0x1d6c1a744eb889e)) (q (w 0x1e242ef47eb8f82 0xa727c3c7370f72 0x46a14ec37d04ea 0x17bc2c98b210ad6) (w 0x320e3a88c829f13 0x296e52d87451701 0xd5a2b3c54b0acd 0x81432986751a16))) (q (q (w 0x2c8c4764d0b8d52 0x3f4a7c6c8db0d3e 0x27f406e4f8f8912 0x2bac15483569f23) (w 0xdf47c84f938416 0x1da4180862f06ae 0x36c2b5875904ae 0xdf41a283289f23)) (q (w 0x29a42694f998602 0x192c27484610dd2 0x26041dd83210c9e 0x2c3b4862f01ba) (w 0x36c2b5875904ae 0x3e647c840db8ada 0x36e3b480d701b6 0xc0406d8a590ec5)))) (q (q (q (w 0x95c12c87690c5e 0x1d8c6b3815a81b7 0x9fc19680d70efa 0x774327864b09d2) (w 0xc04317820b04b6 0x1d8a06ec0db0ed2 0x34c06b83570f66 0x37433887690602)) (q (w 0x9fc19640dd8c5e 0xc863b481dd0c96 0x3741908b6904b5 0x36e180862f01b6) (w 0xcb412d856f1679 0x123c3be86d709a2 0x240f089cb0c96 0xeec12d40dd8ed2))) (q (q (w 0x117c190832d0dd2 0x374327864b0efa 0x83c00781e11396 0x18bc338866f15d6) (w 0x37606d87690602 0x78462b8f8f08c1 0x133c3748a250c96 0x18bc52c87630ade)) (q (w 0x31a406d87690602 0x3a2b6c0dd0df2 0x193c016877d1f1e 0xc0431781dd0642) (w 0x15b4190c0db0ed2 0x3c4e5848e8adb 0x1c247c9867300a2 0xc04317856d0416)))))) (q (q (q (q (q (w 0x34ca06ec0dd01b6 0x12347e9448f8ed2 0xeec37d86e88adb 0x117c196864b09a6) (w 0x18bc007802d18ae 0xdfc32743bb8ed2 0xc8412d8a150776 0xc04339866f0416)) (q (w 0x3742b680db0ed2 0x1e6c374437f8c5e 0x96c3b1820b0a8e 0xcb42698a150ad2) (w 0x193c325877d08be 0xc04190800f03c2 0x18bc2b680db0ed2 0x3741bf848b090a))) (q (q (w 0x37637189fc81b7 0xc8606d86a111d9 0x33da1bfc5691491 0x1da40f084d308be) (w 0x15be2a78b2a8777 0xeec007856b1cb9 0x1da4180862f06fe 0x129a37dc48b091a)) (q (w 0x238c46d8533143e 0xc607a80308f37 0x1a8c33c879b1185 0x1e6e06d84650d4a) (w 0xd5c4fe81dd1029 0x1da4180811101e6 0x2e405d82ac81e7 0x13b44fe8c651322)))) (q (q (q (w 0xcb432883cb0772 0x78422f80f50062 0x1e6c04180f3001e 0x199c3b483010c5e) (w 0x133c24680db0cd6 0x1af43c988ee8063 0x23841d184288173 0x2aa419680b911de)) (q (w 0x78422f87770ca2 0x4442c7800f0ec6 0x18bc1a7835706b2 0x36c33587690602) (w 0xc8437d8031091a 0x238c7c688c28173 0x37606e80b88177 0x1da40f0845f0ca1))) (q (q (w 0x60c21588e081e7 0xc8c1418623055e 0x4cc66e80df0b46 0xf7418083471b9a) (w 0x12ac2738f7513fa 0x1ed40ee86510052 0x1d8c1c287ab13fa 0x374079800f0ad6)) (q (w 0x1a8c3b483010c5e 0x133c24680db0cd6 0xc605c83210062 0x77437180890505) (w 0x10bc7ba887b1512 0xc041ac83fd1fae 0x19ac05c80310ed2 0x1e1c3b1403181b6))))) (q (q (q (q (w 0xc0431784d30ad2 0xc6018848b0ed2 0x19e4044c07b11c9 0xc601880db0173) (w 0x1da40ee83cd0659 0x37e59888c481bb 0x300c54b83b31512 0xc43b4830106b2)) (q (w 0x4ce3c48ace81e7 0xab63b481dd063d 0x236c47682c90e35 0x2a240ee8bb6863f) (w 0x2cc4191c7691fae 0x19dc18083591aa6 0xe16018862f041e 0xd644c08b350645))) (q (q (w 0x2a241df80de8647 0x34c0078b870766 0xd6407983850646 0x37e01887690602) (w 0x15ac56a8e850b45 0x2392079c07b11ca 0x19e403d80f30222 0x3ce01880db0d46)) (q (w 0x2cbc00781190111 0x46447243238602 0xaac52080ba870b 0x2e940c18089022e) (w 0x78419686510716 0x147c35e8385001e 0x19dc3768da90e36 0xc0431783230692)))) (q (q (q (w 0xb2403d80310d46 0xc8435086790ed2 0x2ee07980db0d4a 0x23bc5468add0f31) (w 0xc04317832d0716 0x79c80143238ed2 0xc040dc81dd0456 0x2ec19180db0cf2)) (q (w 0x1a9446d83210592 0xe8c76940bb81b6 0x1c6c2918e828647 0x83c33b86ed1b52) (w 0x23bc19184290066 0x236c47182c901c2 0xc435186790c5e 0x2ec06d86a50642))) (q (q (w 0xcca05dc0df11c2 0x96a06fc20b0692 0x4c432886e1139a 0xc9c69c802d068e) (w 0x19dc3848a27065a 0x3c0f083bb01be 0x18bc1bf8119022e 0x2ec01887690602)) (q (w 0x32aa016c0bb1956 0xb605d802d0222 0x83c33b87b706ad 0xdfc2fe83bb001e) (w 0x2ec018802d1956 0x3cc31783010ed2 0xeec07b80dc81bf 0x20fc3e28a0d13fa))))))) (q (q (q (q (q (q (w 0x37c2cc85a31cd2 0x32ac1bf80f30f02 0x1a8c01880bb005a 0x18bc180876901b6) (w 0x227c55f8952805b 0x6244874031862e 0x22ac71340bb91a2 0x3762278a3c81b7)) (q (w 0x203206fc5610a6d 0x109c3cc828909b2 0x3ce6ac8c17085a 0x53623d882f0299) (w 0x1b4c0ce8e551609 0x1d5c3c489e68643 0x78476283288647 0x37aa192c3250ed2))) (q (q (w 0x6bc6b143338ab2 0x1d943e28dec870b 0x49c0bf43bb8b8a 0x10be3e3850687fb) (w 0x4ba267c7cb19fd 0x1d944f4412f8bd2 0x14de3e18c6e8a0f 0x1742138c78704e1)) (q (w 0x146442145d18b3a 0x19462b48ee48a33 0x1e92333c6ad1605 0x1f1c4e0466b8bfa) (w 0x1c262e38b368df7 0x3462083c775020d 0x180475547758d26 0x21e00580868f37)))) (q (q (q (w 0x4ca3d2c29d1e79 0xfc0a641338eae 0x125e3568496829b 0xf52340c6811569) (w 0x113c2b243d58da6 0x1eae3b389048acb 0x2dda3d9c7731d9d 0x1dcc60f47b580a6)) (q (w 0xf5e64a83d6902b 0x2c8a417c8851d51 0xa7c0524843842e 0x238a14fc0c7017e) (w 0x1bf434487d5163e 0x2a2453c82a711d6 0x221671289d3077e 0xfdc7eb89d31c2d))) (q (q (w 0x90a1fbc2051b9e 0x3c8a442c9d3110a 0x1a244a048c58aa6 0x2c407b48d19272) (w 0x1e743a8867281ef 0x282c4ee83b301ee 0xb0c1b88489040e 0x1ec33c800f00da)) (q (w 0x27e403d40f786be 0x389444283268f3b 0xc143ce876903ae 0xd7c03d867901ee) (w 0x1cc16189f881ef 0x23ba07bc07b01ee 0x1ddc13142c383c6 0x21f40828d9911b2))))) (q (q (q (q (w 0x3bc17f82f50e3a 0x157c3b688dd01ce 0x1ec47686830d1a 0x3dc24a899d11be) (w 0x15d424d837685ff 0x283c2af80f705fe 0x3cd470d40f780f6 0xe8c075900e85ff)) (q (w 0x1ec33c82fe8937 0x11241b9872885ff 0x38b40a54373873a 0xbfc47048859b3a) (w 0x109c0af88d885ff 0x3ec1ab83dd1b9a 0x3c2c385810612 0x26ec1028f8f08ca))) (q (q (w 0x17d461a49058c5e 0x394c0d280fb04ba 0x2d417a88d90e3a 0xe7448288df16f6) (w 0x39c077847311c2 0x18bc17f80e106ee 0x1ec33c855f0caa 0x9e41618217092a)) (q (w 0x1db40f180f7061e 0x27e403d86fd0c66 0x223c09d40b580f6 0x1ec2af86fd11ba) (w 0x2d63ce80b504f2 0x1e2c56c812d1545 0x4ee2f0837681ef 0x3e0c6658cf1192d)))) (q (q (q (w 0x38ba13cc55f098e 0xbfe39986710536 0x134c36a86f91e05 0x154c03d867914d2) (w 0x33f2239c62f016a 0x31da263c7c90f0e 0x11ca2f0c5bd0bd6 0x37ea239c0b5098e)) (q (w 0x389446e478b8b7a 0x1ce436b8a4b04b6 0x1a2c46d884105d6 0x19e43c588eb11ae) (w 0x1e762f487c90aa6 0x15d407284770935 0x178446b44778abe 0x195c6ee449b91b2))) (q (q (w 0x11dc24d8105154a 0x1f242a9849500f6 0x238431988eb016a 0x157c05a84730f3a) (w 0x237c0f188ef00f6 0x9cc447864c88ef 0x1ef44fe86d71a9e 0x11dc3e487870bd2)) (q (w 0x2d403d86790abe 0x126e4fe8dae88ef 0x237c46e8e7f11c1 0x212c0eb81b905d6) (w 0x1e763e480b48bc3 0x19e43338b2509a5 0x1e7423b80b500f6 0x23640c4842a9083)))))) (q (q (q (q (q (w 0x17cc3df884d07ba 0x134c47088c30dfe 0xabc17582ed0bc2 0xb0c23b80b51082) (w 0x1ec65688db0f3a 0x11cc47545e188e6 0x9cc42584d288e7 0x1b5c52a8d4f0dfe)) (q (w 0x19e41d782738aa6 0x8ec6d785de8f3b 0x22dc42586670466 0x9cc4fe88db0f3a) (w 0x178423b80b50cf2 0x1f2403d84730d16 0x8ee48f8233816a 0x332c13c863b192d))) (q (q (w 0x27c43dd427380f6 0xc8c47088d90312 0xabc68b85f51186 0x3c8c2d68d9114aa) (w 0x19e42a986f90f92 0x334c11d80b500f6 0x3c8a05ac23300f6 0xa6c33842339a2e)) (q (w 0x295211dc75714b2 0x19e437c84c7124e 0x268c3de42798f92 0x1e1c2f482450496) (w 0x118400484d3004a 0x74c39c85430a9a 0x16c417086d706f2 0x1f2433c82791a52)))) (q (q (q (w 0xe74316893084f3 0x23540c4842d0716 0xabc17582ed129e 0x134c489854d1e56) (w 0xc8e69485b112f2 0x1be468587b519c5 0xe74316892a88e7 0x23340c4842d0716)) (q (w 0xabc17582ed128e 0x242c269854d1e56 0x16c4191868912be 0x17cc2f484731a52) (w 0x15f41d789fd0bea 0x2d413c87c903c6 0x4142c1432380f6 0x2d403d86891216))) (q (q (w 0x4146938912820b 0x41605a807b11a2 0x146c5b88d2716e9 0x174c2fa85f3020a) (w 0xc8c03d80b50afa 0x338c6358a58820b 0x1be42d68d690f7e 0x16f401844738f92)) (q (w 0x1ee223bc2f503c6 0x150c2a684d30f0e 0x19e47c381050f92 0x4143e484731a52) (w 0x146e03d80b504f2 0xc617a81e30061 0x3c0188477139d 0x6e40eb81d91262))))) (q (q (q (q (w 0x134c46885b11a52 0x23fa018c07b016a 0x292c2c1c8f70d12 0x5422d6c55f00f6) (w 0x1d743be864f0052 0xe0c2de8a4f1b42 0x2df446c45e186fa 0x24c46ed89c311de)) (q (w 0x78c2f085830b5a 0x16c45888d290cf2 0x1bfc269832311a2 0xdf44d8810508e6) (w 0x9e428d870104b6 0x5422f0c07b016a 0x11dc1c2808d01f2 0xc4498800d0b5a))) (q (q (w 0x17840dc81d703b2 0x34a44c4838306fa 0x96c19188d10b62 0x1bfc269870114b2) (w 0x9e408284730a36 0x1f245ad807b016a 0x2d403d8279020a 0x15342be81f28063)) (q (w 0x2d408280310f92 0x24c407689d6811b 0x160c32681b903ae 0x1b5404685c309ce) (w 0x34a42d888d10062 0x9e4191810508e6 0x23b405a807b0cf2 0x23634c88e28063)))) (q (q (q (w 0xc603d80b50062 0x134a082c7cd1b05 0x14a430841518a86 0x9643868ede83e7) (w 0x444765425984ae 0x3f5c1a74323801a 0x3044115437d86b2 0x1a8c22e864e88e7)) (q (w 0xdb41b5833e88ef 0x18bc35189be86db 0x159e04185668a37 0xbfa2c1c5ef1b0d) (w 0x19bc0f081d70956 0x1a840ce850b0c5e 0x195c38e42ff8ed2 0x16b62ac8cc48957))) (q (q (w 0x96a2d8c1e312c9 0x62421341ed83da 0xe7421645e1873a 0x1d7c18381ec8e3b) (w 0xa3c14b866483db 0x1ed633586248f3b 0x188631084e10c49 0x2962420ce351c01)) (q (w 0x139c668484d8e0e 0x7c43d444b98972 0x330a45bc76b0d16 0x16f42dc48d1938e) (w 0x1cc69245b98252 0x5347b8818e920b 0x2e9c56d8ddd0cae 0x1ec3b6855f01fe)))))))) (q (q (q (q (q (q (q (w 0x5360ec824a81ff 0x58e11681630455 0x12d20c7c4591dd1 0xbc2094c7870252) (w 0x110413a8ad11bee 0x1ef213ac401088a 0x275a178c7870bf6 0x30ea220ca2b1252)) (q (w 0x379c66744458f96 0x195e1f28e98896b 0x32ea493c5dd1091 0x1d4c70449298e9e) (w 0x15842b183749257 0xd4a498c57b0aea 0xf946bf49918602 0x7c413689789347))) (q (q (w 0x120c26049bf83ce 0xcac0dc8d568907 0xf1c69f49c18d7e 0x33ac3a38a5e878f) (w 0xa0427886ea9387 0x14d40c586108503 0x1824252871e89e3 0x1afc6658b9a894b)) (q (w 0x274e5988d3a939b 0x1ee216dc2e705b5 0x1d4c42049dd8e9e 0x279e0398cc89083) (w 0x36a4f4c5dd1019 0x1b3466540db907a 0x7b2505c8ab0996 0x158c07841ed8eaa)))) (q (q (q (w 0x283e3508a52941b 0x28fa512c7cd04e1 0x166a51ec25b14b2 0x1e043eb4a3f961a) (w 0x292601482829483 0xa1c1468f410f21 0xf9c674842b0d9a 0x1dac62d8d59101a)) (q (w 0x1d32534c8491152 0x3cc30840cd819a 0xa1c146866481e7 0x29e6345807a8ccb) (w 0x124624885a30b31 0x152c551c0830185 0x536039814c954b 0x1f340588aef04e9))) (q (q (w 0x37740c98e808163 0xd0465f866284eb 0x2aa63a5855d0e8e 0x115a55ac3e30fc5) (w 0x8c255fc5a70036 0x1cca568c017003a 0x15347954adb8daa 0xf940c48b6c95d7)) (q (w 0x2c0e2688f7c95df 0x2c82582c59d11a1 0x39451148d191a2 0x13628a804c9447) (w 0x1d9c4f18adf1971 0x11ca28ac2eb0786 0xea445d447383d2 0x2a2446e49e381da))))) (q (q (q (q (w 0x2c36707896495bf 0x8ce2a986a70465 0x17b632885ed09a5 0x123e31786a1091d) (w 0x2c8e1df82e30885 0x3e02595c7870f79 0x1f3c5034b2f8df2 0x203415c8c78940f)) (q (w 0x2374016894c966b 0x2cf617e8f48966f 0x15ea5b6c5f71605 0xa8c10a4b719c4e) (w 0x2dee2f8800e96ef 0x2fba2dcc5eb0b71 0x136c67745eb872a 0x1e645dbc63d16fb))) (q (q (w 0x3bc2b98df50336 0xbd43ca8ab10e86 0x7431e8cee9807 0x30464eb8a850af6) (w 0x26641a0828f1125 0x36e2449c2f50ede 0x13e43084c1f8bee 0x30ee7928f20986b)) (q (w 0x96c4c48a590711 0x24941fb837098af 0x1baa1fbc3590cf2 0x353c0a689e7120a) (w 0x36ec1ae82eb0d66 0xeba0a6c5530faa 0x121466749058bde 0x173c2e849258d4e)))) (q (q (q (w 0x1efc3ad89d28ba3 0x1f5420085ef15ae 0x154c2ce8925029a 0x2bcc7ca8626829b) (w 0x189e3ea81b115ea 0x1742492c6bd1509 0xc722e8c4cd09a2 0x237446b83a906ee)) (q (w 0x13bc56481b911de 0x134c17284351122 0x1efc4828d5b0c3a 0x174420085ef04e2) (w 0x16740a683590c4e 0x5362a987d51b76 0x9c63b6876b12c9 0x239221ac2e51121))) (q (q (w 0x23b40a680b5816a 0x13be3568d4e829b 0x2722313caff11b9 0x15ac59c47d58232) (w 0x16743ea800f0222 0x224601889648fab 0x2d24e9cc0d11b9 0x536471814d0faa)) (q (w 0x136429d8e510d99 0x2f2c68b8d4c89b3 0x1c4727453b887e 0xa0437580c10c06) (w 0x155c39b87350d5a 0x180e03d89608503 0x2d140ba8281036d 0xd643e58aed181a)))))) (q (q (q (q (q (w 0xecc65c83bf0782 0x2a2415382a50412 0x5d61808359160e 0x1f2c777853b160d) (w 0x53447681750802 0x2374180835911c6 0xf0c28a8c4082eb 0x23741ac81750fa2)) (q (w 0x330c2cd417591da 0xd662fd8c428503 0x134a1d9c58f06ad 0x1d1468243c388be) (w 0x14ee2f48b2a8a2b 0xc622c7cae111e5 0x6c405845158a2a 0x1f560f188f88163))) (q (q (w 0xf1a4f3c4111601 0x1d1c2bb43c78802 0x1afc5174a899bde 0x2b2609a8148945f) (w 0x1a42544c44f1511 0x31d440646918592 0x17262e4814895c3 0x13020ccc5d50331)) (q (w 0x12fe25f867515c6 0x3a822eac5ff1e85 0xbd419f833d0076 0x2bce213818d15c7) (w 0x2bd619f8b3d0675 0x3d3a57fc7051ad5 0xe9c7844b0185ea 0x147259ec0e701de)))) (q (q (q (w 0x10540bf451d8902 0x2045d04b458136 0x12fa5e5cb450292 0x2c3a25fc043009e) (w 0x2a1c27581090716 0x2872084c68f089e 0x1b3a543c7050bfa 0x2c3e19f8af50d8e)) (q (w 0x3cea606c8550759 0xc342694c41871a 0x310e1ca8f3a861b 0x188a632c73d1ead) (w 0x5cc28b4c698a9e 0x17bc7198e9d0cd6 0x3804056884082e7 0x143457340ad8e9e))) (q (q (w 0x2c0c66a87b9099a 0x2b9e35f87989083 0x120e2698de70905 0x2ad25e2c1f11789) (w 0x33e43d14ab587be 0xf0446e4c6b8b12 0x2f1c2f78cd48783 0xc9a637c7530e9e)) (q (w 0x350263bc1dd077e 0x1ddc531467b8cf6 0x1f6a531c7b90e6a 0x68c20385ff021e) (w 0x5840af8998821f 0x1e4431d8cf48fb7 0xd0264ac55f1e7e 0x6c64a87450956))))) (q (q (q (q (w 0x24844ce80ff1bba 0x237207fc76f00f6 0x18044f544ab970e 0x2e1e65c8c1a93d7) (w 0x368a04ec6010139 0x18f42bd46018d4e 0x1b0c3b886409977 0x2f40238ecc8ee3)) (q (w 0x32fe0268081155a 0x1872462c6a71189 0x121c74b8de7188a 0x366c3dd4c458ca2) (w 0x17fc41c4cc58e02 0x27064e088dc9073 0x346a664c39d1561 0x2372668c4d10bee))) (q (q (w 0x1d3c5944305860a 0x33760c18fa69653 0x1fc20b8c7d102e1 0x9942168d0504be) (w 0x34c59c42658732 0xf2c46e40d781ae 0x76e0ed88dc8797 0x23720e7c1cf11b9)) (q (w 0xcac46e4327864e 0xcbe19788dc8657 0x23723e8c98111b9 0xefc46e43298652) (w 0xcb619688dc877f 0x23723f8c99f11b9 0xc3c07c49819306 0x3d607a88dc81f3)))) (q (q (q (w 0x23723b3c76711b9 0xd7c46e47698ed2 0x7560ea88dc86bf 0x23721adc35b11b9) (w 0xc0c46e43018602 0x75e0eb88dc8607 0x23720eec1dd11b9 0xc3c1b341e183c2)) (q (w 0xd8e187836286cf 0x23721e7c3cf11b9 0x29dc46e43cd879a 0xee61dc88dc9307) (w 0x23724cfcb0b11b9 0x289c46e4a77952e 0x2a5e59988dc944f 0x2372585cb1911b9))) (q (q (w 0x28c446e4b199636 0x2c6e5e988dc9463 0x2372599cc9311b9 0x2ea446e4bd39912) (w 0x31ce63988dc9753 0x23725fbcbf711b9 0x9ec46e4bb19762 0x2bb657688dc84f7)) (q (w 0x2372644ccdf11b9 0x29fc46e4c939a72 0x337e6a888dc94ff 0x2372671cdad11b9) (w 0x371446e4ceb9ba2 0x33c66ea88dc99df 0x23725c7cb8f11b9 0x3cb446e4cf59f3e))))))) (q (q (q (q (q (q (w 0x5ae0b588dc99ef 0x23720b6c16d11b9 0xcdc46e45a18b42 0xdde1878376866f) (w 0x2372214c42911b9 0x2e8446e40918122 0x18b631688dc9743 0x2372189c31311b9)) (q (w 0x278446e41418282 0x1eae3d588dc93c3 0xf5a4e5c9cb11b9 0x338446e43d7861e) (w 0x125e24b88dc99c3 0x23721e9c30f07a5 0xc3c0a54cf99b9e 0x33f66d288dc8297))) (q (q (w 0x237267fcee711b9 0xc3c09d42ad855a 0xc9619288dc8277 0x2212016c02d11b9) (w 0xdf446e430f861e 0xbfe17f88dc86fb 0x2372442c99111b9 0x24ac46e49299252)) (q (w 0xfde1fb88dc9257 0x23724c8cb2311b9 0x2b1446e448f891e 0x2c8e5e588dc958b) (w 0x2372084c10911b9 0x28240e348dd98ee 0xbd455b4bcb88aa 0x1a6c1658230956f)))) (q (q (q (w 0x11de317847698ef 0x20ea685cad116c1 0x202c08583e907d6 0xc72003c0070fca) (w 0x1932405c0ef10de 0x129c3a881e7162e 0x11240dc86bd0e3e 0x2dfc2998843045e)) (q (w 0xb2c0308af918ee 0x85c34c84950e1e 0x2be63a3866090df 0x1b5439c84df0c99) (w 0x1f0452087be962f 0x1d7463f86749483 0x392c38289fb0eae 0x134a4fdc48b0bfa))) (q (q (w 0x27e468a4c779582 0x1e6263fc8e911da 0xd1c4d04d158746 0x289a4d0ce691c66) (w 0x191c7b289c507ae 0x3a5c24184bb08c6 0x390c2f78f890012 0x144c29e84cd02e6)) (q (w 0x167463788bf1c66 0x39a474e82a90f8a 0x1e24181876282e7 0x120e35f8d1487af) (w 0x14f61dc8acd1741 0x1c32323c14119f1 0x12c10a48bf9662 0x28c45bd4acd854a))))) (q (q (q (q (w 0xa6c15280c49663 0x2c0a14dc3b9035e 0x18946ad8de715a6 0x2c643274b038bde) (w 0x1cee39d8f409633 0x1aac71e834d0f81 0x1d642cc8d670e0a 0x1d7624285930eba)) (q (w 0x3c3e08669199d 0x1d642cc8e95069a 0xd3624285930ad6 0x19a65918b450771) (w 0x2c8e70585b50fc9 0x1afc3638f051061 0x17a42de83849063 0x2d16069811a870b))) (q (q (w 0x46c41a8cc30b2d 0x3a1a2f6c59d0bda 0x1d245e14835834a 0x36044c74b7b867a) (w 0x17bc5908b3908ca 0x1f02667c7c90b3a 0x1ee2219c7b90866 0x17b268cc7870bee)) (q (w 0x1ed22f6c761060a 0x2eac60847b58bde 0x20540034bab950a 0x1d2c2b18341067a) (w 0x7c43b98b7a9823 0xf74281819e96f7 0x1a5c2b2450396f6 0x349656481529a37)))) (q (q (q (w 0x166a1e3c7c7078d 0xd022cbc5970c26 0x2baa309c1ef0202 0x17c7b44aeb85d6) (w 0x1ab432446978d2e 0x22aa356c4590daa 0xb6421f4d2790aa 0x175c42442d98f96)) (q (w 0x14a6308860d0a52 0x28ac2f1cab50bc5 0x1cc2694c0ef15e6 0x2a32699caa7053a) (w 0x30421b9c39d06e6 0xa5c51b4d398e8e 0x22ba69dc76f0526 0x37d43cc877b0d7e))) (q (q (w 0x34ec38f48af8f2a 0x184269fc69b056a 0xad40474d419d5a 0x354635684d2811f) (w 0x50a6a9c7570f0e 0x774326414380a2 0x395c58d4d578dae 0x356e3e48d6c9637)) (q (w 0x302298c5310c1d 0x379c30e40c1855e 0xc5c135871a8c1f 0x7e2162c399058a) (w 0x3e0c40641f9807e 0x1f407a81529ac7 0x35b629786089ad7 0x17bc2ce8de70699)))))) (q (q (q (q (q (w 0x13e4505434d95a6 0x360e29187189b03 0x285a6c3cf7b084d 0x6345344d9181da) (w 0xcb26ccc9a914d3 0x395c6ec4d9b83c2 0x7840ee890513fa 0x324c01989309b3b)) (q (w 0x4442cd4da381c2 0xec4cc4da58ad6 0x37d4694403b946e 0xe74664876f05ea) (w 0x182415c8f609a53 0x211445585210d9a 0x72c40e88270fc6 0x66c7b887290cf2))) (q (q (w 0x1d0c3bc877b06e6 0x3bc1ce86330f2a 0x1d146fa4cc99992 0x33261ce87951992) (w 0x173401484e70b91 0x175c2ee8a688b93 0x29a675989308b9b 0x66a53aca750659)) (q (w 0xe743948a8d0c7a 0x27dc6628a3a9b5b 0x33b22a4c5490db2 0x38419646f58dea) (w 0xb4429880629b5f 0x3acc3ee887f0fde 0x1a3c64b8d5501ce 0x20a42c445318d82)))) (q (q (q (w 0x17143e28e9d1cd2 0x128c01c85308d83 0x2f2a298c68f0a5e 0x28ec29b468f81de) (w 0x3dda29bcd7b1072 0x11f43ba47ef84de 0x3404000801508fb 0x132c423882710e2)) (q (w 0x63a38e050ac2 0x13de25484f70ee9 0x3a0458a85d901fd 0x397a07fc2c3133a) (w 0x2d7c6f68631142a 0x2ea43b385a10df2 0x17bc5ca8e9d1666 0x1f14097860e9053))) (q (q (w 0x16d2097c59d0bde 0x17044fa45b58d3e 0x5cc2e082988c1f 0x134a14cc12f1d3a) (w 0xa642a98f6b140e 0x1f4c2ce85ef1c86 0xdda14cc3311956 0x30f435e8d551ade)) (q (w 0x23ac47688e9089e 0x1f4c41f8f6b1eca 0x21c6655829911c6 0x27d622783770af5) (w 0xf52503c29911c5 0x23ac47488ed15d6 0x1a4c34482990fa6 0x281c34f88db0d32))))) (q (q (q (q (w 0x1f4c2f78bf487ab 0x28561bb88ba940f 0x1b6471c85890716 0x23aa575c7d30b82) (w 0x96c66b8a650a8e 0x4b435e85af0e5a 0x6c46b783c91bf6 0x5c468988e913ea)) (q (w 0x16ec2f38a050f06 0xa643e988e309a6 0x2bac65583d510e2 0xe2c1e48a148bcf) (w 0x391c0708c248e5b 0x27d431f87470362 0x1b7c50ac8e9089e 0x1f4c2e085890d7a))) (q (q (w 0xa6439688e30bce 0x1b8450a45c187aa 0x1e0c2c48c6b0d7a 0x1cb42e084d30b76) (w 0x179c43887d311c6 0x23a214cc3d50532 0xa641fc43d5889e 0x16ee52f88e88533)) (q (w 0x20ea1eac3d50af5 0xfc3ba45c19646 0xe347054037806e 0x1e845dc87a28bcf) (w 0x12bc25b8ad48e5b 0xc040a0834e895f 0x1bf401689f88eeb 0x1e8e01688e88f07)))) (q (q (q (w 0x2b9a3e9cd6d11c5 0x4646494871873a 0x19c250ac1410122 0x42435d8629068a) (w 0x14e425084950c7e 0x211c1498887045e 0x204460c8a190dee 0x35fc5d686ed0856)) (q (w 0x285446d831f0592 0x9747d08ccb10e2 0x235c32a870f13fa 0x236447486bf1c06) (w 0xf7420088e10826 0x235a149c07b11ca 0x129c28f8c21155a 0x914155846500ae))) (q (q (w 0x3ac44dd81d31daa 0x236c4de82050d4a 0x230c7478ef5055e 0x239421381830312) (w 0x195446c833100f6 0xa4c016839d0c5e 0x104c20088e107ba 0xae40fc429393fa)) (q (w 0x1a4438d86610cbe 0x3e84665845316d6 0x23a431586bf0cf6 0xc7e470876b0662) (w 0x17bc29cc59d1b85 0x148c4738f9711c6 0x20f44068b9b09ea 0x1c6416682b91186))))))))) (q (q (q (q (q (q (q (q (w 0x236a33dcb6b0e36 0x2eb41c5862d8c5a 0x19ec26b87990e52 0xc5a26bcfa11996) (w 0x1a1422887490396 0x1ac41c583cb11c6 0x204410864d0506 0x236c461883703a6)) (q (w 0xabc16682b9166a 0x1124319871f1b52 0x1aee12e8b6b0d7a 0x239c64989c90d71) (w 0xcb4326835b068e 0x77453f83b91432 0x3a3c21583010ed2 0x1ec47288e10e1e))) (q (q (w 0x97414988eb063e 0x1004209841113fa 0x13246b1434787ba 0xa0c60b838b0d76) (w 0x236c46181d30102 0xb2416682b90e2e 0x1af43628347055e 0x23843b5844909ae)) (q (w 0x23ac18f807b11ca 0x10044fe825d0526 0x3acc01f865e868f 0x2ac441b87410e76) (w 0x13261ce8c170f2a 0x72c23a892f062d 0x135e41080ef1d66 0x3a3c15c87130991)))) (q (q (q (w 0x15842bc46bb8ed6 0x3c9c6d4839116d6 0xcb41ad80e111b6 0x1da40ee8a7f0772) (w 0x1b1412e86bb0602 0x7741dc8a74908f 0x1c5c74783010ed2 0x23ac18f88e1108e)) (q (w 0x10444fe825d0526 0x211e1a383dd0802 0x1da40ee8daf0af1 0x1ca43a1838b0602) (w 0xd1c42387910f32 0xa4c475831f11c2 0xa4e20089fd04ba 0xf741498e0311ad))) (q (q (w 0x104c46c840111c2 0x27e41b987828527 0x238438782930cf2 0x15fc47342938802) (w 0x313405a831f91ca 0x2e0c46d869f11c6 0x121418f43478c5e 0x177c09c88e3118a)) (q (w 0x23a46698693040a 0x12bc0074139868e 0x11744ef824b063f 0x914036831e868f) (w 0xc7e22e8347068a 0x280c070837319d5 0x238c224831f11ca 0x177c0e983790dae))))) (q (q (q (q (w 0x32f41de868903da 0x238433c813911d6 0x27f420584110802 0xa4c476841311b2) (w 0xaac2f98a628273 0x2ab40638041014a 0x15643e48081014b 0x62415788e71186)) (q (w 0x109c21281831432 0x7b646c8e0311ae 0x1564052c7c90149 0x2040c18a1911ce) (w 0x6bc052431f91ae 0x29646b80810ab2 0x2221a2cf7f0a51 0xd6c0a0842913be))) (q (q (w 0x3c821a3c30111ae 0xde64458f25068a 0xae35385570055 0x10ac47383791909) (w 0x230c16d831f014a 0xd1c1c888db1afe 0x23841ee8e0303da 0x236420584110802)) (q (w 0x23b409c89fd0826 0xe740f640a58526 0x27f414988ed014a 0x23841ee84130822) (w 0x19fc66b40a58802 0x4c01c8e768273 0x12920f6c4a90946 0xb5c171829394b2)))) (q (q (q (w 0x2c421e88e7055e 0xb5e0d688ed0802 0x1bcc32680e11249 0x226216dc45d00e2) (w 0xc7e47688c31686 0x23821a3c1830c21 0x1db44de437986e6 0x178c47044af8ede)) (q (w 0xe2c1e2880b1456 0x218c33943c584ba 0x1bb475e45298ce2 0x17262e481528af3) (w 0x177e49e80311275 0x172a33fc4851bc9 0x3ed2379c4cd09a2 0x92c46d45338a66))) (q (q (w 0x4c60988c568497 0xe220ebc1d711b5 0x6411443038606 0x33c46978ba08713) (w 0x2fc451147839466 0x1d6c19448479e2a 0x2c7421f48638e9e 0x1eca443c98904b6)) (q (w 0xc4c19b47b383e2 0x1a0c03d43138f9a 0x249636b8734866f 0x3d6a123c24711b5) (w 0x134c2fe8e4b0eae 0x1cbe270872e925f 0x2b024ddc0f50659 0x1ee2091c7bb0246)))))) (q (q (q (q (q (w 0x3ce24dec7810bfe 0x5245ab80c70b66 0x1f421b843b02a6 0x16ce1ce8426886f) (w 0x23ba4e4c2e50505 0xee24efc0e11da6 0xd6c180834f03fe 0x3c66f891e9407)) (q (w 0x26dc4728113021a 0x84a086c3011912 0x10240c08255012e 0xd5c04484130bfe) (w 0x44e65e84130602 0x32f408981170111 0x230c627810d06b6 0x4360c181951432))) (q (q (w 0x45c089c03111c9 0x247e08688e70813 0x247c67b8f7906ad 0x60c18085f50826) (w 0xa6a48fc10d11ce 0x15c5fb856f1d36 0xb24115822f0372 0x1d3c3c387c911da)) (q (w 0x236c20c8edf0f7e 0x153c551405783ce 0x15c2f485f309a6 0x95415382a5197a) (w 0xc041ab8d4d0426 0x15e46b8429014a 0x265c0a785b70f81 0x153c7cb870d09a6)))) (q (q (q (w 0x2d2405f82e70a8a 0x53e02580450102 0x356c2ac8a3909a5 0x15bc74d80c48537) (w 0xc0c096829b05de 0xee40a78a5904b6 0xd5c022804b0412 0x10641808057014a)) (q (w 0x464089404591ae 0x35e40c488c3008a 0x239c48f88d9030a 0x3492025c183021a) (w 0x95c1e580811e02 0x1e1c2f48ede80af 0xa842a2854f09a6 0xbba096c0bd017e))) (q (q (w 0x2f405f812d0ab2 0x3c0888112817b 0x2d205ec0bd00fa 0x239c00780790222) (w 0x3cbc6b888e880f3 0xee42d688ed0dd2 0x4b6471878d065a 0x23a43e48f2f11d9)) (q (w 0x4b43a787690f7a 0x8c01285ef11c6 0x2b2c03e808700e2 0x23ac18080bd00f2) (w 0x1e602b89fd11ce 0x1e1c52c809f09a5 0x17bc05ecedf013f 0x3b7a096cacb010e))))) (q (q (q (q (w 0x3646eb809f132e 0x1e4155812d001e 0x114025842900ae 0x35e447384190306) (w 0x230c0c288d7021a 0x11648f88d90312 0x96c00780d90605 0x7fc02b898110c6)) (q (w 0x5043ba87d11406 0x12e1ad88d70852 0x27f416f81cf19fd 0x12c1018069069e) (w 0x624461804506b6 0xc0448f88d9030a 0x324c0a940458306 0x3e846af86908097))) (q (q (w 0xb2451781bd084a 0x23b446b86bf0746 0xcc447489f911de 0x17d45978155005a) (w 0x104c67c88db1d3e 0x61446c4069808a 0x2bc206cc8d700f3 0x1f2413d899f0c2e)) (q (w 0xc044f38d450772 0x43603e8647005a 0x4d438287890f81 0x1f46b581491f2e) (w 0x4cc24584d2825b 0xee438387c10f0e 0x15c0868349025a 0x10a44618087014a)))) (q (q (q (w 0x10640c4800f1af2 0x17bc30280450306 0x36403c81190222 0x102446c84090226) (w 0x21e50c88e680f3 0x334c03d410d822e 0x21c2098cf911ca 0x1e40868045005a)) (q (w 0x64c0c688f080f3 0x53e62788e68283 0x27aa034c0d900d2 0x54c1968f970e9e) (w 0x494007808503b6 0x5f41bd83b91926 0x104c6de840f0bea 0x102c56440858602))) (q (q (w 0x3c096807d1ad6 0x16d473b41259926 0xb2427580c90d2e 0x334c04288ed024a) (w 0x238c2f781e711d2 0xee401888e5069a 0x2941ab820f0416 0x35e446d802d0602)) (q (w 0x388c0488605026e 0x230c01888e50bde 0x23646bc8189014a 0x1e40c18605010a) (w 0x2160348137008a 0xcb4472874f1e99 0x3b0400781db00f6 0x274040853d0fe2))))))) (q (q (q (q (q (q (w 0x10a466981951186 0x60c09b841911ce 0x103c1dc80871742 0x21404384131b7a) (w 0x244016830100d2 0x2ea034c04500f2 0x6544734079918e 0x271413e8982810b)) (q (w 0x1f1473489fd152e 0x1f3c30740918ece 0x2ee3c08b2c813b 0x1f0440686ed1871) (w 0x14ac30685d30bae 0x237a064c6110a4a 0x2e6c67d412587ca 0x6341cc8efb101a))) (q (q (w 0x15ec1c58dae825b 0x1acc46d417d951a 0x109c18a8576830b 0x22a40ab864515ee) (w 0x7cc672884917f6 0xbd40d4844f192e 0x21604288c2832b 0x159a0edc76f1331)) (q (w 0x1da446e42098342 0x9ee2fe875c8417 0x1cfa14dc59d1605 0x101416c42a58ede) (w 0xb9e79f82c285b3 0x24d2177c7650641 0xc041be43038f02 0xc8e2b583228643)))) (q (q (q (w 0x24121a4c3d118f5 0x1dbc01d434d8f92 0x23e343808e8077 0x1eaa1bdc7691631) (w 0x1a4c06e437d8f8a 0x9ce13982c281bb 0x28da1e8c7730f51 0x3bc0e344098ede)) (q (w 0x103e1ce8514838f 0x3112094c5fb0251 0x68433445158b3a 0x14f60d0853c8a9f) (w 0x13da2b3c7c31a65 0x1f1441444f78d26 0x16b63468be48adf 0x236a2dbc73d1551))) (q (q (w 0xb7c46d42dd85ba 0xb8617088da85bf 0x236a0e8c1d111b5 0xb4c46d41cf839e) (w 0xba617488da85a7 0x236a175c2eb11b5 0x1a9446d45e98d5e 0x183e35888da8be7)) (q (w 0x236a30bc6a911b5 0xd7446d46458d56 0xd7e1af88da86bb 0x236a176c2ed11b5) (w 0x1d446d42d585aa 0x1be03788da80eb 0x236a036c06d11b5 0xd6c46d41d583aa))))) (q (q (q (q (w 0x7fe0ff88da86b7 0x236a100c20111b5 0x81446d4207840e 0x74e0e988da840b) (w 0x236a0ecc1d911b5 0x80c46d407380e6 0x90e12188da8407 0x236a120c24111b5)) (q (w 0x91446d42498492 0x84610b8210848b 0x792109c2170425 0x85c1b241e5842e) (w 0x191e10b86b886cb 0xd8a1b3c21706cd 0x32541614217842e 0x19a6387884286c7))) (q (q (w 0x1832343c1b91b5d 0x1b3a34bc15d02d2 0x75c32746a58d7a 0x81433946a98ed2) (w 0x1abe5aa834e8d57 0x1902358c2a30421 0x34dc0f646b38e8e 0x70c06783a301e2)) (q (w 0x3c6c6aa8a5f151a 0x33e364844f0aca 0x159454683151aa9 0x3e0c07946b9889e) (w 0x26a2079c61109f2 0x3cc306473d9996 0xb840e982448e7f 0xb7c03780c68ebb)))) (q (q (q (w 0x2f242d1477580fe 0x1ea632a85951c32 0x19b42cc8be70b45 0x2e643d487590f82) (w 0x83c051800f014e 0x22346248dd90f9a 0x68c3cd8181021e 0x84430b40a78826)) (q (w 0x1be43ab866f0cee 0x1c1c520466f9ad2 0x208c5d047a9882a 0x1eae07a832f1252) (w 0x12b62cd84ad0b29 0x15d23e7c35f087d 0x15c43f046b38d66 0x96a2b8c1c11c8a))) (q (q (w 0x346a16ac2e105aa 0xc0e547d18382 0x1f9c3f1810b103a 0xc6c1b0838d0732) (w 0x2b8c19f81f70632 0xe17a8773067a 0x22ea085c52519f5 0x1174249431b873a)) (q (w 0xf445c449383b2 0x27b23f8c341146e 0xd7458348298f86 0x25c1094843840a) (w 0x22a63778d8290c7 0x10606380410185 0x21363df884d0f79 0xe5417b8ef11e2d)))))) (q (q (q (q (q (w 0xd5240fc81f1066 0x3cc245cc2030232 0x74c64c48db8732 0x23763b286df146a) (w 0x76a482cdbb11bd 0xf940ed491f81f6 0xa8432d8e48926b 0x2a9c4c284431d82)) (q (w 0x30dc3e0465b8792 0x67c5e186ed0e92 0x92a3b9c1f10ee6 0x100458d498185da) (w 0x1e61768078930b 0x2bf24f3c0ed1f71 0x7fc12d49eb81fa 0x22f44fe830706aa))) (q (q (w 0x22a6454887e93db 0x96a501c1d719dd 0x1a545214a1585a6 0x7400d89d69447) (w 0x26561ca8994945f 0x13fe2c384ff0b09 0x185c37c82051d5d 0xd3c14e82428b0b)) (q (w 0x26060378980853b 0x2ffa284c5091a21 0x382c521822d00b2 0xe941c9844101c6) (w 0x2d940e08d0f08e6 0x275a071c2f501d2 0x2e0400381bf18ba 0x40417a81f117ae)))) (q (q (q (w 0x13c10943a581fa 0x32e4172849b148e 0x100421f82d905d6 0x2b7c0ff83208883) (w 0x13846624321877e 0x1b6405d879f144e 0x37b23cfc7670f02 0x16fc2fc8b5f149e)) (q (w 0x2fcc4704a338bee 0x159c2c44a399626 0x185c68c84d30db2 0x1f82523cf6b0df2) (w 0x1102527c1c101da 0x12c45c8444186ba 0x11a469e44b1983e 0x9a6315813904d2))) (q (q (w 0x293c30b82d518ed 0x1be4205882911ea 0x1cba205c79f1c1e 0xf4c52785890c2e) (w 0x2e121e9c6d911ea 0x171c4fb8a470716 0x329c49b82f507a6 0x383c7b5894d0816)) (q (w 0x1e7c37c8d19137a 0x25c45eb8f6287a7 0x20dc69d87f28817 0x285c76383930fbe) (w 0xbd44eb81c7038a 0x716076862b0ed6 0x26320e3c1cf1311 0x2e4464e80430dae))))) (q (q (q (q (w 0x244f284d30bee 0x363938723001a 0x4ca2e3cd1909a5 0x22e2099c20d091a) (w 0x1cda106c40106ba 0xc9a335c6ff0cd6 0x2b43ad83bf039e 0x1bfc2fe8433193a)) (q (w 0x1aba219c35f15da 0x2aa357c70103fe 0x1c8e1af87cf038e 0x151a393c1c10ac9) (w 0x36ba2a3c6170402 0x289c1be89310b42 0x106459f8ec303ae 0x7c4540437d8eca))) (q (q (w 0x119420188e88e5f 0x237c0ed80fb0b36 0x2e8c01747f38ed6 0x1d5c16a864913a2) (w 0x1b4c4ed8d130702 0x237a017c5e90eca 0x5c450342d58532 0xe067b58e6111c2)) (q (w 0x17a436b82e10e71 0x240c44f8d909173 0x17a40eb864c913f 0x330c37f88ac91eb) (w 0x35842e185bd09a6 0x8ea456c5ef0b87 0x1be4791823b94aa 0x1de0108076931b)))) (q (q (q (w 0x2b12105c35f0415 0x74c54949d18366 0x1e24269870704b6 0x1ef459587bf0e9e) (w 0x6cc4c849db8c5e 0x77c22f8b289323 0x14ec26941df8dc6 0x6c4743445f95fe)) (q (w 0x100c3ae88e88a77 0x1cac3768465008e 0x1e2c68c8b911d76 0x4e2023c5ef070a) (w 0x1ef21c2c8e90d7a 0x17bc201cd5b02b6 0x1cdc49286b68dc7 0x3a12395c5430dfe))) (q (q (w 0x1bb407d875d931e 0x140c397833b08ca 0x3d123c5c5ef03e2 0x2b040a849258362) (w 0x131c30b82eb088a 0x13c74241518df2 0x1be44c7866f0cee 0x19be2f78d690eae)) (q (w 0x1534503c6dd0e69 0x19bc24584d3148f 0xddc1d48a1694ab 0x3a121d4c8ef11ae) (w 0x77c00781190286 0xd3436e8f730d6e 0x2b5c19187590eb6 0x356c269854d0bde)))))))) (q (q (q (q (q (q (q (w 0x218a191ca250802 0x2c5c269409b8136 0x12143ad88be90c7 0x37a41ae8ad70f7e) (w 0x90a45fc5ef0802 0x3437182150862 0x17bc64e843504fa 0x1c045928d4f0466)) (q (w 0x6142a982eb0e6e 0x1ef42188a76801b 0x160c6cb87530ec2 0xa6c2ce85ef0a2a) (w 0x21240b4891c8467 0x3dfc0f98b9f1a3e 0x2a0c48e4169831a 0x3dfc68f88490ba6))) (q (q (w 0x10c60c681f3173e 0x74c04082df0505 0x1b840e9864a886b 0x9f412545158eca) (w 0x73c4c1458384ee 0x17fc209886a9307 0x28963b588ea942f 0x10c47bf8b9f1005)) (q (w 0x23b446c852f03e6 0x8d4218ca1911c6 0x4e42988b8c9007 0x238c47688eb089e) (w 0x23844018139846a 0x395c08b88e70022 0x1e043c684309007 0x1a3c09c44318c66)))) (q (q (q (w 0x8d4218813991d2 0x2866473843191c2 0x1d8428981430921 0x104c2ca8aab0b32) (w 0x1e0450c84918bfe 0x1e043c688030b46 0x1f5c65588df0fae 0x80c08c88848a27)) (q (w 0xf344c1480386b6 0x3a1e6c76706b6 0x80c255832901a6 0x27f41a781ff144e) (w 0xc043b383cd13da 0x1f5c46f851306b6 0x20843a488a681a7 0x203441b868509ae))) (q (q (w 0x33244b1420396d6 0x135e03d8dad12aa 0x2a5c1e6862d0e59 0x221603d893a8a27) (w 0x27b603d8d4112cd 0x4e2218cc2f0861 0x4e647788e31992 0x17fc20981171bb1)) (q (w 0x10c409c88e09433 0x4e646f80d311ce 0x32ac218c4d711dd 0x180c26bc2351292) (w 0x144a09cc2350272 0x144e1ad87810ece 0x3514056838b1305 0x23bc30685d301e6))))) (q (q (q (q (w 0x2b6034835b0602 0x2b24c1cca50995 0x168c47388e10a26 0x2b606988df0272) (w 0x1a4301823513d9 0x237c09c80ad1292 0x14bc30840ad846a 0x3dfc77d84ca81a7)) (q (w 0x34c48a8657173e 0x4e60f982f519e6 0x25dc48981691269 0xe3409641398272) (w 0x109c6798bd5173e 0x2de44ad895d1216 0x4e617a83310272 0x1024001865d151d))) (q (q (w 0x634210841d1d7a 0x5a617a8cf30a5e 0x1822301c52f02c1 0x14bc30181db02be) (w 0x19761308f528c07 0x21461f483eb10a1 0x4e2301c60301a5 0xf74571413982aa)) (q (w 0x25766d68d28926b 0x1f6e3b787db0c21 0x1e041ee841f0949 0xb7c4d849ed8a5e) (w 0x14bc2e6897694cb 0x6346be81f30c22 0x4e60c6813883e7 0x1f0253fc0d311d9)))) (q (q (q (w 0x2b8c1ee841f0af2 0x23ac3c081691176 0x21c2ff88ef11da 0x8d43b7813914fe) (w 0x15f4471895d0afa 0x239c05684d711c2 0x21ac65f89b08273 0xcb20b4c5ff0b32)) (q (w 0x324c00782f303aa 0x28c407d8115067e 0x21ac532816889af 0x27b41e785ff09ae) (w 0x23bc47287810ece 0x60c043814f010a 0x4e42d1876f01a6 0x23b411a807b015a))) (q (q (w 0x5a63bb879481a7 0xf7420e85798f7a 0x145c1dc84d693db 0x145e3dc8cd50e16) (w 0x16543ca838b09ad 0x27b428b87590eee 0x23a42e9814f0ed2 0x35b430888d911ca)) (q (w 0x23b43b7852f1bbe 0x34c3c681f30fae 0x1ec05681390b46 0x2b647088e3046a) (w 0x1d646cb8d070b25 0x2fa069c7bd0f7e 0x3c28f807d00de 0x1bb46f981150e3e)))))) (q (q (q (q (q (w 0xf7420f87c110d6 0x239a09cc5ff0306 0x325c13440ad815a 0x3b046df893f14e2) (w 0x1e34387894111e6 0x33246d6893e83e7 0xe7439f4269928a 0x9a613489388a2f)) (q (w 0x2c4c1c58d650c21 0x1c2e3e185e90da6 0x24446798e0d0005 0x502001c2f512e2) (w 0x2b8c51d83dd176a 0xe2c2b388bb0e02 0x1dbc2f486d31626 0x244a369c7c3031a))) (q (q (w 0x55c5da87e5102a 0x2b8c073863707ba 0x6a46aa80dd0aca 0x1f0c0c680030d1e) (w 0x1dbc03d86d305ea 0x1e6c1ac84d28007 0x1af422488f486b3 0x7cc41488d68c6f)) (q (w 0x23da0f9c4d51ed6 0x7ca369c9391052 0x334426986d3144a 0x7ce03d88e51ed6) (w 0x1c3c385819511d1 0x239447180030f1a 0x168c0568f5903e6 0x1e7c269400380f6)))) (q (q (q (w 0x23943e18f6b19a2 0x1ec2d180ad0006 0x65628b88ee8007 0x4342ff8e210921) (w 0x23ba086c195010e 0x10c20f9c07b12ba 0x168c0f98269021a 0xd6c644410d8006)) (q (w 0x332c31b893e84d3 0x25046cc8f1b192e 0x13e4792807b0e1e 0x2442218c6110c1a) (w 0x18b447585cd171e 0x1c3c218835b1912 0x1834079838b1e4a 0xd6c644890a8863))) (q (q (w 0x10c44ad89390b9a 0x10c63878f250c1a 0x10c4385c06911bd 0x18dc474443191de) (w 0x366478d8c971996 0x3c9403d870f11d6 0x238c308860d09f2 0x26c439287c08c6f)) (q (w 0x23d46ab87571072 0x1c7e2f485ff0d52 0x15ec1c580e10b91 0x17262248029151a) (w 0x11a400cc0191a85 0x18ac7028d550d96 0x113c3648f1b1dd6 0x23ac2e4871f11d2))))) (q (q (q (q (w 0x60c043814f11c6 0x10c43b788ef0c6e 0x1ec001810d11ca 0x127c26c4003815a) (w 0xcf417986cf02fa 0xf8c21582b7050e 0x184427c8a0b107a 0x305c3068f251ab2)) (q (w 0xe6d98002815b 0x3b62086c7411029 0x175c06f42b78a42 0x10c63ed860881bf) (w 0x224a001c00311c1 0xf7c0ab85e31e32 0x39fc1ce8265084e 0x112e225888889b3))) (q (q (w 0x239a2f1c4490e3d 0x2c9c4cb40038006 0xeee3c087c50776 0x99415c8c170405) (w 0x2b9c7c1880b0e3a 0x23ba132cedb073a 0x143431146378776 0x1f147198e9d0b8a)) (q (w 0xe1436046238bde 0x1c96001863711de 0xf7406c8973084d 0x1c944778e691d3e) (w 0x1c96475800311be 0x1bb43f987531bd9 0x39a474e85c507ba 0x17bc31b88ef0f8a)))) (q (q (q (w 0x2cfc46b82350662 0x2394001872511d6 0x80a31bc0030062 0xc6436387491e96) (w 0xe747c18995081e 0x205c238805a8633 0x80c40f83e1113a 0x11c472d405b873a)) (q (w 0x3d2c3ce867b0e92 0x39c786805b04a2 0xe747c18c210632 0x1aec7d0405b9db6) (w 0x3a3c46d82b90406 0x23b41328edb00b6 0x1dac1ce8f831016 0x18cc2278c7e80b7))) (q (q (w 0x3a3a02dc39d00b6 0x9ac18c82030572 0x103c275831d1db6 0x30841bb8901132a) (w 0x16a101c39d1f06 0x202c3b582030c0a 0x18dc47588e5073a 0x16e11a80030062)) (q (w 0x1a12101cbe907d9 0x2382128c76b1cca 0x11d432f405b80b6 0x13243628b6a84cb) (w 0x16e02d88e28633 0x230c3968de30f41 0x289c1be8183055e 0x237c2138425047a))))))) (q (q (q (q (q (w 0x1bb46f982a90a1a 0x1d9c28984f507ba 0x1e047198e691d3a 0x18144778d790f8a) (w 0xc7647682350bde 0x1e8446f837d0709 0x144c27a86ed0552 0x38cc7348e9d0ece)) (q (w 0x23bc6bc87c50f02 0xc741c585ef0c0a 0x23ba154c8eb046a 0xc154831d9956) (w 0xe2c4ef42a980b6 0xdf61ad862d1406 0x514050811502f5 0x134a050c3b91926))) (q (q (w 0x10406280830132 0x1d640268e848083 0x1362f7886b0302 0x1054212853d0671) (w 0x1bc0bb409987ba 0x1bbc7a341458a9e 0x8f421286c7052e 0x3b4a0bbc2cd0a66)) (q (w 0x1d04342417b81c2 0x10943ca8c171306 0x3b6c475876b07ca 0xa5e7c188df11da) (w 0x17bc08a8145001d 0x151455641459462 0x2640bc82df1f2e 0x153c0a2804d1362)))) (q (q (q (w 0x6bc0bd829711b2 0x3e0c0bb88c30bde 0x3cbc474837d11be 0x23b44758edb0f1a) (w 0x20544234099846a 0x3ac3a2874119e6 0x235c7698caf028b 0x23a41be88df0132)) (q (w 0x1e3447688eb1e5e 0x332c33d4099846a 0x9440198e8282ef 0x1a120bcc0e11926) (w 0x325c2b988490e8e 0x37fc67984491076 0x5dc0bc832d05e6 0xe841d1839111ae))) (q (q (w 0xdf446f80990716 0x23a40eb87691db6 0x23b4475876b1e5e 0x13204cc2350f1a) (w 0x2640014179822a 0xc447282a900b6 0x12842bb405b8006 0x238c02d88e08133)) (q (w 0x1b046e088d680b7 0x3a7c36d83dd11b2 0x5ee1a688ef1cd2 0x14fa14bc9231bd9) (w 0x235c5ca86c11466 0x5ec46f8b3f11de 0xc74001805b0f92 0x1b6c73085888553))))) (q (q (q (q (w 0x281219cc7c91ed6 0x1c04269825b0706 0x3a747b5809d0672 0xe2c477809d9cd2) (w 0x1f2405285788673 0xaa402d85ef073a 0x178416743858006 0xec571825f1d66)) (q (w 0x3a1c37183dd084a 0x235c67984d90306 0x22ec51580e711d6 0xe1446f876f05ea) (w 0x16c3e4870f1016 0xc2f7839d0062 0xc447282a91842 0x309c2b7425f8006))) (q (q (w 0x2ccc47742a9928a 0xba1c2c2a9059f 0x1f242b78f6b1cc2 0xbc617884d2805f) (w 0x16c001802f11dd 0x22c141402f84be 0x73c3c384d30dba 0x1f246ad8b5b0f7a)) (q (w 0xe1c20b408b8bde 0x16f468c8da10e02 0xe1e2f787c90ad2 0x2c5c26985431b6d) (w 0xfb63e485e903ae 0xb8436b8a490e3d 0x2e3c47442e1839e 0x237c1ad878d06fa)))) (q (q (w 0x103e471802f04be 0x156437586ff0e69 0x3a1c46183ed09a6 0x60c0c482af070e) (w 0x25f4213842511ae 0x20e45ad88d907ba 0x62619885ef0f92 0x355a20ac44f1519)) (w 0x2a342dd84490bd2 0x6263c681891516 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,141574414344792979221807949850351663218728),(1,1035951073020870696),(3,212944729368084356829397696516),(6,5192893613643773540427224080195624),(12,222852783928990245327164710933),(15,68010120926460533521105029),(19,544759510679549850211432243333),(20,13423386765),(21,72846562322402519974977681),(22,127008962437172),(23,69521167628618359565197352),(24,1843287),(27,55530236469255),(29,34088551882759),(32,539804727765020336780639010951),(34,1035928523971657761),(35,12856981848158312242983949584085180938401470588158801380958248),(37,66497856775238580838645812),(38,4868347825304482530772769907662998),(41,132506655170695),(43,428375616455404435738861903924),(45,1080990367829458984),(52,100609676443681),(54,110510113611816),(55,79723788017704),(57,110510113595432),(58,110510650499112),(59,900801848755167366),(60,72846045570350429480747041),(61,852055),(66,123154966519841),(67,123155906043937),(68,1753192),(69,4888617852484504407102817441316904),(70,13422698601),(71,508963388110790697),(72,9335065929423040995380),(73,725166955476254736),(74,508942495712141344),(76,369339704564416521),(77,8486254462465070981161),(78,1139543211977138364),(79,1130515668199940239),(80,549710364179103051597653123124),(81,113260906021007),(82,12819292285),(83,38385961605597637963167776110795792534),(84,3837138962656239214599),(85,846777896022474804),(86,2720914160225017194702237806713351673032900640),(88,8855450571411964747933),(90,15101247689),(91,6778708041),(92,1908950),(93,1153060609204003004),(94,71939277540274103777370255),(96,7674498634683864121393),(100,340313938378008161274868079519588088545311),(102,4501537032622733172755),(103,309516445619334241273044697129),(104,686641071869880262852758731574195205567320583862489497604),(105,77379738957528052537032894),(106,837771247731761301),(107,1013428677843787923),(108,86871888109601),(109,33853944789815585354924076),(110,7248584777),(111,563003285842419738),(113,2393601663235494875751217205944349),(116,454892702778236933),(121,4612122919822407729184),(122,86321663090740),(123,8080543201829485658269),(124,81923415244853),(127,1967616587058076555063733434679300),(129,468400752277250055),(130,8302034753246813757597),(131,391843407506776071),(132,6788964831207721869364),(133,508960089508675615),(134,4538367473122336456711),(135,968380033428332691),(137,1843414),(142,963857191810539654),(145,633900866870243242868195467296),(146,100059920719903),(148,72544035665544439613612189),(149,9224371956933029240979),(150,18777313057045669977090006094902050847),(151,1139534415548571849),(152,4422043195277309655705327420801170),(153,9261305974725362942087),(154,995397782834733202),(156,187094134667793904162009498270656562222573475951083553),(157,1013398430401413141),(160,711654509541597217),(161,896320791733747847),(162,2535605767862114797328136805785621),(165,5111711971772292256281481385705525),(166,1013416031312281672),(167,123155771826209),(168,9445818460258180800552),(171,1819489987813892140),(173,16846012620),(176,53331683172383),(177,2292169798502987674237165998489604),(178,292758717542432797),(179,906206264896267624863316426793),(180,16845348924),(181,6789068420597026693172),(182,106115287662644),(184,1139543211641413805),(185,76473413563732299668332726),(186,869295340913229876),(187,292668924187005365102679714815279003811884),(188,4868347825304482530772769907662983),(189,72846082634989110594904117),(190,9002812838872275779636),(194,132506789158952),(196,328069590610359601079438648670903354163240),(199,70126147069782688925884552),(200,85771571437601),(202,1134960436773822496),(204,531478088451285014),(205,68723503702052),(206,9003096605238333579460),(207,4058752127206894788649),(211,77380587377133459648290849),(212,454899300049502253),(226,31435871794153345201184774),(227,869299742516346920),(231,95118829191208),(232,95118829854760),(233,125905692565544),(234,90718635196456),(235,125905154768936),(236,125905155432488),(237,34088551882774),(238,125905692565556),(239,1130529414310109317),(240,125905155432500),(241,2072663),(242,1026915284114505769),(245,79169199546399),(246,257515709381282297887949234194),(249,76166163995373871267487784),(252,21460573363691889757585447),(253,468414498118631429),(254,10847144912193109417993),(255,100617059360808),(256,127005338427432),(257,2361467000100808409132),(258,127005875298344),(259,127004801294376),(260,7564070381167729320071),(261,8449478078355202277416),(262,968380035038765096),(264,819750800901324841),(265,1035923583015108649),(267,101717039816745),(269,79172421296193),(271,4612217497064990793783),(281,5192861427202752120540076098773044),(282,131956832010345),(283,1126026915335233695),(284,126455716831369),(285,633901169101698146527235145905),(286,4169459613796873543697),(287,9445872510600937742558),(288,6789194543930004275240),(289,8560118009300832780328),(290,8560081975006121230376),(291,8560118003803140194344),(292,8560118009300832550952),(293,8560118009300698333224),(296,508963388043894804),(297,2324550991755692310558),(300,75566719199019677915766967),(303,8486403099389346619432),(305,137454054547615),(306,35667370430758769427865607),(308,968374535869333544),(310,132506655170726),(312,15436791927),(313,61578758774856),(314,1967609154279647855002877643890692),(316,1085491218677604457),(317,1040450275608486089),(320,67103426737417438858125462),(325,292187097019033137788999819302),(328,1085489568939425844),(329,470469809547786666125860405296),(331,9445872510601608831198),(332,139103321989175),(333,1153045214095024288),(334,574461306762619314506298589224),(335,515045321926098099812703469702),(338,30240126844950),(340,596755108945871358279897497652),(341,131402243891334),(342,8449626711987856973876),(347,53331616145439),(349,8032113996839893140672429026426908),(351,1085489560282382388),(352,563009329264042005),(353,1015895),(354,34156213156219589218418733),(359,1085489568268910644),(360,468426593351049284),(361,106114751782952),(362,139103321989302),(363,4868256206557867806485200899997776),(364,1085473625686343855),(365,574473396647919179364968734845),(366,106114751766568),(367,97318390079528),(368,4888627756005187625024841692119080),(371,8187994189),(372,106114751537192),(373,132504104607784),(374,132503030603816),(375,9335137995816192155848),(376,1153034767996272799),(380,18135842856281024290144260),(383,72846562344937014544482356),(384,12282388532),(385,139103590662337),(386,12013690932),(389,9335151503865019850899),(390,972895730838110406),(391,5111761502976050173704969630416949),(393,8486515689937706418228),(396,1393957206962907109932133173618588378728874028),(397,562985691240636436),(398,1753212),(399,8855085734207045771305),(400,869298644212678696),(401,4888630234908134201198367970033705),(402,8449455563653923258420),(403,9002857885867223318580),(404,9002857885867223187508),(405,9002839868169239298100),(406,9002857882567748780084),(407,828757449729155124),(409,77380144799411771899355281),(410,633901772789443812001715757097),(411,7584145495),(412,1085491219683835965),(413,34088551759894),(417,105007051751446),(418,1824011180298207263),(419,10805321808),(420,76473450213997476484194449),(421,8191322751510859112615),(422,1085491219684319404),(428,64987289931640292439728278),(429,101717106917416),(430,106115288719400),(431,106115287646248),(432,1819489987679658030),(433,36876111719873469288611909),(434,105565532897321),(435,105565531840553),(438,531458295094239254),(439,83818490218491243023856135620567292389526567418904580),(440,131956832239721),(441,1044961016020475957),(442,3320765254175459262470),(443,10469416981),(444,1044961020517261365),(445,70126147029240944149037108),(446,1135033012460093480),(447,9335151503865624060082),(448,1139543211977138240),(450,596755109204229363600818880564),(451,4888617853694352581943778618884253),(452,1771072099552969424901),(459,68726255222829),(463,122105677038002420440104989),(466,2535558723117643104875084035383319),(468,16912711733),(471,1153054010657661100),(473,64987548226606215304986790),(474,114905475432480),(475,15435964521),(476,103915527053364),(477,139103590686877),(478,15436906601),(479,106115557072948),(480,106115556941876),(481,1031444175261311109),(482,467993626684300110369518952488),(483,9335151485721333129389),(485,103915459944500),(486,1139511322648936488),(487,139100905775156),(488,3837386676579804168214),(489,5192923329041010085431983174320192),(490,15301419028),(491,1099002567986733108),(492,1135012122142826652),(493,77380587534780337327210526),(502,72846230253996941488062504),(503,1432179870104207390),(505,106115690315806),(506,20605305822063862181305002000046735396),(507,8855464082210779111476),(508,16980123700),(510,67102393593621030745907342),(511,7932969247040450379935),(513,9445818456959444680894),(516,34088551882790),(517,5132019151058906414982849441996841),(519,69521167628618355605684264),(522,68726255329340),(529,139103724642493),(532,81922609283100),(535,139102114029751),(536,436893148011470879),(537,42540184495349495984060420427650334760),(538,71335072812820728521039912),(539,5213057168912366278167256118657157),(540,1139516820946346144),(544,77380144821913824970334248),(546,8892375605649107067056),(549,277331515718187295674166788140),(550,508962288800735305),(557,68010047270111171421732997),(559,1153048513301020862),(563,1153058959735447742),(564,35667149065323535231688772),(566,29140413980717),(567,45084875849733),(569,35667148849124362691092516),(571,9003051565391755378821),(574,807167736949097767621319786502),(577,563012082606809117),(583,1085494519158644788),(584,5071171921038804741156226058150038),(585,5111761501465224981105808101122088),(587,1139543212245458996),(589,842274297670369446),(594,75564873997626272056475696),(597,9002857885867223064628),(598,8191322758109136986262),(599,1017878943573278760),(600,986406529921523862),(602,70125999554385140944257157),(604,70126110248360382553465030),(607,574474001738252496559116836999),(611,132506655138011),(613,224306412503116),(615,132505044263071),(619,332151316930709377829254565340951945314344),(631,77380144848955216427032752),(632,62128916783121),(633,9335083938325132976273),(635,454906997973221384),(638,436900846203305999),(639,531472590289100822),(641,77379443278135985015545897),(643,9335097462319832735945),(644,9445818463005751959728),(645,9003096605238333579428),(647,7637744768020833730696),(650,9335097462319832473640),(651,563003284097769504),(652,968387732090044559),(653,1040457422434017446),(654,1040445326866243729),(660,70126220951341722898841734),(664,153825742628470307366058971446480820314116),(667,77380587606848378873569437),(668,68010268698601747129802897),(669,77380144799411770893017245),(670,66497340261900917880791092),(675,1085494518957334568),(676,77380587633869975967047837),(679,67101249760377172659413044),(685,1013428127752904905),(690,57181383237668),(691,9335137999664952705213),(694,8560329705974398378119),(696,463926292526833705),(703,53332152950815),(705,8744801627218558124072),(706,8892371076209278369832),(708,1153060608667254972),(711,5192853989889966067631084611747868),(715,9482639882014462361750),(719,626470506182335294945217667125),(720,77380587507742246620610612),(723,6376087572),(724,79172421296209),(725,79172421296160),(726,68727060865060),(727,1153060608063275196),(728,139103657705574),(729,562985691710398496),(730,328789163828887559),(731,67103315556994605969236006),(732,9224385467181551575197),(736,17281444704722641977908873823422398468),(737,77380144799411771564171421),(739,1153052360920645836),(740,76170591677894897993752701),(742,2535578530461130504335922282635295),(744,77380550627777544346738844),(746,1040450275608092804),(751,117659958771766),(753,72846230208928502440689704),(755,1318507669546836966703999601491972),(756,132506789388328),(757,8389091381),(758,557138004968402315688916795444),(760,1013428127148531847),(761,128108608659496),(764,1139531116677685405),(768,8892402627247341117606),(769,4169401049958079438879),(771,1139544861647274177),(773,7084108223439115304990),(775,128108474212392),(777,4353679326865501970439),(778,12953026612),(779,132506789404712),(784,9445746397715736666272),(785,76473413563732299667996829),(787,9445818439364641030196),(790,1031427681042202664),(802,128108608430120),(803,1080992019110232105),(806,1062977070777794724),(808,1013430327178879111),(809,1071984270166614182),(811,436884902009823263),(813,633901773527511780616662392980),(814,508963937866719277),(818,4353900032386247565359),(819,9445818459157327061168),(820,73752924114242076028510225),(821,77380144830933670420930736),(823,633898146418155672336887890094),(829,292668923943604069249504044275591247511596),(831,1040455223410835657),(832,463926289976598566),(835,9002857882560231677973),(839,6778429445),(840,4612194985665198825513),(843,53330542059543),(846,4169459609948582707241),(850,15905824819),(852,8560320698773867495464),(853,8560329705973257527336),(854,9003096601389707141321),(855,77380144641764891737579560),(856,860287595594170409),(857,486445941138948116),(859,1049465172316979241),(860,563007134804549685),(864,1139540463198068893),(868,8389435469),(871,8389492787),(873,76473450344616702910054428),(882,1139541011611467950),(889,123160135065756),(890,498227553606683809067770071284758568566830),(891,4095636594410358423596),(893,1139544862318452929),(894,16108011625),(897,58337681405931764137042065),(900,9445872489157440684189),(901,35737752207393),(910,562985691106377760),(911,72846230208948849445601320),(913,77378373745322215969554472),(915,468429891483115561),(916,68726725025845),(917,5192893615155299776852430391975977),(919,35667370430758767011749929),(925,554003234286264358),(926,37782916787566331808022558),(927,563003284097826848),(942,77380034118947329306837142),(947,16980549684),(948,16443547700),(952,4169459613798752862253),(953,75566054548714041253486633),(954,7674624745369370665000),(958,73753035317191153793925269),(959,12483657775),(961,596749968981847515467665702964),(962,14905261979071758606377),(965,5192853996536622753972904786321449),(971,1841988191922470916),(973,7933032301282316247190),(974,4353900032386247680047),(975,1153060609002676276),(977,127005874749492),(978,9445818460806795747517),(980,72544072581568179503227039),(981,62568700305553945506390068),(985,4058752127205888040982),(986,9445746394417134690464),(999,77378373754336014173110312),(1000,55530236583977),(1001,109958746873950),(1002,139102583488540),(1004,213856219611140),(1006,216055242866692),(1007,218254266122244),(1008,3557064724),(1009,213858904293420),(1010,222652312633348),(1011,3318039),(1012,224851335888900),(1013,8781650082668976988326),(1015,468429891147636781),(1016,19607553149858198186630467268401840132),(1018,3350793),(1019,1139537714419056815),(1020,4353872999243007352887),(1021,4169432591651031146543),(1022,37783101318059662709833774),(1024,3252501),(1025,968374534258720808),(1026,2292169807571370176393482675994628),(1027,3350805),(1029,4026966021),(1030,3320765255823988736044),(1031,4612217502561206722598),(1032,508966138500735024),(1033,3318043),(1034,3837386691972967055367),(1037,3318049),(1040,3252517),(1041,137452846440607),(1043,3350821),(1044,1139543210634698909),(1045,1085494519158989007),(1046,3285287),(1047,2271852729299684337516471925555249),(1048,309519165997400627436425879556),(1049,216057927548972),(1050,77380144799411770892738717),(1051,217707194990636),(1052,1153054010187808927),(1053,222105241501740),(1054,224854020571180),(1055,139103724904655),(1056,5192920855881346659210373745016988),(1057,1040437629077045288),(1058,213861052039244),(1059,37783101034299347255214084),(1060,222657145061452),(1061,1085493418036633764),(1062,1153048513099579564),(1064,307028474880452645345974018076),(1065,633901773675225362940823044252),(1066,3350845),(1067,3187007),(1072,896281203341713490),(1073,633898146455067176532620738724),(1075,3219781),(1076,3252549),(1077,619042563678369192688057835670),(1079,1031386441974095889),(1080,563012082606809141),(1081,3252551),(1082,3285319),(1083,3318087),(1085,7342632904285098229892),(1086,224307217989731),(1087,217709342736460),(1088,941349636483694696),(1089,2361467001749404704798),(1090,117659958837302),(1091,77380476696671216616276140),(1092,33853944789819433645621292),(1093,3318097),(1094,8191196629828961018006),(1095,1613906),(1096,126458938441830),(1097,255033179546553311831286497284),(1098,3318111),(1099,3837377668281373466665),(1100,4169459613798484017169),(1101,508960088569397265),(1103,1134992876326363189),(1104,125357748199465),(1105,72846230253995843654844549),(1107,722987208486467894123423760388),(1108,980482667253390441907690766409),(1110,9445818456958974894237),(1111,2535580993041180173232057266511876),(1112,2400521),(1115,463909248217456662),(1116,9445818459157528158248),(1117,32989040254996),(1118,828762948696899734),(1119,5192891137763694992189071203688488),(1120,1035953273654026336),(1122,1085494518890438832),(1123,711647912471830561),(1125,8117288054694178029629),(1128,4564091872093495685051750840246422),(1134,5132024103121443125869674379845672),(1154,139103321989174),(1164,1085491219885859022),(1165,8523260544995784310824),(1166,14905478154053499658272),(1167,83017289097269),(1168,712772),(1170,77379554359468629979152541),(1171,14942299601101434486815),(1172,1130504672546816052),(1173,950360687451996212),(1174,3837359656632179826705),(1175,72846340961482984128086209),(1176,42885852594182),(1177,139103590424767),(1178,57730561705539746627043349),(1188,117660629925952),(1198,37782510918652767135768616),(1215,463924093772251215),(1216,72846340749784110129520680),(1217,34155475169369098644045873),(1218,968380035038740532),(1219,8389492804),(1220,12953575596),(1221,8818399452329718177942),(1222,77380513806356338425209040),(1223,140753462083795),(1224,77379554359468629777588276),(1225,855786745819873430),(1228,531458844581601302),(1229,1139543212447031489),(1230,712724),(1231,846777894210412596),(1232,626470203914094998882981716151),(1233,292764215100563473),(1234,292763115857379348),(1235,72844791187259170231672977),(1236,3505286745255513260062),(1237,1139544862318362812),(1238,619027450555899340452879655069),(1239,1139543212782575799),(1240,12819202207),(1241,828762947891486870),(1242,4353895502397200211990),(1243,828762948696793238),(1244,101709120978984),(1245,73751411773994998611091508),(1246,1153060608801431711),(1247,76171218997757654090457127),(1248,4949363559028124375493191234527284),(1249,563007134804582473),(1250,1153060609204256956),(1251,68010268680581851062206621),(1252,72846488364282292471103628),(1253,8560320698774203703348),(1254,15053106176229601189969),(1255,75566055071188231870718099),(1256,9445746381770670088244),(1257,1085489568940482612),(1258,531454995955310607),(1259,30240126828564),(1260,972895730300870806),(1261,633895426335079557668581916712),(1262,140753931976926),(1263,16912654396),(1264,9002857885865813893172),(1265,68723168157725),(1266,968384434159108228),(1267,454899300049428509),(1268,240189082930335859501653393439),(1269,1318507669546836975705700224253956),(1270,9445732833580406005793),(1271,15301681193),(1272,105007722922016),(1273,105015844151461),(1274,85768685559861),(1275,9445872508949925167261),(1276,16107995241),(1277,1044962121573064887),(1278,12819292332),(1279,125352715100269),(1280,1153060607593250925),(1283,77380144857950869467300013),(1284,4563820564),(1285,123315045791168742289932332),(1286,10182976556045925785604),(1287,1085494519158808759),(1288,53198639728292136364343429),(1289,130856783601854),(1290,869296994543566888),(1291,619042563678337663642375544982),(1292,1153053460432085151),(1293,42041906555944420478323907749364359325),(1294,140754468847838),(1295,109960826789897),(1296,3320765255821304053764),(1297,454892702644117542),(1299,139100905914420),(1300,5192915901098505925667241630073016),(1301,32989040255012),(1302,30226466255621554296102916),(1303,37936842579973),(1304,968361341596360756),(1305,77380587494244092994830493),(1306,9335097462319832735908),(1307,531458844581601318),(1308,139104396025920),(1309,139100905914525),(1310,9003029036947050184876),(1311,619039843300095640392799936662),(1312,8855509135252101005502),(1313,3837377660034230853670),(1314,4169419059958408093734),(1315,77380144857960215316136109),(1317,5503361053),(1318,1026930679088717888),(1319,55528894308381),(1320,9445602264932789231649),(1321,1085495069048840375),(1322,348489191548199489154535333897286492471469),(1323,9298244508218461790415),(1324,16845750444),(1325,4612194960922965811241),(1326,508960090515300369),(1327,6778667081),(1328,14026547232),(1329,77380144857958566250020989),(1331,633901471333153050184327233708),(1332,1787971937918951430),(1333,16845873277),(1334,554007629043908630),(1335,626473226191728011716364329117),(1336,1026930678417629238),(1337,68727664648261),(1338,9002857882567748124724),(1339,9002839868169843277876),(1340,6912925737),(1341,4169401049959085973512),(1342,125357747904517),(1346,8389492756),(1347,1153060608331669711),(1348,454903698095939604),(1349,8389287996),(1350,8389165116),(1351,508962288599375942),(1352,990912328638914717),(1354,37386952409108),(1356,1139543209560957085),(1357,7121298997547969544253),(1358,130856582103199),(1359,14966071328),(1360,927853684095951003),(1362,61964864639088882328150158),(1365,1126030763625996447),(1367,563005482785480745),(1368,68723503702036),(1369,130856783405215),(1370,1751935993403334700),(1371,32989040255005),(1372,4353724365611360108575),(1373,68727664943205),(1374,436884902009708561),(1375,97926681165491702541647941),(1376,9445818464106941358256),(1377,113260906135695),(1379,653661659850430338636724617220),(1382,126456052375695),(1383,8523413684433733386406),(1384,468412297619251205),(1385,1040455223679312073),(1387,1126023616330735799),(1388,106115557081245),(1389,72846562326921515114274992),(1390,9003042556540749717573),(1391,106115557081140),(1392,37782252641724884092043308),(1393,35666484797865655720460309),(1394,62569327476838052316414088),(1395,68727060865084),(1396,9445872508401847091374),(1398,1085473625417711668),(1399,508942495712010257),(1401,2393564519592821951499381516967957),(1402,35665599322618872151064580),(1404,4353927054535982473254),(1405,508946894631018513),(1408,35665710034617308832768041),(1410,557140121105158536195325821085),(1411,869295895434641574),(1412,12953575478),(1413,1022420481855488052),(1414,9335137986467725099094),(1415,309520677302267114360011931652),(1416,126457259827241),(1417,139104396026044),(1418,6308945942),(1423,77380144857962415681773744),(1424,1013428677844189334),(1425,67294276837966923028887300281303449604),(1426,9445818460806728720560),(1427,9445872513899338244253),(1428,1130533264211607716),(1432,68010010358585532997468212),(1433,1139543211775549492),(1435,8523260553794293334068),(1436,1013428677844287638),(1437,137453853196399),(1438,37781182613461273590161429),(1439,35737819324445),(1440,56631627399206),(1441,131951059410985),(1442,819742003734683782),(1443,132507124637873),(1444,6494006103054195196039),(1445,10470203527),(1446,131954818285649),(1447,1013428126611865759),(1448,9003096602489420095684),(1449,1153043558652370966),(1452,9297978754048064987190),(1453,1153054010657718444),(1454,9298194926832661831741),(1456,309519165997544756919897989124),(1457,4169401049959085973511),(1458,454896551404675113),(1459,1153043562075881631),(1460,1044962122512392367),(1461,34156250045217882449068076),(1462,1153053461439013079),(1463,1080989267109158966),(1464,13429734148748914032660),(1465,131956697792617),(1466,1026930678417924150),(1467,1035932929870848134),(1469,3837386676580274069545),(1470,33853944789817235360546820),(1471,508966136420106257),(1472,562979093835259945),(1474,454896551270432809),(1475,8892199941622662946973),(1476,563009334029361188),(1477,373841655125557252),(1478,4169432588350818648072),(1479,828731057691500596),(1480,120410953269398),(1481,31131979875570177766735876),(1483,752158315597078564),(1484,106115355779217),(1485,1837530776884428881),(1486,463926292258414633),(1487,53332421115935),(1488,783720903834050612),(1490,508942496047636512),(1491,47832447107091),(1492,1139543211305590836),(1493,37783064257919085946699796),(1494,4169450606598088564777),(1495,7932969247590541836447),(1496,968380035038961716),(1497,950363987329343654),(1498,1153060607257723039),(1499,33853944663714794848952324),(1501,37478951172067865758367772),(1502,67103315944335515105501319),(1503,139102650900639),(1504,463901001410486280),(1506,4169428067157797052452),(1507,972895731106570441),(1510,62871559003799854209179781),(1511,139103120662718),(1512,463926291855745065),(1513,139104395567156),(1514,62128917159968),(1515,463904850171043881),(1516,7932964725840985636894),(1517,7932996253789706584092),(1518,563012082607079492),(1519,19345063877848428137775132),(1520,468430989786751023),(1521,1085489568940286109),(1522,563012082808430628),(1525,2361467000100271521822),(1526,2361467001749538963486),(1527,8389099579),(1528,8389091357),(1529,139104395731133),(1532,9445602263833278406813),(1534,463926290647785513),(1535,33852284393686771224117264),(1536,2089249138005804045390101610545156),(1537,4612190461172098981941),(1538,139104396099806),(1539,1153060607727427743),(1540,30226023524754383364472836),(1541,139104395968702),(1542,123615026513588734533140508),(1543,3689691127350883926025),(1544,19608222563471558847637949383906213892),(1545,8389009453),(1546,68726456885325),(1547,8389140539),(1549,8892199941621991858333),(1550,1004420927289032734),(1551,120411020517526),(1552,8389042205),(1553,1135039613288546406),(1554,55530840727572),(1555,139104396026081),(1556,454906444660129796),(1557,35667149065323536439697440),(1558,1130507972356915350),(1559,1153060607257665695),(1560,77379185420047264759857182),(1561,1135029716073283614),(1562,53332689936416),(1565,101554381038103767474765840),(1567,53332622434333),(1568,2068966730215651793863039443591174),(1569,2535553758662547331754168758362118),(1571,141295566585920),(1572,1085494518689046718),(1573,8781695141208057897161),(1574,1085494518957662409),(1575,85768417058849),(1576,1135012121739755550),(1577,1004420926617862174),(1578,1139543211305844895),(1580,8855473044871222468647),(1581,562985691508899871),(1582,468396903785209861),(1583,76171551048213166906933438),(1584,60480052568102),(1585,8892199942722308931744),(1586,25087350827038277195972612),(1587,57181383303245),(1588,77379554490089513793355921),(1590,512567931169877181789862240392),(1591,633899355676039203789737746633),(1592,999917878961954963),(1593,1139543211641372724),(1594,8389271629),(1596,33853944789827131569438764),(1598,27204004132632391682940934),(1600,9445818460806795624557),(1601,1103514415360712870),(1602,1819489987478298665),(1603,1130527215958171846),(1604,968375087236636724),(1605,4219251282054889266484086431613062),(1606,8892371097102147199126),(1607,8265141262350749859990),(1608,130857119236286),(1609,86321663098932),(1611,745540),(1613,495452590638030889),(1614,132506050896044),(1615,9445818460256838688944),(1616,1085494517548261569),(1617,1139541012484047021),(1620,1035888394213187625),(1621,2072790),(1622,15435898921),(1623,68727664549917),(1624,1004420927825969182),(1625,1026943325016195102),(1626,968375087236792479),(1627,4612194982366664065072),(1629,59930162012180),(1632,563012082808430660),(1635,1837530776883953695),(1637,8389492827),(1638,563012080190726176),(1639,4888617852484910064303763817816162),(1640,1035948325315731656),(1642,9445858997602965242062),(1644,7969916788280344584325),(1645,8191327264457543311495),(1646,9445602264933594439713),(1647,8449437545957482864692),(1648,1139543212379529268),(1649,1139543212245098548),(1651,15089670863666976956420),(1652,35667149065325183559393312),(1654,6612357717889013334045957464637512),(1656,8892127868083760144436),(1657,463906499438460975),(1658,76471273209926263048142876),(1662,8855504620655411175476),(1665,67102393314367063764467750),(1666,563017030878896181),(1668,1076488417469587590),(1669,20771479616326887109168025268530839593),(1670,53332622712861),(1674,68726725025821),(1675,132506654875825),(1676,140753462059223),(1678,139104194404542),(1679,508960090515644448),(1680,224853684822022),(1681,9445602263833815384224),(1683,2990397),(1684,309515236545891130059574911016),(1685,797212457570738214),(1686,30225949719762040749342724),(1688,77380144857964063808282807),(1690,118478862856832460708495401),(1692,2393581855892081538009342555766788),(1693,61026586763311),(1695,4169324478868675223593),(1698,9445732866023918813356),(1699,70125114020586610859188256),(1700,58337681405932864185557137),(1701,2656506796896321347588),(1704,73753367358584481774158025),(1705,9261364535817794076873),(1706,6778593300),(1708,68723839180832),(1709,132506252337342),(1710,1153054010657718447),(1712,77380144799411771899830473),(1713,37781809897339221321302060),(1715,1044962122311262409),(1716,1153058959735447774),(1718,62128917299273),(1721,1153052361591603359),(1722,73753182900152593737654468),(1723,279801652587471656091822325789),(1724,68176163799068),(1726,53332622712863),(1728,1010196855121254346185310306348),(1730,9445746394416664535185),(1731,35738289020960),(1732,436884902143983647),(1733,436884901674221599),(1734,8191322758108935348359),(1735,1787976884513071108),(1737,67624126308374),(1738,9335052387280023371806),(1739,1130525566757953671),(1740,170159794762035864301730881841884383772737),(1741,73752924452052735045443636),(1742,633894519419322388764960268340),(1743,1080973873946370102),(1745,707147060348526644),(1746,999917328065290387),(1747,999919528296767623),(1748,4169459613797343305769),(1749,680108419080183858),(1750,68726255263797),(1752,2597141),(1753,15436677225),(1754,436884902144081949),(1756,999919528296767638),(1759,139104396026076),(1760,292768064196567069),(1761,68010268698602296885616785),(1763,562985690770702365),(1764,2515276312909971273525938507595804),(1765,1139535514053419196),(1769,1080995317645107374),(1772,77380107892408975294390422),(1775,68727060865097),(1776,1085495069048881318),(1778,1013428127752855750),(1779,123709689569481),(1780,8302003217603390611639),(1784,68723503636517),(1785,131957436235919),(1786,68723033915437),(1788,391858251249369095),(1790,72846562344937562689806512),(1792,1103503968993730758),(1793,562985691710218269),(1795,1085494519158989001),(1797,17531453724441157293981700),(1799,139104396042430),(1800,15089760920264280948740),(1801,62128917061649),(1802,1071983720276877513),(1804,8191322758108935544991),(1805,70126147029208501911461908),(1806,1130525566690705558),(1807,8781650096413811916950),(1811,13429734148748914237484),(1812,1153060607592603709),(1813,131957302001805),(1816,139104194404535),(1817,9335133491666540486862),(1819,8560302678328783478967),(1820,1139543210634780829),(1821,140752388079739),(1823,126459138875433),(1824,454893802491289620),(1828,5192923328738667914020240177209492),(1829,1044962122311327951),(1830,139104194666718),(1833,247606143699950350403966746630),(1835,118209782145156),(1836,531458295094239270),(1837,2535581007850779731441294495596550),(1840,139103322218702),(1841,1139540462862344349),(1842,811028),(1843,1783494176277905440),(1844,139103322169534),(1845,4169432590551519699012),(1846,1139544861982818492),(1847,37782252628212986369548334),(1848,999917878962077875),(1849,68727664689229),(1850,37480722248663321169739820),(1852,4612240023311276949550),(1853,14315123789751604518916),(1854,14362787959),(1855,562985691240636452),(1856,26296165952668867930267652),(1858,1013428127752831126),(1859,77380144799411770892746909),(1860,508963937866604583),(1861,122609976590540),(1862,14967038156),(1863,562985691710398512),(1864,68727664549933),(1865,688330328327469298499432202258),(1870,139104194666711),(1872,292179843464115451662010851334),(1873,30829305680793252013326340),(1874,1035953270835454006),(1875,35667149065323534828773383),(1881,218256615055366),(1882,139103120662711),(1883,2656412220204165152772),(1884,161079661477892),(1886,4169459613798484222000),(1887,77380587593335931865243849),(1888,139103053660317),(1889,4058752127207096115207),(1891,163859),(1892,139101174472756),(1896,53332152868895),(1897,8389099540),(1899,1918587497101152796676),(1901,68727060668489),(1902,968374537145335967),(1903,1126030763625996460),(1904,37387757854749),(1905,7584014377),(1910,62128916791313),(1913,292766963879632913),(1914,4612194960923569856553),(1915,20771479616326887588873453073735303223),(1916,468429893160902701),(1918,1103486374659940518),(1919,1044962122512515238),(1923,17282012711228561125202492453550333956),(1925,70126220870269782511984775),(1927,4612194981816908029993),(1928,851242456342577193),(1929,1728532),(1930,68727060406301),(1931,68723436593188),(1933,6778740809),(1934,8322023476),(1935,468429893160738821),(1936,101553901355192311743774736),(1938,68725986926624),(1939,508942496182009897),(1940,3800322043399268196374),(1943,563012082741321801),(1945,563012080190865453),(1947,4501284810151336255514),(1957,4353900032388126728239),(1960,1085485720649588893),(1962,45084876267529),(1964,4362510365),(1965,1126032413497737409),(1966,58337533705856942135672968),(1967,6612657301796372035301741402112072),(1971,139103590539457),(1973,139104395911375),(1974,88255274550017976772689957),(1975,14499388562457818710020),(1976,5503557705),(1978,968375087236694163),(1985,8389353532),(1986,4169459612147606102033),(1988,68010047315145517354434694),(1989,563017030409134125),(1995,123709890871453),(2000,68726725025851),(2007,722988418703555085364703068164),(2028,7121271975400583823510),(2029,468400752277233669),(2031,508966138500735047),(2040,132506655170758),(2044,30240126869509),(2058,1783461190794838047),(2060,106115154231348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc17681eb0855 0x11a400c83d483d7 0x1b2478d862b0aca 0xfb200cc8e9089e) (w 0xf940f5808b070e 0x20e2045c33111b2 0x235c00c808b05c2 0x6241c583a10746)) (q (w 0xc02d87c911d6 0xbc207876f04be 0x1e1c2b485b88033 0x150c37f8a62805f) (w 0x64471405b89a6 0xc01888e51b66 0x17bc3e482968007 0xe00188e08033))) (q (q (w 0xf42045c2dd1a45 0x626238810103ee 0x39c7598e5b1151 0x7ae17a8f831176) (w 0x20ec7b881f51a71 0x394c3f28a0b072a 0x24c407380ef1a42 0x25b435c82b71bea)) (q (w 0x4343ca425f85ea 0xa4a086c2f503d6 0x10f415782dd05a6 0x10bc1e48a288527) (w 0xa5e20087c70f02 0x14bc47783470871 0x2efc46c42e191da 0x1d6c24842ed91de)))) (q (q (q (w 0xb821a3cbaf022e 0x237c47388e306ba 0x180c47642e18006 0xbb4471861511ce) (w 0x902170c00305c2 0x2b640ec806f03fe 0x31c417482d7001e 0x14bc27885d31186)) (q (w 0x23b446b88e90fa6 0x3084106835d0d72 0x238c46f85a311ce 0x324c16e813085af) (w 0x7fc35a80ab0496 0x18b408881d5133e 0xc8480c8985160e 0x446106835d0602))) (q (q (w 0xd1c08882d711b1 0x8d400188df06ba 0x4c617085a319a2 0x1dbc0c4860304bd) (w 0x2aa12fc8e311ce 0x61c46b83c11b46 0x23a429781d70c22 0x2e3c15b835f11da)) (q (w 0x97c47188e706be 0x169c1288ef684bf 0x3b0a128ca851cca 0x224c0038bed1a76) (w 0x94407380ef15c6 0x1f4c76d810d072a 0x1dbc17a8df511da 0x211a086c8e311ce))))) (q (q (q (q (w 0x235c14280eb03ee 0xf0456f8ed31a06 0x18440c182930716 0x236429784070bfe) (w 0x97c473835f11da 0x97c08688e30afa 0x4c4475857d0832 0x436001823505c2)) (q (w 0x4c64818a3911f9 0x23bc46f8bf30881 0x38e44fa41f78f96 0x3dac51c84d311d2) (w 0x2442128c41911de 0x34a12fc9171472 0x1852069c4070bfe 0x9464718cd104a2))) (q (q (w 0x100422086af15b1 0x10644dc88df11ae 0x23a216bcc210f96 0x2e3c170c8df06fa) (w 0xd1e16b835f0f1a 0x348426984d51415 0x6242f489310cd6 0x1c3c46c88e9056e)) (q (w 0x1a2435c82f51bea 0x34c66882eb11d6 0x168c12883470f96 0x218a069c003021a) (w 0x23a421985e903ae 0x2e3c66887cb05d6 0x168c12880d306be 0x239c4718003021a)))) (q (q (q (w 0x43648288ee81a7 0x26e446f80b111ad 0x9460868c210832 0x6c41e0808b088d) (w 0x442045c35f0f9a 0x94446f8b6d1432 0xa6447741118f9a 0x1e2416e8a1484a3)) (q (w 0x15ea1a3c7bd0886 0x20dc3ef8eb3145e 0x266451b80fd03ea 0xe9c1ca834707ba) (w 0x23ac0c481eb0716 0x6263b788ed1db6 0x1bb41c58ec303d5 0x23642038d73068e))) (q (q (w 0x235c76d81b10312 0x278c3e688ed11d6 0x46c6848e848313 0xc145a5877d0f72) (w 0x2c2c055875b0ec2 0x7ae3b485ef064e 0xefc3ca89891c75 0x1d6c13141f58716)) (q (w 0x1da40fa832703d6 0x23ac79788e903ae 0x22c1af833111da 0x1f3408882510312) (w 0xc06985ef046a 0xb5c0fb411191c6 0x7ae5f9809c8313 0x7de00181890221)))))) (q (q (q (q (q (w 0x3ec0f3804700b5 0x24941ee81db146e 0x23bc4f188d70a76 0x95417587cd11d6) (w 0x1dbc0f585ef193a 0x17bc64e827903ee 0x11e00180d30222 0x2d2c5bb80770481)) (q (w 0x73c4e8843f0e46 0xd7c4e9808b077e 0x11c00182eb0f9a 0x34c2f78111193a) (w 0x4c4eb40038006 0x11e5178b8d002a 0xc4728db300f5 0x28cc2a484d28007))) (q (q (w 0x16e3c087c31ed6 0x1de17a8df51755 0xf8409689830859 0x42c424891d07ce) (w 0x23b4069cb9f17aa 0x4b604388d90223 0x230c0f5c2cd1131 0x237c08b8a170342)) (q (w 0x17fc1ee87c10dda 0x45c0d08a1683ef 0x226c11ac8df1186 0x7de3c088ed03ee) (w 0x9063eb8a1911bd 0x4b412081f711ad 0x4b647388e11eb2 0x16242fb86db075d)))) (q (q (q (w 0x1f0c7b58ec109a6 0x23bc0fbc8291532 0xdcc474425191be 0x6141288dad04c7) (w 0x4b44708f5911ae 0x3d6446b412d8006 0x19e41de837304a2 0x4b609688e10dfa)) (q (w 0x30a2088c18d0221 0x229c31588151856 0x39d433d427985ea 0x9e4517868f192e) (w 0x26941c688371042 0x2cfc46b876f1176 0xbd4679857d12ba 0x684435427997aa))) (q (q (w 0x7ac44988c301f6 0xf7c3e086ed058a 0x39c0778ae307ba 0x23b417a876f0afa) (w 0x17fc59f88d711d6 0x3b1c74941eb91b2 0x9e41b0841d0fce 0x1e0408881eb1176)) (q (w 0x23b447581f319e6 0x7ae17a876f0afa 0xcc446b805b03e5 0x23ba0f5c1eb167e) (w 0x1bf446b895d00b6 0x7ac59f83310afa 0x4b4473800311c2 0x156c1bb8f12825b))))) (q (q (q (q (w 0x4be719812f0b8a 0x124c22e80e11c35 0x23a4007860f00e6 0x23bc4388cdb18e2) (w 0x16742f788ed11be 0x202c45741eb825e 0x23bc679839d1cfe 0xbd409788eb11da)) (q (w 0x3dac730412f83d6 0x30847cb88d683d7 0x61446f88ef1c6e 0x17bc3e48d6103d6) (w 0x16cc1f2813a83e7 0x240a09dc1830636 0x7cc59f813b115a 0x1f246b0862503d6))) (q (q (w 0x16742f7812f0aa6 0x35840f588ee825f 0x4b20f9c5ef0f92 0x4b64708003025e) (w 0x34a097cc2111e5 0xdcc16140d3831a 0xdcc4bc427992ce 0xdc413c86830b62)) (q (w 0x1bd2162c0890cf2 0x1cfc16142cd916a 0x25fc26d8a2c85af 0x157c13989210e52) (w 0x2c4c4b143478586 0xe2c1ce82c311de 0x12541a388e486fb 0x19f41be880b0e1e)))) (q (q (q (w 0x36b41b98970868f 0x239c1a385b112f2 0xc16281850112 0x23840968113025a) (w 0xb163708434825b 0x1f02092c125084d 0x96c15182a71d1a 0x75c12284f3058a)) (q (w 0xd1e03a87810c1e 0xd3c25581ff144d 0xf3445e89fd1cae 0xebe3b3830106b6) (w 0x17e45d0882309a5 0x1e041e784f3058a 0x15042a58aa0858b 0x1f046f980c502fe))) (q (q (w 0x109c21683dd055e 0xebc46f417f8342 0x2aa1e6c8ef025a 0xe2c1d181cf0852) (w 0x18342e980f31a8a 0x239c034835b0602 0x1e343eb88df1006 0xf36387812d079a)) (q (w 0xf464bd83af1285 0x17dc1eac5a106fd 0x125c3cf863109a6 0x2ea43b38f6b0f86) (w 0xc1e888ef07db 0x23621e8c3cd025a 0x1a4792860d0b9a 0xf4446f826911ce))))))) (q (q (q (q (q (q (w 0x238447583cd025a 0x324c2438d8c879b 0xf4619380ab0ec2 0x1bb438a89f10f81) (w 0xe7c308887719da 0x1dbc615809500f6 0x197c389863e873f 0x1fa423c862b08aa)) (q (w 0xd1c07e810111d2 0x235c439836906da 0x35dc265887f101a 0x98415c8bd50716) (w 0x2e7c08588c3055e 0x12546c5818d024a 0x1dbc709833100f6 0x230c16288e8824b))) (q (q (w 0x1aa2162ce1311b2 0x18a464b83478892 0xe7c30884f91352 0x23a446b860f1a1a) (w 0x17fc5ea807b092a 0x454256436991b2 0xc1435489cb001e 0xdb6307875f0ec2)) (q (w 0x1e04162814f06d1 0x166c00889e4858b 0x135c40a855d1716 0x37241ef82fb0ff2) (w 0x1c3c5ea8c2b02fe 0x18ac3fd87670f02 0xf3c09b85ff0ede 0x328a0bfc0751462)))) (q (q (q (w 0xb7c040828315ca 0x135c43589b1039e 0x1d40d0817f0272 0x1d9c3c0870f0ede) (w 0x17e451883cf0bfe 0x53c1cf88d68273 0x23642ff88c30272 0x125409282c50c56)) (q (w 0x4b43c08e130006 0x31b44d84125879a 0x4e60d087bd19aa 0x23ac473812511dd) (w 0x203455f8c96824b 0x184473384f910d2 0x2545ea860d199a 0x1d5c1a34095982e))) (q (q (w 0x1da41b6813902fa 0x17fc03a860f03ae 0x21c0a7808511d2 0x4e63878495012a) (w 0x2f7400e87fb1e0d 0x1e64475817f8c56 0x305c09c8be50d7e 0x4943c687d711ce)) (q (w 0xf3409680030e1e 0x23bc1f688ec824b 0x23642f18c968273 0x184427c85cd1b32) (w 0xb1603d8f250c1a 0x2142ab80750f05 0x60c043814f05bf 0x23b447588e9058a))))) (q (q (q (q (w 0x20f443982cc858b 0x23ac3158ce91cce 0x18343088d5909f2 0x1dbc60b807b092a) (w 0xb7e16f8086859b 0xb340c1819311ae 0x239c09c82c511da 0xf340968003024a)) (q (w 0x4e62298e6a824b 0x2aec3cc877b02fd 0x5f20bfcbe50d7e 0x1da438f836d0892) (w 0x49447042c583ae 0xebc0b941258112 0x284c6f242cd8006 0x2d0463084650dda))) (q (q (w 0xd6c052834f03ce 0xb8446f88eb0602 0x2c12170c8ef0bde 0x370c0d784c10b7a) (w 0xd1e2ce855500ea 0x2cc464980730925 0x230c57788d90be2 0xd1e307870f068e)) (q (w 0x32bc1d181451da5 0xf743bb8b3a828b 0x5dc7998f8b0ee2 0x1b2435f862b1f42) (w 0x51446b834711d2 0x23bc2f782e111d6 0x49438782cd0006 0x2b8439042e1825a)))) (q (q (q (w 0x29d21a3cccb1022 0x193432584490ebe 0xee419643698ed2 0xb8617088e086db) (w 0x4b400183ed0599 0x3e5c4c081b4873f 0x61452b84b910f6 0x31c40e788b90aa6)) (q (w 0xc04134834d06b6 0x1f246b088df0536 0x16742f788ed0aa6 0xcb40a388d6879b) (w 0xf743d288d91c06 0x212c5ad88390bda 0x6140eb87691172 0xa6c2f78d610aa6))) (q (q (w 0x2d4c65741478f92 0x333c7cb80fb11ae 0x51c4748a570c56 0x6143e48d6111d6) (w 0xcc447785ef11da 0x4b41cf83cd0ede 0x170a0a3c8e10006 0x3a1e6c5ef0f92)) (q (w 0x31c40da81cf1302 0x200c134834d06b6 0xb840a342698bde 0x7fc1dc4125824a) (w 0x183c0eb862d053a 0x1ba20a3c35b0602 0x192c22c84b70b06 0x1da40eb860f0d52)))))) (q (q (q (q (q (w 0x1ec09288e483ff 0x492170c3b7024b 0x17fc16243b78dfa 0x51c46f80ad010e) (w 0x1dac33e81d70ed2 0x49447388eb077a 0xedc1f688ef05c2 0x3432162c12d0006)) (q (w 0x53c46b83a301e6 0xfb447782c511ce 0x23840968003076e 0x307c5a2832c81e7) (w 0x17b42e787a50ca2 0x22e4425883916b6 0x154c2ce81d70ed2 0x17bc3e48d61079a))) (q (q (w 0xf3414d8269077a 0x19e409686fd0f92 0xe7c001859d024a 0x19f44b140f381e6) (w 0x78c2d88ce304d3 0x2b40c182de858b 0x75c3b488e711be 0x3fa16fc70f0c66)) (q (w 0x9cc490899d0036 0xb84134896485c3 0xb7c1cfc8c11d4a 0x4dc3878271092a) (w 0xb7c0a383bc85bf 0x4b400182c511de 0x51e1db80f3024a 0x78c2d8849704d1)))) (q (q (q (w 0x239c05688de84d3 0x18cc0eb8769029e 0x2b6477870f04e2 0xe7c1d181930e7d) (w 0x1c3c24a80ad1182 0xe2c16b40ad91de 0x1a431688e711ca 0x51c13480ad077a)) (q (w 0x4940968003076e 0x3cc05a88e101e6 0xa9c12440ad8006 0x24cc57487bb05a6) (w 0x92205ac7c70f02 0xba40d680c5159a 0x13c430888c30a3e 0x262454d40f391b2))) (q (q (w 0x92c0dc81d31456 0x29642d484a4824b 0xba416e82d31312 0x3cc0c18125055e) (w 0x2aca079c8ed0d06 0xb4c12d83fd1be6 0x17fc0d1812505ba 0x230a079c0f3080e)) (q (w 0x43c092c8d909e2 0x1b40398075001e 0x23b430780f3025b 0x2db459384d281e7) (w 0x51e3e387811ece 0x20c4c4809f0f81 0x3140638df30102 0x6b430885d30a3e))))) (q (q (q (q (w 0x23b4092860d05d2 0x20c74587c084d3 0xb1606280c71be6 0x37cc16285fd0f81) (w 0x20c04f8989018a 0x147c06280c70102 0x236409282e90862 0x27e47682690306)) (q (w 0x6040ec80a30489 0x12f4261858d13ca 0x9a630784d308b2 0x12f408a845d001d) (w 0x183c134847f0f36 0x3e446542698bfe 0x19340dc81d91456 0x137c27184e509c2))) (q (q (w 0x11743a7864e81f3 0x3c3e08c9103b2 0xd6426981150a1a 0x3e62ff860f01f2) (w 0xba45e68041001d 0xb4c21d8b668083 0x3e4020826905ba 0x17fc0d1810f0252)) (q (w 0x237c079809f080e 0x23b40968003015a 0x23ac4738003015a 0x2db405d84d28083) (w 0x27e3e38f670eca 0x1d1c0e588151d71 0x15ec2ba8ec7145e 0xbd445d89d704ce)))) (q (q (q (w 0x18cc476868311be 0x106475804106ee 0x21fc50e88731ebd 0x29740858b9f0ba6) (w 0x1d428740f38316 0x1014040870909a6 0x6b4221898907f6 0x3e61e487c705d2)) (q (w 0x230c315813901e5 0x2db407c88e911b2 0x125447687c7177e 0x3ce3b783710afa) (w 0x1afc5f283151509 0x3e647788e915ce 0x23ac1b888ed01e6 0x20540e240f391ce))) (q (q (w 0xbd446b88e90c56 0x3cc47583710253 0xc056804111be 0x2582020c6fd0112) (w 0x1922079c96b066e 0x6c41d4412d8c1e 0x23940b981398536 0xc02087cd0062)) (q (w 0x126c3bf4041815a 0x19340f381f903a6 0x2dac35e86610cbe 0x1d1c2b08a730f22) (w 0xe541d384490e86 0xcc4769857b0aea 0x1bbc13241c58ed6 0x1b145b087411a5a)))))))) (q (q (q (q (q (q (q (w 0x2a347c187990f2a 0x7e617487028397 0x49429a81a30525 0x72c1c581f91186) (w 0x1dac0e280e701de 0x100447688eb11de 0x239c0a3863306ba 0x6da0e2c60f092a)) (q (w 0x2efc21c80b500ea 0x7141d4860f06ba 0x1bf400180ad0082 0xa5c1b880f8816b) (w 0x69c54f41c586ba 0x239c1d487c71d6a 0xd7447680b5038a 0x22fa05ac041015a))) (q (q (w 0x2d43e68de908fe 0x22402080ad0006 0x3b2404f40418dfa 0x27945e3830c813f) (w 0x272c0ff876108b2 0x2c2c4f083270d52 0x75c307835f0782 0x1d412540b58ed2)) (q (w 0x6442d541a785d2 0x1dac3b789408323 0x69c0c888e6838b 0x183c0eb809f016a) (w 0x1041af800311da 0x5fc474409f815a 0x23b430a88df11d6 0x1bf404f80ad0082)))) (q (q (q (w 0xeac67386b2813f 0x277c35f8187198e 0x185447488d711b2 0x3d447380ad01c2) (w 0x440ea83f70156 0x2ec41d789850c5a 0xd7c476809f0642 0x23a204fc0ad0082)) (q (w 0x35c47788eb1382 0x13b4273811b025a 0x22fc269861d1672 0x1d5c3ac875b1b2e) (w 0x210463785d11bce 0x16741668b4f16da 0x27c3e6808b0bde 0x1041af800311da))) (q (q (w 0x1bf40444041815a 0x26241ac40418082 0x22e0d680810106 0x12c204fc5f71939) (w 0x1ef445c83dd123e 0x134c2fb8787193a 0x6141758b250cce 0x5c404f40b58f96)) (q (w 0x27e71c8ec109a6 0xc5428f8c810c81 0x23bc60180770862 0x18ac7a888d9013e) (w 0x2d41de88e90252 0x125446f88e711d6 0x6141758b250e1e 0x2b402087cb0006))))) (q (q (q (q (w 0xe2c60d88d8816b 0x239c46b8c031da2 0x239416188df1842 0xc3878495016a) (w 0x2d6056804105d6 0x92c121806d0429 0x35e175818505b2 0x2d402083310311)) (q (w 0x3414d40b5815a 0x125405a8113029a 0x1043e5870f0006 0x71c06b400d815a) (w 0xd7c3e582eb0f9e 0x2d624a870f02ea 0x134c2ab85fb036d 0x299c5608737163e))) (q (q (w 0x2b7c1ec87011aba 0x3b243e58b2515da 0xd7c05a83bf0782 0x104006818505d6) (w 0x372001c003015a 0x1a3c5c6800d8a62 0x250c49e893f14e2 0x11f2020c939126e)) (q (w 0x1fb474480630a46 0x1fa43ec8ea310f2 0x2bbc01b81db01fa 0xde3b78ab907ca) (w 0x14bc227800d0951 0x239c474800d808e 0x2b647188e111da 0x10633c85f30082)))) (q (q (q (w 0x19c4339848d0555 0x237426940b59586 0xec6c38c4081af 0xf946c58657050e) (w 0x4a63b78ab9031a 0x17fc2fc823701ad 0x1e04094891501af 0xdcc480897b1d82)) (q (w 0x392c32a8951167e 0x3b0406b41298c5e 0x23bc46b88d90f02 0x23841bc8b3f01a6) (w 0x18bc72588df0252 0x2b2020c0030082 0x239c46f804116e6 0x2b66cf88848083))) (q (q (w 0xc2f983730639 0x344b140d78082 0x2dcc03d895512ce 0x10447380ad01ae) (w 0x254434c8948801b 0x10400680d7928e 0x3b0453788d8801b 0x235c47780d30f02)) (q (w 0x10647683731eb2 0x18bc2f98b691c96 0x119408b89d88253 0x14bc0698a8f11b2) (w 0x238c2d188ed11d2 0x238447380030252 0x1d841d94129801a 0x1d9428a89fd147a)))))) (q (q (q (q (q (w 0x17cc77f8b690c5e 0x1c14020412d840a 0x18bc2f98b690ce2 0x2dcc0444041840a) (w 0x4a406b88e70082 0x394a006c003001a 0x54c12e83c50076 0xc3c32680290296)) (q (w 0xe7407080e70372 0x23bc09d831b1cfe 0x2cfc46b83bb1f2e 0x18cc00688df05ea) (w 0x17cc72580030be6 0x134a020c0030c5e 0x1fdc017840d0e12 0x23643e28e69107e))) (q (q (w 0x1a3c01b88d711de 0x237c4748b3f10e2 0x17bc018865511c6 0xc02088ed16e6) (w 0x3201bc8e1001a 0x1dd201bc0370226 0x28f42ca800f0c32 0xd5c3aa87610612)) (q (w 0x15b45b485ef040a 0x912020c62f0be6 0x764037861f1102 0x6bc0208e570b1a) (w 0x276c7cb823d1186 0x3084052869911ae 0x17bc47788e311da 0x1bb44fd8eff025a)))) (q (q (q (w 0x18bc10285f30ce2 0xde00680370006 0x235c36086bd01b9 0x23a4477844f1dc2) (w 0xe7457388e88083 0xdc47188ed0082 0xc447288e1001a 0x12bc1a0400d801a)) (q (w 0x2e4417980fb11be 0x141c3b284d306fe 0xde1b988ef092a 0xc2c00781d908ed) (w 0x1454269825b0ad2 0x18bc32285070eca 0x10628d8201040e 0x146c6b381e7006d))) (q (q (w 0x121432286550c5e 0x1e9c3d78a1a806f 0x19d43a8875f0b5e 0x1be51d87810ce6) (w 0x1d4c3b08a1b0f4d 0xa941ee80fb147e 0x134c03781e70812 0x28ec2ff87811d82)) (q (w 0x147410d406f8bf2 0x1ea459f88d700de 0x44407c88d90bfe 0x237c47388ed13f2) (w 0xde01b84850c8a 0x3b74473811111b1 0xdc10286ab0ebe 0x3447084850c8a))))) (q (q (q (q (w 0x28ec4d640378006 0x17ec3d489b10ec2 0x34c269890d1522 0x1e0428a85071d82) (w 0x359c16188ef11f2 0x1914317837304f2 0x344738f590006 0x239403d89f9006e)) (q (w 0xaec0594037806e 0x137403389d5032e 0x19e41d8bd50a56 0x3a01bc03711c1) (w 0x2c8425a856b097e 0x167456984850cfe 0x3432288e50167 0x3601b80310006))) (q (q (w 0x237a01bc2ef1b7d 0xdc47788e71a52 0xc319826d040a 0x48a06ec57d001a) (w 0x26f42698ac100f2 0x1e047b587c31a32 0x185c37c88ef00f3 0x29c454641238006)) (q (w 0x255c20a89688253 0xd5a096c39d12ba 0x19c43298c910b22 0x4a410280a51bc2) (w 0x374091839d025a 0xc00686170df2 0x159c4e240dd8afa 0x48e37c87c3135e)))) (q (q (q (w 0x29640e986d70a15 0x1a5c60e87c10e9e 0xbd4152833d07ba 0x151c0f3891b0ede) (w 0x3437c862f04da 0xf4c2e341298006 0x1c3c4a98c471ed6 0x1a4c35c812d8df2)) (q (w 0x251c4a58129129a 0x376001800d01ba 0x3232094c0791289 0x2ae41528c3301f6) (w 0x185c094876f00f2 0x374300820503ce 0x1e6001800d0df2 0x1e41ce8c0311bd))) (q (q (w 0x180410284950e1e 0xc00680dd0df2 0x185c1b9407991c2 0x238c05b88e881bb) (w 0xc7400180dd11ca 0x48a05bc079001a 0x4a630b82051906 0x26ac1c58af31175)) (q (w 0x1f5464184d30b7e 0x167c59f81e70902 0x4a473e893b146e 0x1f0c7078ebf07ba) (w 0x1be416188ef12c2 0x23a2094c0030c2e 0x2dc09480dd1b5a 0x238403c800d0006))))))) (q (q (q (q (q (q (w 0x2634725891880f3 0x1f242f78d690eae 0x1e408980b7898e 0x36001800d0c2e) (w 0x1f1c21183c7110d 0x3bf43ad830711de 0x10041ae82051086 0x1e6006800311be)) (q (w 0x23b406ecddf11d1 0x4ee2f9812991c6 0x28f416e81d10485 0x3c09d86530e0e) (w 0x3dd477e8bb30ebe 0xd741028843041a 0x3400188df0802 0x3094488407980f2))) (q (q (w 0x52e073856301fa 0x5fe023852f1009 0x102401d81db0296 0x3b042e5414b87ba) (w 0xc0c30380bb0bee 0x1f1c54384230eca 0x3af466e8d1e8177 0x34745e786ed0ba6)) (q (w 0x2ec0a587c70d32 0xc32a8bbf0846 0x1e44778699001a 0x5fa0a5c8e311da) (w 0x102401d8ea11d8e 0x1c620bfc6990ede 0x193c35e874f1676 0x18bc2f981d90c9a)))) (q (q (q (w 0x236447485c90baa 0x5fc1ee85a311ae 0x14bc2e986110306 0x1a643018ddf1ada) (w 0x1e342be80030caa 0x52c03c88ed1842 0x1aaa03cc8e711c6 0x237c0a5c8430ebe)) (q (w 0x1e40bfc645090a 0x23ba0c2c003001a 0x626001800d0176 0xf7422181ad1185) (w 0x1c6c19e8535055e 0x19cc37681e70e32 0x398c2d786bd1896 0xbd447684851d82))) (q (q (w 0xea0c8c7c7150e 0x2e7c5c5880d07d6 0x2f5413383930216 0x23a40c380e90aea) (w 0x236446b89d71176 0x2efc211819106ee 0x27e417a876f11da 0x19140c2818911de)) (q (w 0x3a60018079001a 0x5fe001817f0019 0x3c05181d905b5 0x359c0d1810f0302) (w 0x146c10386450c5e 0xddc2ba410f8bfe 0x17fc2cd855d021e 0x3ec1ee869711b2))))) (q (q (q (q (w 0x146c0f38341067a 0x43e17a876f090a 0x5fc08789f901f1 0x3447680e90f1a) (w 0x1e6473800300f2 0x14429440e9863a 0x81420083550296 0x2e4421875f06ba)) (q (w 0x2b60068003015a 0x28f403982dd0491 0x194c2448707001e 0x3bf45d9875f0612) (w 0xd7410288430296 0x2b432288df0802 0x2b603c800d0006 0x34b410f87ed00cd))) (q (q (w 0x21f440c87d90fca 0x28bc07386990d1a 0x26744768d211d66 0x157c6fc89211da2) (w 0x1dbc6fa88e500f6 0x2b44738c2105ea 0xc32a807901d2 0x24ba033c00d0832)) (q (w 0x1e637c87cb1a32 0x18243bb85d31eb5 0x147c35e88ef0f22 0x239c22287311336) (w 0xbac3e586f90c2e 0x19e006800300ce 0x237c421875b15ad 0xc00680670226)))) (q (q (q (w 0x2e632280b2815b 0x2b414c813b11dd 0x44c05c87cd02a2 0x3a6001800d00ce) (w 0x3f47448c431ca5 0x76c12e88d90a3e 0x101c08284090076 0x276c7cb83dd1312)) (q (w 0x4a46ef862f1c96 0xbd447683a911c6 0x5442f7829911de 0x2e405686550f9a) (w 0xc00680670226 0x234476403b81d2 0x44c0a880b90076 0xc00680670f9a))) (q (q (w 0x237c1d788ee801b 0x359c020403b801a 0x302020c6450c5e 0x1c6438d80b50a3e) (w 0x324c35e8e2b0a7a 0x1c1c76082071cda 0x312c6b386730dda 0xf3c3b384850c8a)) (q (w 0xd3a033c04100ea 0xc041ad8205014a 0xec006800311be 0x1af422489868077) (w 0x75c3b4864b0c9e 0x1e7c2e3408d8c5e 0x18a056cf6b0f86 0x1b0c7c281c91162)))))) (q (q (q (q (q (w 0x2a3c7ef846b0a02 0x113c27b8523002a 0x297c2b2844d0002 0x19544718063889e) (w 0x17cc47480b58afa 0x30678e88ed0cf2 0xf5c08d87a904b5 0x15a46d38db90016)) (q (w 0x28d426984610bee 0x75c28a864f1c96 0x23b2074c7670c5e 0x3c745b988e9016a) (w 0x168c060833101d2 0x23bc001800d0076 0x73c1038244816b 0x4ac37382770236))) (q (q (w 0x39b42fb84b10bf2 0x15042a58ec109a6 0xf3c3b387810c8a 0x6e44dd40c180ea) (w 0x11246e5864308c6 0x1d7c31480c1097a 0xec198807500ce 0x1043b384850c8a)) (q (w 0x341e78003016a 0x1b4039800e80cf 0x23a403388c280e7 0x2d400180411c26) (w 0x230c03a8d4680cf 0x30d46bb40758892 0x325c46b8bd51a1a 0x19140338c4f00ea)))) (q (q (q (w 0x2d40018e13090a 0x2d402089f90076 0x3478e88ed0006 0x232020c8ef11ce) (w 0xae440840678be6 0x72440e88450fc6 0x7466587991df2 0x2f9466086bf0c72)) (q (w 0x305c47489f9182a 0xc03388ed00eb 0x10602088e1001a 0x1be4046c0ad11dd) (w 0x17744178610816b 0x3066be8b9f1b16 0x41d1852103d9 0x297c6aa8a8d0ac6))) (q (q (w 0x23a4349844f1386 0x19c2be865511c6 0x236404380c08003 0x324407d83428183) (w 0x1b2406085ff191a 0x180462681e711d2 0x19c60b8001092a 0x238405a86f90e1e)) (q (w 0xc020803b001a 0x10618e800191ce 0x259c4aa806312c5 0x35c0338b7300f6) (w 0x2dbc44240638caa 0x2ac036811c8183 0x104c0e7829d048e 0x8141a9834f13fa))))) (q (q (q (q (w 0x1b6322830106b6 0x3fa060c0670181 0xb5a06bce810332 0x3a617081930746) (w 0x1254033807512ce 0x18c03680c111c2 0x400680030082 0x2dd4442406391ce)) (q (w 0x1d4408e8a7680eb 0x19c44fe841300a2 0x8142c2834f1bc2 0x19c03a830106b6) (w 0xc30b86f9001a 0x14403688de80a3 0x18c000800d0006 0x9d430840518082))) (q (q (w 0x1b603d849f0932 0x256406b863b1a29 0x24844ce8a7d00da 0x19c472876f00f6) (w 0x125407488e480cf 0x4006805100ce 0x10400180630e1e 0x1854000c8e711c2)) (q (w 0x33f40554041801a 0x192c327877d09d2 0x18bc2f981d70ed2 0x4020812906be) (w 0x2a12020c003001a 0x14635f816b01c2 0xc14039406391d2 0x13a4374820b0b06)))) (q (q (q (w 0x75c3b4864b0c9e 0x23a4322835f0c5e 0x23b430a878d00a2 0x34000835f0082) (w 0x60c53040418006 0x185c4738aed088a 0x41af804105d6 0x8fa000c00d0006)) (q (w 0x1062f787c50ece 0xc006800111de 0xf7407d8a3e80cf 0x1d840f3833d0682) (w 0xcb412282f30eb6 0x9dc13f8461004a 0x193c3be84e90dd2 0x17cc0eb87690c96))) (q (q (w 0x963b780030c5e 0x1b6476810911d1 0xec01280b90251 0x17bc05c804100ce) (w 0x2394000800d0006 0x2392006c0010062 0xc0068617016e 0x3b7a000c0010062)) (q (w 0xe12a84111316 0x362158785084d 0xd443e08dd30695 0x17fc001c00306aa) (w 0x237c46c8413022e 0x1e0420c800106ce 0xd9c00140258222 0x32ac01288e68007))))))))) (q (q (q (q (q (q (q (q (w 0x34c28b897a804b 0x90446c403b831a 0x1ce01d80678832 0x3bd44b28f4b04a5) (w 0x1d6138869b1dc6 0x1d44bb8a7912cd 0x6ec3a0877b0076 0x23bc1ce819b0f2a)) (q (w 0xee012800100e6 0x3cc38e8a19010d 0x24f44b6896f0592 0x401287d70076) (w 0x34c62c40258832 0x9446c876f1572 0x3acc763403b8002 0x6fc01a87f1106e))) (q (q (w 0x2f043b983df0376 0x33cc5eb89b5178a 0x1e0417a876f03e2 0x17fc475869b0592) (w 0x32ac00080250076 0x1ef2039c8e711da 0xf7407d84651c3a 0x1d65eb89b50a06)) (q (w 0xe7477a89ed1749 0xec2ff807512f2 0x1cc3eb80250ede 0xee000869b0832) (w 0x1ca46798c170631 0x25941ce8b811f06 0x1a6c771803b11de 0x401282f50ede)))) (q (q (q (w 0x112c601403b80e6 0x2e0439483df151a 0x2ff46798bd7073a 0xbd401d897712f6) (w 0x239c0398001004a 0xee2388b62804b 0x2f4446b814711d1 0x3ad42e98c3f11c6)) (q (w 0x401288df11c2 0x2ae75a88de80e7 0x235c46181ad1549 0x38c45748df30542) (w 0x297426988df0802 0x2ac2e985fd187e 0x1cc47087c716da 0xbb44844073804a))) (q (q (w 0x1ce3c6802500e6 0x2f6449b84130005 0x1cc0aa8bbf0bfe 0x23ac0008781004a) (w 0x1ce01288e08007 0x2efc488814711e1 0x42c5cf8c7c8157 0x292c055860302ba)) (q (w 0x67c330803d0e8e 0x347426986ed09aa 0x2ff403a83dd0bfa 0x1a6c0f88bd7136a) (w 0x23943e38b6d0ede 0xc03988eb03c6 0xe00081e311ca 0x23b2055c5d3187d))))) (q (q (q (q (w 0x29a443f40038006 0x3b6c01d82b70bae 0x238c00088ef1ada 0x12cc06240b98006) (w 0x30660f84b11722 0x30472b80711421 0x9643e08b991be6 0x3060d684010f0e)) (q (w 0x37cc561843b0fd5 0x35e20080bf018e 0x3c6d284b318e1 0x3762074c07100d6) (w 0x152c14f80d70232 0x100406084d30106 0x10ec7ec40c1835a 0x2fc06287610102))) (q (q (w 0x10046ec85190502 0x150426884cd035a 0xb8c6f980bc818b 0x395c03e8bcd017e) (w 0x3042668541018a 0x2e6205ec1ad01d2 0x2fc0638ac31326 0x2b0c11c80c28183)) (q (w 0x1ac007830906ae 0x30620080c100e2 0x395c2c8858b19b1 0x134c28f80830182) (w 0x174c2fe85f70c12 0xea446181ad017a 0x55405c88df09e2 0x28a05cc0730006)))) (q (q (q (w 0x1e6c0c08c2d0136 0x24a04dc117142e 0x308404d81831dda 0x41f988d911de) (w 0x28e2ff88d88127 0x9405c88df0126 0x2392039c0730006 0x2e600080939dc6)) (q (w 0x4771807311c9 0x1a5c4da407391d6 0x23ac05ec76f17ae 0x11ca060c0730002) (w 0x340c2ba8bed062a 0x11943b940c39702 0x3162ca85990eb2 0xbd42db80c311dd))) (q (q (w 0x2f5c1ee81f10ede 0x1a6c00180250146 0x23ac06080730002 0x30e0738ec68183) (w 0x2f5c01d8047000d 0xee3b7869b136a 0x275c2ba81bf1a71 0x7c417a8b810ede)) (q (w 0xf43ce8bec808f 0x11c07780070396 0x2e047878ee30076 0x1dbc4da8bd705ea) (w 0x259434d80c3017a 0x3b8c03980c111de 0x23b400180250002 0x104c04d400391ce)))))) (q (q (q (q (q (w 0xd5c1538212804b 0x36201dc1430f82 0x1c6c21586bd0d82 0x393473486ed07ba) (w 0xb2447780478bde 0x554000868b00e7 0x11a05ec00311c2 0x23bc2f787c5180e)) (q (w 0x182c000868b0592 0xc30288df017a 0x148c29c88e2808f 0x2dac27a8da91f2e) (w 0xd1c46186c50ffa 0x3bcc1f083e701b2 0x3e0c5d282c902aa 0x237c04d88d8817b))) (q (q (w 0x2e941ee8183017a 0x17bc1ce8a5b1dea 0x4345804711c2 0x43400140478006) (w 0x238c43788c28137 0x2e6400f40bd91d2 0x4e405e401f8366 0x1efc72b8df3003e)) (q (w 0x2b5c20087891bb2 0xc3e68b6d0bde 0x11c04d8f0f0f1a 0xe9200fc8df0002) (w 0x1dac4da868b0062 0x186c02688ef11b2 0x3ec3e280c50b3a 0x2f5c4da807507ba)))) (q (q (q (w 0x1dac00185ef003e 0x23ac47680010d16 0x7c0898002803f 0x39e41ca8f368007) (w 0xfc11782b50ffa 0x29a40b3805d14f6 0x564424887f1166 0x3b6c15b81610bae)) (q (w 0x1a6c29786111ada 0x1d5451f8356803f 0x1c6c35e8e6d0ea6 0x3ad43c08a410dda) (w 0x3845448910807f 0x11e73681530eca 0x290401f87051d81 0x23dc48584131d6a))) (q (q (w 0x1c6c51d8a00807f 0x13637687070f5a 0x2eb404186bd008d 0x347c2978183118e) (w 0x1a6c4878f5911e2 0x26e75982f8808f 0x148c02e846b094d 0xf7c0dd8e74817b)) (q (w 0xe2c7938b85062e 0x14bc0238d3f175a 0x1a6c06984d505ea 0x6a407385e6808f) (w 0x39045b2868f148a 0x385465840c185ea 0x2444760804d008e 0xc0698c3311e2))))) (q (q (q (q (w 0x17fc2e98b3f0592 0x3042fb85fd09a6 0x1e9a023c0010d36 0x1d9436f83e51e22) (w 0x25a448787811d82 0x2cfc023896f11f6 0x17dc2fe84d30bfe 0x3a023c0010182)) (q (w 0x134c4e78b91091a 0x6fc2978d2c809b 0x15ec061843117aa 0x3b40c38a4f13ae) (w 0x31e3b782f50c26 0x13626987870099 0x149429589cd1811 0x184c30184310fd2))) (q (q (w 0x30c7fc82f50ede 0xad41f5828a81af 0xbd43b781e91a76 0x1f7c2f5883681e7) (w 0x1dbc30980f30186 0x3ce17a8b811ff2 0x6b476083350cb5 0x30fc474831f11ae)) (q (w 0x38c420085d30dda 0x1f1c46f8a871d6a 0x34c47788e10176 0x3fe000869b0006) (w 0x347a082caab11b1 0x4142e985ff010e 0xb2434e88df0dda 0x45c01f41058002)))) (q (q (q (w 0x45c46f403f9272 0x223437287a68213 0x14740d08ec109a6 0x1d8470989b71192) (w 0xfc242859b0ea6 0x1ea43c085f91476 0x1d8470c403f8832 0xfc4798bdb196a)) (q (w 0x3d6432a88d90212 0xc3c081050146 0x10641b3869b0592 0x90448b403f8002) (w 0xfe07f8419007e 0x4164d98761147d 0xd9c5ec8413196a 0x1e046ca8bbf126e))) (q (q (w 0x3fc01f88ef0146 0x3d7201fc0010006 0x3c269807d01ee 0x6b40748da5031e) (w 0x110c695818e8147 0x28c2fb87ad09a6 0x79c1078ac315b2 0x146c35187050e0e)) (q (w 0x3e40d684851c2a 0x238446b88e3014a 0x34c46f801f024a 0x1a6c001865502aa) (w 0x7e0008c210f1a 0x2862033c78d00cd 0xffa051c9370fae 0x1d643b087c10cda))))))) (q (q (q (q (q (q (w 0x237c08b85990b2a 0x134a074c5ff0b46 0x15d43828377014e 0x1d842ae87c107fe) (w 0x45c70c8b910eb2 0xfcc074848511be 0x19c46c85ff0146 0xc01f878d003e)) (q (w 0x1bb418f401f91ce 0x79c24281ad0cee 0x58c47185af1c92 0x1c9c76080e101ce) (w 0x23a45438e410382 0x238421180bb0f8e 0x35c47788d701a6 0x1a6c0018613018e))) (q (q (w 0x7c7fc82f50ede 0x122c760403f8002 0x84435e86770f4e 0x1a740048bad0dda) (w 0x168c47185d50a5e 0x416487810d36 0x147403740679476 0x230c03384850d46)) (q (w 0x8dc31787651c26 0x11c46b88d911d2 0x40018b3f0182 0x1e0401f801f0662) (w 0x23645df88e0808f 0x11e477803f008e 0x106428b87d713d9 0xd475b40678f1a)))) (q (q (q (w 0x34fc34e822f0a6a 0x19c5f58d3b056a 0x382c2ff8409054a 0x17ac5c088d90186) (w 0xbd434d803f008e 0x239c000801f1ff2 0x76c4f58b00803f 0x184c55c83e503d2)) (q (w 0x23b201fc76f05ea 0x38a438d401f803e 0xb52023c2c91e4e 0xf7402388e115ae) (w 0x3a747348e610dda 0xc3e28781107e 0x23bc000869b003e 0x14e405e88e2808f))) (q (q (w 0x26c3fe84f51f2e 0x405406c88c3068e 0x3bcc7c183e707c2 0x296c4058e8f174a) (w 0xe7416481550d36 0x11c000801f0bde 0x29640ef812880cf 0x117c33f8e570e0e)) (q (w 0x10043ac8dd90f7e 0x237c47087cd15ae 0x11c00f85ef0006 0x402380f300ce) (w 0x45c3ad810480cf 0xf7446f88d9196a 0x17bc20c83671dea 0x2d3c49b406f8002))))) (q (q (q (q (w 0x2362051c217120e 0x28c47087cd1432 0x7c001804700de 0xa92001c0670002) (w 0x55c70587e50152 0x3bd440580e707be 0x2e04164839d0636 0x1a6c00182f5008e)) (q (w 0x2d3c46c40478002 0xcc410b804711c2 0x7c00080670006 0x1a8c283400391da) (w 0xc05c401f8c5e 0x16dc7aa400391da 0x1a6c5e081f10ee6 0x1ecc1ee8b3a808f))) (q (q (w 0x2362033c1f10676 0x1c6c1378bbb07ce 0xf741b587c10dda 0xb240438ba50856) (w 0x11c475406f8d36 0x3af43768aab11be 0x43c0869b0592 0xc3c0806f11c6)) (q (w 0x349c1d840478002 0x1bb438d826f0da2 0x10ac1ee836b0f82 0x28e1648ba517aa) (w 0xf3c1e881b91789 0x53c1b288eb11be 0x29e3b3841900d2 0x23ac46b8c9b0469)))) (q (q (q (w 0x28c1ee87c10dda 0x1bc02380a70856 0x434d8e130592 0x23aa023c7810006) (w 0x325c129863d178a 0xa144068e750192 0x1af43d386f30e1a 0xf743e086ed0e36)) (q (w 0x10ac27c838b071e 0x2f543088ba502ca 0x11c09b81931a1a 0x1e04000869b0592) (w 0x11e47380030ece 0x17fc043860d11cd 0x11e47780470ba6 0x3c72037c071086d))) (q (q (w 0x322023c003008e 0x10ac1ee836b07ce 0x8ac6a582308147 0x23a446b863d01ca) (w 0x134c00d88e3003e 0x26a42d28c970b4e 0x1e9c760860d0146 0x1bb4382871b0d7a)) (q (w 0x1844520852f0a4a 0x2f54215838b07ba 0x1064023857d174a 0x434d8e130592) (w 0x7e3c080030ece 0x168c104851d09a5 0x2e8419785d5001e 0xd943d48a310bf2)))))) (q (q (q (q (q (w 0x1a4043814f010a 0xc0008419003e 0x7e0018f1d008e 0x17fc78e80870c19) (w 0x239c001801f0ba6 0xf9c3fe401f91de 0x1a1c2d34047973e 0x26a4129828f0456)) (q (w 0x2aec3c88095008e 0x1ef43a7875b0eee 0xf742e984f90a5e 0x10ac30686110716) (w 0x15f46668f25174a 0x11e34d8c170592 0xd1a042ced70ae9 0x2f0437880151062))) (q (q (w 0x3ccc164872f178a 0x237c47580958d36 0x1a40e28c1713da 0x1e3420c87d7008e) (w 0x28e0018001003e 0x28c053c5ff010d 0xc20c87d7008e 0x28e00f878d0002)) (q (w 0x1da40f08a2d02f9 0x236400888e9173e 0xc04644898500a2 0x149429788df02da) (w 0x2daa008c6110a56 0x2aec63086810ef6 0xf475b40a9945a 0x1ecc0cf8bc10196)))) (q (q (q (w 0x2a466587110e2e 0x16dc2ba857318ba 0x14ac297869b03e2 0x13e4475803d8a6a) (w 0x2384008860d0c22 0x61c66f88d68023 0x261402888d911d2 0x237c0b683011912)) (q (w 0x1540458b4880a3 0x279408a806b012e 0x35245fc806f001e 0x28c42a781271732) (w 0x14400840558782 0xc00f80a311c2 0x57c19d406b8002 0xf2037c60902c2))) (q (q (w 0x19745ef403d8a4a 0x101c6818e59027a 0xf4047806f11b2 0x23ac0f885b70aea) (w 0x2384035876f0d36 0x7c00180010022 0x1c4457c40118146 0xf63b58a850aea)) (q (w 0x2a44038a0d0ae5 0x52408f80df1736 0x20c01e80e118ba 0x61c0f888d70782) (w 0x135446c812500a2 0x1824292869b0306 0x183447088eb1ada 0x442e985ff1d1a))))) (q (q (q (q (w 0x7c00080030146 0x1f5c02388e08023 0xb4031403d8f1a 0x4401e88df02da) (w 0x11e0008003003e 0x2a142bd87171a15 0x3eba031c69b0a5e 0x84462e803300ca)) (q (w 0x385428d870703ce 0x1e5c1d6406b8c66 0x1b3c0de877b0c26 0x16b40e18abb0f32) (w 0x18c03588e90d7e 0x331c41387f510aa 0x183427c83310bae 0x184429788e30a6a))) (q (q (w 0x35d2035c69b0ede 0x1afc474862f0ed2 0x325c66584490d7a 0x14ac471806b1352) (w 0x183430884f90a5e 0xf420c857d008e 0x4001801f0022 0xcec01a8ed6807b)) (q (w 0x7a42d38c5d045e 0x141437b86c51352 0xb246d48bad0c12 0x15d42b08062808f) (w 0x40c76b40638a4a 0x11c0318fdb161e 0x63460b89ed1e66 0x1a6c2be82c90326)))) (q (q (q (w 0x2b7466540478ede 0x2b7438c406b992e 0x1ac4d4850505a2 0x1c2c02888e080d7) (w 0x146001801f007a 0x1e3420c87d7008d 0xbec3fe86ce808f 0x17740af8e89067e)) (q (w 0x182403781610bae 0x2e2c447406f8ede 0x317410880331e16 0x385435181e70e0e) (w 0x3032019c3310a36 0x27343cc81bd0ef6 0x23a435f85ad1576 0x14ac03188e30066))) (q (q (w 0x1bc28f852f0a4a 0x1a6c0aa8187024a 0x17540f0806a80df 0x15f424a8edb0b46) (w 0x1da431780010d36 0xc7c5de821080d7 0x146c70a86ed0e0e 0x101c0c1806b11c6)) (q (w 0x11c470806f11b2 0x182402883310caa 0x1a6c0018011007a 0x2f7a035c01f0002) (w 0x6f43bd82b5027a 0x2aec65b8a850f32 0x1ac47486bf0b5a 0xf402880470d36)))))))) (q (q (w 0xc00f80110caa 0x1afc160406b8002 0xcc02a88e911ae 0x18c47188c301c2) (w 0x14bc292852b0a6a 0x2364203806b0a3e 0x238434d818300de 0x400f8655008e)) (w 0xc008803d00a2 0x67 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,1966133),(3,212944729368084356829397696516),(6,14905261979621514354720),(8,8855473106454611632225),(12,1139544862318403799),(15,1080987070300651633),(18,594280740282933116392103469097),(19,544759510679549850211432243333),(20,13423386765),(21,72846562322402519974977681),(22,127008962437172),(23,1013430327111311517),(24,1843287),(25,8855446083757335781473),(27,1139543212379906248),(29,5071171920433714529451068477325353),(31,2398324456701556940804),(32,1139537714418999348),(34,1035928523971657761),(37,66497856775238580838645812),(38,4685786330319831683383853935935620),(40,8855446079902199849014),(41,132506655170695),(43,428375616455404435738861903924),(45,76473450389653256993685661),(51,75566054548714040246738966),(52,100609676443681),(54,8855464077259084210228),(55,314456632572914864078392282639994343137311),(57,557138003270955045798145433641),(58,5192846568896387041691254921797673),(59,4612190461171763421204),(60,8892375605649576919233),(61,852055),(66,3025500230663696072708),(67,123155906043937),(68,1753192),(70,1085498366509416500),(72,9335065929423040995380),(73,14362222633),(74,20771581038278122527939014569650192425),(76,369339704564416521),(77,119988101444756862706696196),(78,1139543211977138364),(79,9335137987018555400349),(80,549710364179103051597653123124),(82,12819292285),(83,1008928926506426401),(85,122602056310813),(86,1139543212849553460),(88,8855450571411964747933),(89,1044962122244219081),(90,1085494518218719284),(91,1085495069049102551),(97,434195),(98,549710667369743580851375366185),(102,4501537032622733172755),(103,309516445619334241273044697129),(104,686641071869880262852758731574195205567320583862489497604),(106,837771247731761301),(108,86871888109601),(109,33853944789815585354924076),(110,125352715100233),(113,2393601663235494875751217205944349),(122,86321663090740),(131,391843407506776071),(137,1843414),(145,9335151512112833814711),(150,72846304054482387015270464),(151,819740902477447221),(152,8892033273246306009116),(153,9261305974725362942087),(154,995397782834733202),(160,711654509541597217),(162,37783101295548810526122013),(166,1013416031312281672),(173,16846012620),(176,53331683172383),(180,16845348924),(182,106115287662644),(184,1139543211641413805),(185,76473413563732299668332726),(186,869295340913229876),(187,292668924187005365102679714815279003811884),(188,4868347825304482530772769907662983),(189,72846082634989110594904117),(190,9002812838872275779636),(202,1134960436773822496),(205,68723503702052),(206,9003096605238333579460),(226,15436529783),(238,125905692565556),(240,125905155432500),(241,2072663),(242,1026915284114505769),(245,1139543211977187543),(249,1085491219684466812),(250,9445732870972123357236),(251,1139543211305787549),(253,468414498118631429),(254,10847144912193109417993),(257,2361467000100808409132),(264,819750800901324841),(267,101717039816745),(281,5192861427202752120540076098773044),(283,1126026915335233695),(285,633901169101698146527235145905),(296,1085485718233382966),(297,2324550991755692310558),(303,8892042280445560750110),(305,1044903839738110005),(310,132506655170726),(313,61578758774856),(317,1040450275608486089),(328,1085489568939425844),(332,139103321989175),(333,1153045214095024288),(338,30240126844950),(340,596755108945871358279897497652),(342,8449626711987856973876),(347,53331616145439),(351,1085489560282382388),(353,1015895),(359,1085489568268910644),(371,8187994189),(374,118210453012510),(376,1153034767996272799),(383,72846562344937014544482356),(384,12282388532),(393,8486515689937706418228),(397,562985691240636436),(398,1753212),(401,4888630234908134201198367970033705),(402,8449455563653923258420),(403,9002857885867223318580),(404,9002857885867223187508),(405,9002839868169239298100),(406,9002857882567748780084),(409,77380144799411771899355281),(412,1085491219683835965),(413,34088551759894),(418,1824011180298207263),(419,309519165960714308170534993964),(420,76473450213997476484194449),(422,1085491219684319404),(432,1819489987679658030),(433,36876111719873469288611909),(434,105565532897321),(436,8707908163811157508148),(438,73751042821099125910700084),(439,83818490218491243023856135620567292389526567418904580),(441,1044961016020475957),(442,3320765254175459262470),(443,10469416981),(445,70126147029240944149037108),(446,8892294468828205129781),(448,1139543211977138240),(450,596755109204229363600818880564),(451,4888617853694352581943778618884253),(452,1771072099552969424901),(459,68726255222829),(468,16912711733),(474,114905475432480),(476,103915527053364),(479,106115557072948),(480,106115556941876),(481,1031444175261311109),(485,103915459944500),(486,1085491219684466845),(490,42540427918930083476953660538511147060),(491,1099002567986733108),(493,77380587534780337327210526),(503,1432179870104207390),(505,106115690315806),(506,20605305822063862181305002000046735396),(508,16980123700),(513,9445818456959444680894),(516,34088551882790),(517,5132019151058906414982849441996841),(557,68010047270111171421732997),(563,1153058959735447742),(566,29140413980717),(567,45084875849733),(569,35667148849124362691092516),(577,563012082606809117),(583,1085494519158644788),(597,9002857885867223064628),(611,132506655138011),(615,132505044263071),(631,77380144848955216427032752),(635,454906997973221384),(638,436900846203305999),(639,531472590289100822),(641,77379443278135985015545897),(644,9445818463005751959728),(667,77380587606848378873569437),(669,77380144799411770893017245),(685,1013428127752904905),(690,57181383237668),(696,463926292526833705),(703,53332152950815),(711,5192853989889966067631084611747868),(715,9482639882014462361750),(723,6376087572),(730,328789163828887559),(731,67103315556994605969236006),(736,17281444704722641977908873823422398468),(744,77380550627777544346738844),(751,117659958771766),(757,8389091381),(768,8892402627247341117606),(777,4353679326865501970439),(778,12953026612),(784,9445746397715736666272),(785,76473413563732299667996829),(787,9445818439364641030196),(803,1080992019110232105),(818,4353900032386247565359),(820,73752924114242076028510225),(823,633898146418155672336887890094),(831,1040455223410835657),(832,463926289976598566),(839,6778429445),(840,4612194985665198825513),(843,53330542059543),(850,15905824819),(854,9003096601389707141321),(856,860287595594170409),(859,1049465172316979241),(860,563007134804549685),(868,8389435469),(871,8389492787),(873,76473450344616702910054428),(893,1139544862318452929),(901,35737752207393),(910,562985691106377760),(915,468429891483115561),(916,68726725025845),(917,5192893615155299776852430391975977),(919,35667370430758767011749929),(925,554003234286264358),(926,37782916787566331808022558),(942,77380034118947329306837142),(947,16980549684),(948,16443547700),(965,5192853996536622753972904786321449),(975,1153060609002676276),(977,127005874749492),(981,62568700305553945506390068),(986,9445746394417134690464),(1000,55530236583977),(1002,139102583488540),(1004,213856219611140),(1006,216055242866692),(1008,3557064724),(1009,213858904293420),(1010,222652312633348),(1015,468429891147636781),(1024,3252501),(1027,3350805),(1029,4026966021),(1030,3320765255823988736044),(1031,4612217502561206722598),(1033,3318043),(1037,3318049),(1040,3252517),(1043,3350821),(1045,1085494519158989007),(1046,3285287),(1048,309519165997400627436425879556),(1049,216057927548972),(1050,77380144799411770892738717),(1051,217707194990636),(1052,1153054010187808927),(1053,222105241501740),(1054,224854020571180),(1060,222657145061452),(1062,1153048513099579564),(1064,307028474880452645345974018076),(1065,633901773675225362940823044252),(1067,3187007),(1072,896281203341713490),(1075,3219781),(1076,3252549),(1079,1031386441974095889),(1082,3285319),(1089,2361467001749404704798),(1090,117659958837302),(1092,33853944789819433645621292),(1093,3318097),(1094,8191196629828961018006),(1096,126458938441830),(1098,3318111),(1099,3837377668281373466665),(1103,1134992876326363189),(1104,125357748199465),(1105,72846230253995843654844549),(1115,463909248217456662),(1122,1085494518890438832),(1128,4564091872093495685051750840246422),(1168,712772),(1171,14942299601101434486815),(1172,1130504672546816052),(1173,950360687451996212),(1174,3837359656632179826705),(1178,57730561705539746627043349),(1218,968380035038740532),(1219,8389492804),(1220,12953575596),(1223,140753462083795),(1224,77379554359468629777588276),(1230,712724),(1232,626470203914094998882981716151),(1233,292764215100563473),(1235,72844791187259170231672977),(1236,3505286745255513260062),(1240,12819202207),(1242,4353895502397200211990),(1247,76171218997757654090457127),(1251,68010268680581851062206621),(1252,72846488364282292471103628),(1256,9445746381770670088244),(1257,1085489568940482612),(1259,30240126828564),(1262,140753931976926),(1267,454899300049428509),(1268,240189082930335859501653393439),(1271,15301681193),(1273,105015844151461),(1275,9445872508949925167261),(1278,12819292332),(1279,125352715100269),(1283,77380144857950869467300013),(1284,4563820564),(1285,123315045791168742289932332),(1287,1085494519158808759),(1294,140754468847838),(1295,109960826789897),(1296,3320765255821304053764),(1297,454892702644117542),(1299,139100905914420),(1301,32989040255012),(1302,30226466255621554296102916),(1304,968361341596360756),(1307,531458844581601318),(1308,139104396025920),(1313,3837377660034230853670),(1315,77380144857960215316136109),(1318,1026930679088717888),(1319,55528894308381),(1320,9445602264932789231649),(1321,1085495069048840375),(1322,348489191548199489154535333897286492471469),(1324,16845750444),(1327,6778667081),(1329,77380144857958566250020989),(1333,16845873277),(1334,554007629043908630),(1337,68727664648261),(1346,8389492756),(1349,8389287996),(1350,8389165116),(1354,37386952409108),(1358,130856582103199),(1359,14966071328),(1367,563005482785480745),(1368,68723503702036),(1370,1751935993403334700),(1371,32989040255005),(1374,436884902009708561),(1379,653661659850430338636724617220),(1383,8523413684433733386406),(1384,468412297619251205),(1385,1040455223679312073),(1387,1126023616330735799),(1389,72846562326921515114274992),(1402,35665599322618872151064580),(1405,508946894631018513),(1408,35665710034617308832768041),(1410,557140121105158536195325821085),(1412,12953575478),(1414,9335137986467725099094),(1416,126457259827241),(1417,139104396026044),(1418,6308945942),(1424,1013428677844189334),(1425,67294276837966923028887300281303449604),(1428,1130533264211607716),(1432,68010010358585532997468212),(1433,1139543211775549492),(1435,8523260553794293334068),(1436,1013428677844287638),(1438,37781182613461273590161429),(1439,35737819324445),(1440,56631627399206),(1441,131951059410985),(1443,132507124637873),(1446,131954818285649),(1448,9003096602489420095684),(1452,9297978754048064987190),(1453,1153054010657718444),(1454,9298194926832661831741),(1458,454896551404675113),(1460,1044962122512392367),(1464,13429734148748914032660),(1469,3837386676580274069545),(1470,33853944789817235360546820),(1471,508966136420106257),(1472,562979093835259945),(1474,454896551270432809),(1475,8892199941622662946973),(1476,563009334029361188),(1481,31131979875570177766735876),(1483,752158315597078564),(1484,106115355779217),(1486,463926292258414633),(1487,53332421115935),(1488,783720903834050612),(1490,508942496047636512),(1491,47832447107091),(1492,1139543211305590836),(1498,1153060607257723039),(1499,33853944663714794848952324),(1503,139102650900639),(1504,463901001410486280),(1506,4169428067157797052452),(1512,463926291855745065),(1513,139104395567156),(1515,463904850171043881),(1519,19345063877848428137775132),(1520,468430989786751023),(1521,1085489568940286109),(1525,2361467000100271521822),(1526,2361467001749538963486),(1527,8389099579),(1528,8389091357),(1529,139104395731133),(1534,463926290647785513),(1535,33852284393686771224117264),(1536,2089249138005804045390101610545156),(1537,4612190461172098981941),(1538,139104396099806),(1541,139104395968702),(1543,3689691127350883926025),(1544,19608222563471558847637949383906213892),(1545,8389009453),(1546,68726456885325),(1547,8389140539),(1551,120411020517526),(1552,8389042205),(1553,1135039613288546406),(1555,139104396026081),(1559,1153060607257665695),(1560,77379185420047264759857182),(1561,1135029716073283614),(1565,101554381038103767474765840),(1567,53332622434333),(1571,141295566585920),(1572,1085494518689046718),(1574,1085494518957662409),(1576,1135012121739755550),(1577,1004420926617862174),(1578,1139543211305844895),(1581,562985691508899871),(1583,76171551048213166906933438),(1584,60480052568102),(1585,8892199942722308931744),(1586,25087350827038277195972612),(1587,57181383303245),(1588,77379554490089513793355921),(1592,999917878961954963),(1593,1139543211641372724),(1594,8389271629),(1596,33853944789827131569438764),(1602,1819489987478298665),(1603,1130527215958171846),(1605,4219251282054889266484086431613062),(1606,8892371097102147199126),(1607,8265141262350749859990),(1608,130857119236286),(1609,86321663098932),(1611,745540),(1613,495452590638030889),(1614,132506050896044),(1615,9445818460256838688944),(1616,1085494517548261569),(1620,1035888394213187625),(1622,15435898921),(1623,68727664549917),(1624,1004420927825969182),(1625,1026943325016195102),(1629,59930162012180),(1637,8389492827),(1640,1035948325315731656),(1642,9445858997602965242062),(1645,8191327264457543311495),(1648,1139543212379529268),(1649,1139543212245098548),(1656,8892127868083760144436),(1658,76471273209926263048142876),(1665,67102393314367063764467750),(1666,563017030878896181),(1670,53332622712861),(1675,132506654875825),(1676,140753462059223),(1686,30225949719762040749342724),(1688,77380144857964063808282807),(1690,118478862856832460708495401),(1698,9445732866023918813356),(1704,73753367358584481774158025),(1705,9261364535817794076873),(1708,68723839180832),(1709,132506252337342),(1713,37781809897339221321302060),(1716,1153058959735447774),(1721,1153052361591603359),(1724,68176163799068),(1726,53332622712863),(1728,1010196855121254346185310306348),(1730,9445746394416664535185),(1732,436884902143983647),(1733,436884901674221599),(1735,1787976884513071108),(1737,67624126308374),(1741,73752924452052735045443636),(1742,633894519419322388764960268340),(1748,4169459613797343305769),(1749,680108419080183858),(1750,68726255263797),(1752,2597141),(1754,436884902144081949),(1759,139104396026076),(1760,292768064196567069),(1763,562985690770702365),(1775,68727060865097),(1778,1013428127752855750),(1779,123709689569481),(1784,68723503636517),(1790,72846562344937562689806512),(1792,1103503968993730758),(1795,1085494519158989001),(1797,17531453724441157293981700),(1799,139104396042430),(1800,15089760920264280948740),(1807,8781650096413811916950),(1811,13429734148748914237484),(1820,1139543210634780829),(1823,126459138875433),(1824,454893802491289620),(1835,118209782145156),(1836,531458295094239270),(1844,139103322169534),(1847,37782252628212986369548334),(1848,999917878962077875),(1849,68727664689229),(1853,14315123789751604518916),(1859,77380144799411770892746909),(1860,508963937866604583),(1861,122609976590540),(1863,562985691710398512),(1864,68727664549933),(1865,688330328327469298499432202258),(1870,139104194666711),(1875,35667149065323534828773383),(1881,218256615055366),(1883,2656412220204165152772),(1888,139103053660317),(1891,163859),(1896,53332152868895),(1897,8389099540),(1901,68727060668489),(1930,68727060406301),(1931,68723436593188),(1933,6778740809),(1934,8322023476),(1935,468429893160738821),(1936,101553901355192311743774736),(1938,68725986926624),(1939,508942496182009897),(1940,3800322043399268196374),(1943,563012082741321801),(1945,563012080190865453),(1957,4353900032388126728239),(1960,1085485720649588893),(1964,4362510365),(1965,1126032413497737409),(1973,139104395911375),(1974,88255274550017976772689957),(1975,14499388562457818710020),(1985,8389353532),(1988,68010047315145517354434694),(1995,123709890871453),(2029,468400752277233669),(2040,132506655170758),(2044,30240126869509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c028806f11b1 0xcc2e985ff0c1a 0x7c00080030022 0x3c9c1c880948023) (w 0x44473401f8ed6 0xfa41f588368023 0xe0c3e0403395ea 0x3e5c09a87050f12)) (q (w 0x242f7804b0292 0x1194643403d80fa 0x17bc45b8067008f 0xf947998af48097) (w 0x3ec02540518ede 0xda2025c5ef018a 0x79c35e822b0372 0xd5c1c583a102ee))) (q (q (w 0x3b6c474842d18b6 0x3cbc1808069014a 0x1a6c47588df11c6 0x1da46cd40558592) (w 0x23a407a838b00c7 0xc040348e57085a 0x237c47180551e5e 0x191c16488ef11d6)) (q (w 0x42ce88e100ab 0x19e00180110c46 0x19c035c31311bd 0x134a033c0030022) (w 0x23843e686210f6a 0x40018cd100aa 0x19c00886230bde 0x1e1c5828de480df)))) (q (q (q (w 0x234203ec5ef0eb2 0x23a2041c5ef183e 0xe2c376869100c6 0x395c2168c930f82) (w 0xc040348cdb014a 0x18e2f782c911be 0x1f4477808311c2 0x19c037829b0f9a)) (q (w 0x4400080030c46 0xe841f3834680cf 0x2e942158c5b0d7e 0x237c016806911d2) (w 0x5b4058406f8592 0x122c3ae407d91be 0x2132045c5ef0e0a 0x1f4470408f9312))) (q (q (w 0x434d88ef00de 0xc00880670082 0x2b4c13d84d280cf 0x3c7203ec59d138e) (w 0xc000869b00e6 0x371a039c1550022 0x238446b80690592 0xc03988df012b)) (q (w 0x44001806b0002 0x254477406b80ce 0xb406e407391be 0x10446f88ef11c6) (w 0xc008806b012b 0xcb41c5842c812f 0x10c00780230042 0xb2406c84e70976))))) (q (q (q (q (w 0x379c26988e10c3e 0x39c45908e010ad6 0x19fc569827b0f9a 0x25c2ce829b090a) (w 0xc0aa806700d6 0x19e00885ef0002 0x3c1bd87ab0785 0x9446c406b9926)) (q (w 0x237c00885ef0002 0x4404a802580ce 0x45c46c40958006 0x84011832b06ca) (w 0x139c25d8043001e 0x15ac6f384d30c3e 0x1f347388b211c02 0x121433f8ad304f6))) (q (q (w 0x9404a859d0536 0x17bc001800100ce 0x7c47540258022 0x230a033c3e511de) (w 0x1da433487891732 0xf7447487bd0886 0x23bc471878b1e5e 0x1a6c3b785ef11d6)) (q (w 0xf0404ac7cd0002 0xc03388e1012f 0x443118001004a 0xf740bc806a80cf) (w 0x7c0178a310372 0x238c470806d178a 0xc47588d911de 0x19c32380110c46)))) (q (q (q (w 0x4012833106ca 0x188c0128003012e 0x3ca4470401f8022 0x1eac269406791d6) (w 0x2f140178b310372 0x19c47588d911c2 0x20c3e680fb06ca 0x7c2ce829b138e)) (q (w 0x9419885ef0006 0x25200fc0010022 0xf743c5406783ea 0x51447787c51cd2) (w 0x1dbc47588d711c2 0x19c78e406b8d36 0x1f3414c84190bde 0x94001800100d6))) (q (q (w 0x29b2033c01f0022 0x7c40628caf01f6 0x23ac46b88e111de 0x167414d81730f9a) (w 0xcc42f7801f00ce 0x4434d80250ede 0x264118401f8002 0x1bb40dc80e11b52)) (q (w 0x15743e083270652 0x19e16487590ec2 0x19da035cc930649 0xc9c3d781b9172e) (w 0x19e164876100ce 0x18645678081017d 0x164c024804f0086 0x17bc03383d70b2e)))))) (q (q (q (q (q (w 0x31a40264049891a 0x1362f7808b1f2e 0x1443a58fdb08dd 0x12402680fb067e) (w 0x3c9c1c5806b0012 0x1a6c012876f07ca 0x18bc00082c90022 0x13e0018769003e)) (q (w 0x1da4317804900d5 0x4cc0f0800e8093 0xee405082371252 0x132028ca310796) (w 0x1ac0248009022a 0x230c02788d900a2 0x238403687690cd2 0x181400188e31af2))) (q (q (w 0x7c008869b0bde 0x941988365026e 0x21bc4ff40098002 0xf2024c2cb16fe) (w 0x2822005c00b01ea 0x2bd419f80e108a2 0x2c02680fb00ae 0x26441ee840704ba)) (q (w 0x238c6bc80491186 0x1f3409b876f0c0a 0x243e6808f0782 0x7c00080250bde) (w 0x17bc03e80030022 0x1702004c01f0022 0x3b4c1f180e501d6 0x2fc416483a31e4e)))) (q (q (q (w 0x1d8a005c69b1e2a 0x157435e84491652 0x3542ba8a850af6 0x17c0fd403d81c2) (w 0x166c07e8e0b08ca 0xbcc3b0833f067a 0x77401e832c809b 0xf612b862f0ed2)) (q (w 0xf41798dab0099 0x101c46c8ddf11d2 0x7d44e8899107ba 0x2c47087cd011e) (w 0x1245f88f151186 0x17bc47188d711de 0x434d876f0662 0x4400f80250082))) (q (q (w 0x24aa004c0090006 0x10c00780210046 0xd9430f84e70976 0x16642b58de709a6) (w 0x19fc569827b0f9a 0x242ce829b090a 0x40128331003e 0x2600885ef0006)) (q (w 0x23641f2806f00a9 0x23bc1d188d7034a 0x2e9421583dd1cd2 0x1a6c0c188e10592) (w 0x400880090006 0x3a2400e88308017 0x8bc1188afb0e42 0x2d0c4618b4d17e2))))) (q (q (q (q (w 0x287c471861511ae 0xc00581b10366 0x2400080110d36 0x2c843ac803a8017) (w 0x9a00fc5ef1672 0x1e24196855b1f2e 0x18c3a787590f0e 0xb24216838b003e)) (q (w 0x4dc6bc80a50602 0x336c0078c930c0a 0x17bc2ce88df18e2 0x1c1c011836c803f) (w 0x1d6426987c108b6 0x19fc569827b1c02 0x324c007801f090a 0xc0466d80a518e2))) (q (q (w 0x236446189a311be 0x4dc0d281af1af2 0x17bc30280010006 0x2c2ce80090306) (w 0x2684048401f8022 0x4008800300e6 0x237c470801f0016 0x23bc24188e88043)) (q (w 0x237c0108041005a 0x7c46b80110006 0x1040b9402191c2 0xcc421683a311de) (w 0xb2400f88d70042 0x4008800311c2 0x7e00580090306 0x35143a783bf0955)))) (q (q (q (w 0x5b41808ad7130a 0x863e685ef11be 0x23ac66a80470a05 0x1a8c11940238bde) (w 0x1214059808f1f12 0x174401083310046 0x434d800307f2 0x1f34005859d0bde)) (q (w 0x2400f81ab0362 0x12a001c8ed0022 0x24a004c68b0b3a 0x1d32001c0010006) (w 0x23b2005c2fd0ac6 0x2b4454a40038006 0x23ba008c1bf01de 0x383c4af401f961a))) (q (q (w 0x434f80031622 0x38fc70789748043 0x8e00086950006 0x235a012cc0b0005) (w 0x239c4778c0b0156 0xf7400188e504a2 0x7dc47840278586 0x1f0c6058bb518a6)) (q (w 0xf647288ef0077 0xe6c47381930859 0xb0c1ee8003007a 0x214c6394041804e) (w 0x1d9c012842d0716 0x23bc0c981370f86 0xb0c00188e7007a 0x961ee80270082))))))) (q (q (q (q (q (q (w 0x134c4708e3911ad 0x3dac2e985f7187e 0xb0c00188e51816 0x25e2013c8e711de) (w 0x840118e071472 0x10600180010d16 0x10e1ee8025004d 0x2efc01d8a4f1221)) (q (w 0xee00180011472 0x30cc48b8be30751 0x3c740218c310076 0xb0c01288e5188e) (w 0x961ee80030e1e 0x94473818d0e39 0xa3c2da87d88077 0x389c5be8253114a))) (q (q (w 0x36b460b87290376 0x39c54585730336 0x10e1ce8ab101de 0x10a023ce07127d) (w 0x401d80030e1e 0x2e7c493403b804a 0xe8441d8f251afa 0x2502021c18d085a)) (q (w 0x32b2023c939008e 0x4024c6950f46 0x1a7c34a80470097 0xf9c021404d8d16) (w 0xe841cb404387c2 0x542508bb6809f 0x8ac1178c971996 0x94c27c828f1352)))) (q (q (q (w 0x18446ac8f250c1a 0x1c3c60b88df00d2 0x10c2be80010006 0xc02680250076) (w 0x3542026c03b0002 0x18bc3b48a9d0902 0x24e449f86f91fe2 0x1a2c34f86951282)) (q (w 0xc0008885120e 0x144024808880a3 0x941ee804d0086 0xee473803b0002) (w 0x1d040dd8f4b0405 0x110a021c7950336 0x12668b846714d6 0x8ac3a383150ae9))) (q (q (w 0xe9c1018b931e96 0x1dac00885eb0086 0xadc63c40438186 0x66c26d81bb16fa) (w 0x202c5468f830f32 0xadc2da8374809b 0x15d42bd8b7d0ac2 0x8ac0df8315150a)) (q (w 0xe9c1ca8203051e 0x80a02ac0c3009a 0x2abc78b828f074e 0x15602a81c11486) (w 0x294c4a68e07128d 0x1a5402fc8eb00af 0x15433c868b0d3e 0xc387800111be))))) (q (q (q (q (w 0x174c0c1860c80ab 0xc3e589d30c4e 0x19e46f88e100c7 0x2f8c479405580aa) (w 0x1ae49b890718a6 0x23845078cb31891 0xa3c0fe406d80d6 0x1be0e08a430462)) (q (w 0x10c037806d11d5 0x217441683dd0006 0x308401d805507de 0x23fa021c0250002) (w 0x15c489894f1ea2 0x19e4345869f0d2a 0x4610806b0086 0x9401d80550006))) (q (q (w 0x1832021c03b00ce 0x1562ed8b1502ba 0x1b60ba8b37129d 0x16418a88830451) (w 0x1d140cb87991702 0x115c1738f2509b6 0x267449080ef1d66 0x1ec34a869f1842)) (q (w 0x1bc036805080df 0x217c42d88671036 0x1a5402a83ef10b2 0x239403d868b0d3e) (w 0xc38780010086 0x239c01d802507ba 0x6ec0618006804b 0x26d40f880350456)))) (q (q (q (w 0xee7fc876f1782 0x10e4bc8c551225 0x10c02ace0f11dd 0xf7400180010076) (w 0x1b62be802507ca 0x10a037c0e71c15 0x1a2c01080231c0e 0x3a2a039c0030002)) (q (w 0x1f0c6058f6b0f3e 0x1b4041c8ef00fb 0xf941ee800300e6 0x2e0406d406d804a) (w 0xbd46d68729151a 0x2ad473d4073873a 0x22c1d08df08117 0x2f040f8822b002a))) (q (q (w 0x2a347138798811f 0x18346c086108123 0x2294048841d1e4a 0xf8c1ef8ab5107a) (w 0x317c1368cb28127 0x9ac11581e711d6 0xe8474887990eee 0x10641ee808f0126)) (q (w 0x1b4039878d07ca 0x1c3c01283df07c6 0xdba047c0010006 0x18ac5a086811e3e) (w 0x2560f88c9b173a 0x3c41188005158d 0x1e647ed81930c7a 0x1fb4769842d151a)))))) (q (q (q (q (q (w 0x2c07840058ffe 0x1de42d3863515a2 0x13e4406873d192e 0xe8c20e860d0c22) (w 0xf9455a87ff000a 0x305406783e307be 0x23c02780058ede 0xf8c03680730afa)) (q (w 0xc387802507be 0x1804658400b8002 0x79c47586f918be 0x201c07880cb0682) (w 0x6c26d845710da 0x1e640c987450eee 0x35647488ed3151a 0x1a7c34a80930742))) (q (q (w 0x1e34039800b0d16 0xf74001870f00da 0xf9420c876f0002 0x2e01283e307be) (w 0x22a01dc68b0075 0xf8c1ef88331a6a 0x64c67188f8809f 0x99c340842d12c6)) (q (w 0x8ac00a803b009e 0x23bc3458bc103e2 0xc38782c3003e 0x2c012800107ba) (w 0x1cc00280928077 0x1603d83df07c6 0x8ac5d081e7134d 0x233c13588f919e2)))) (q (q (q (w 0x356455e87990326 0x2434002825d0742 0x2c1f283dd00f6 0xf7c1f1803b00e6) (w 0x4001870f004a 0x25941368962800b 0x32c1a084ff03ce 0x115c436880701e2)) (q (w 0x1d0c00d84db145a 0x3e0c3cc81930e8a 0x35647488ed3151a 0x1a7c34a80930742) (w 0xec03980050d16 0x1c3c1ef83e30016 0x943b780010006 0x184c04d8836800b))) (q (q (w 0x2e17a83eb07d2 0x311c7a88bb512a5 0x2c098825f0e1e 0x47fc876f156e) (w 0xc16188e507ba 0x3b476387e48017 0xfac30988511076 0xdac17a8ff90ede)) (q (w 0x2ed417689528077 0x4005803b04be 0x1c3c16188e5188e 0x1ba005c3dd0006) (w 0x2d947208a4306d6 0xb0c47280410016 0x947fc83dd000a 0x26fc4ba403b8002))))) (q (q (q (q (w 0x311c000813113ee 0x3ada027c0030e1e 0x1fbc227860d0316 0x1f9442f83f1009e) (w 0x3b41c581ef09a6 0x174c2fe85f701ce 0x275c515822b0462 0x93c12681bb16b6)) (q (w 0x47fc803b04ba 0x23940208c47004a 0x14001870f0586 0xb0c472808307ba) (w 0x1a01dc3dd0006 0x30c7fc8007806a 0x1da020c2f51702 0x8a434f8c03062a))) (q (q (w 0x382c1528041045e 0xbd42f580c31702 0x3db423940419ff2 0x22ac5be87e3104e) (w 0x3f6c3a2877b114a 0x2a3404887991516 0x13e3b78ed30f2a 0x61c2b9834508ad)) (q (w 0x2f7c6328c7510ca 0x1a5c0b087e31076 0x2a12036c36b07d6 0x164790406f96e2) (w 0x4f43ec8b231e4a 0x213c1d6806f01ca 0x209c410888b1156 0x8bc0e6881d104a)))) (q (q (q (w 0xdac03688830456 0x3f6c2bd404f809e 0x149c032406d95a2 0x358c0f781610fda) (w 0x8ac1188beb0fc6 0x1dec227863d08e6 0x1e5454687990e8a 0x1963b78c1500da)) (q (w 0x61c5cf89e90c19 0x1de1b583eb17be 0xd02047ccbb1509 0x3c2049c2fd0196) (w 0x325a04bc3ad1b62 0x13e439e89a90c7a 0x25c09e860d0c22 0x220c115808f0126))) (q (q (w 0x3054032836b00ee 0x1dbc0368041009e 0x21b42938e10809f 0x5842508457145a) (w 0x1840cb861080cb 0x115c07280618942 0x217c43387dd1036 0x7bc03283f110b2)) (q (w 0x136c135822b0462 0x3b4c5468f830f32 0x1de126824f00da 0x1960b08c7500c9) (w 0x131463a85e50c11 0x2254030808f88ae 0x216442f88671036 0x261c0f7806507e2)))))))) (q (q (q (q (q (q (q (w 0x9bc11582311996 0x1b403b82670756 0x2e22030c24d049e 0x13c03081bd0d96) (w 0x1e6400d8b7c809f 0x115a030ced3151a 0x21a40c385731e4a 0x1a5c0198bdf18ca)) (q (w 0xce1b5876f07d6 0x4fc09e80af1875 0x22ac427806f075a 0x209441388211116) (w 0x1a5434f8227039a 0x2a145be857a80cb 0x15cc5be86ce80ef 0x24c0038c650682))) (q (q (w 0xa54032822900ee 0x104019888317d6 0x1a7c34a806106d6 0x1ba003c76f009e) (w 0x1f8c5ef88a501d6 0x7400b82288067 0x15ec0098388802f 0x1c01981e9002e)) (q (w 0x1a7c020806106d6 0x2282003c04f0d2a 0x23ac37c826d0c02 0x4e34b834103ce) (w 0x115c432885707e2 0x2a343cc874509b6 0x1a2c3b780030f2a 0x5e00086950d3e)))) (q (q (q (w 0x1a2c3b780130005 0x225404740138002 0xfc442c885f10ce 0x332c4c386cf0026) (w 0x1a7c2be801704de 0x93412780010d2a 0x3b4c00d8a8c8027 0x2a1400d8986802f)) (q (w 0x1c009801704de 0xc387857d009e 0xec00280250002 0x23fc4468b86800f) (w 0x317a009c94f1226 0x18242e980131eb6 0x3c9463a8183027a 0x41c1a08d2d01f6))) (q (q (w 0x2e9c3c886cf0eee 0x1844418b7d0716 0x1e341ee80030e1e 0x1a5434f868b1da2) (w 0x2674490801b00f6 0x41a009c76f0002 0x161c173847b0e8a 0x21d46c7845709fe)) (q (w 0x216442e885b10ce 0x4c127824d07e2 0x1a2c34f86950036 0x157c768899d1242) (w 0xec00388e500f6 0x943b78001000a 0x39a4477400591ce 0xc4472800507ba))))) (q (q (q (q (w 0x22243c84007800a 0x1c3c1f083e7003b 0x1b343c8402589aa 0x540e688271156) (w 0x94c147822b045e 0x943ca839d0722 0x1ddc00380010e1e 0x1ef43c384d309aa)) (q (w 0xf746ad87c90bde 0x3b1a012c003000a 0x31845c98563019a 0x23ac036876b0c56) (w 0x244a019c7950722 0x9201dcb5d106a 0x1ddc37686f90066 0x1f242f787bd0f7e))) (q (q (w 0xf7400180050002 0x44c0024007800e 0x1a9c11d4007800e 0x1f2437c8467118a) (w 0x125419140258aa6 0x25144a9814d05ca 0xce001870f0002 0xea2014c0291391)) (q (w 0x1f2447082910a76 0x1ef43c384d30006 0x39a43e485ef1ab6 0xc47283dd0083) (w 0x1e00280070062 0x7626a870f0039 0x1e5400e8c9b0075 0x1ddc3c384d311de)))) (q (q (q (w 0x1efc3de86ed0df2 0x356c3e48e690bde 0x23ba00ec0010006 0x3004613808b0636) (w 0xe43a48963002a 0x140c3308c9b0456 0x1be44488bc103e2 0x24342fa8d730dda)) (q (w 0xf941ef83e3003a 0x1dbc00187c907ba 0x77419340158002 0x253c4a6836500ea) (w 0x774014401d8662 0xa636e86b7055a 0xa400486ad12e1 0xb9439c843f042e))) (q (q (w 0xcc43ca838b003a 0x1d5c3a780010ede 0x1efc37c87770eb6 0x1e1c26986dd0a9a) (w 0x17bc5ad8d5b0f7a 0xc3e4803111ca 0x1bb46548000803b 0x23942f787bf0df2)) (q (w 0x7400187c90062 0x239473488ef0053 0x140188007002a 0x1d3c6a9400787ba) (w 0x2dc3de8e3f1622 0x356c3e480010bde 0x255200ac6790006 0x1a7c00a8891004a)))))) (q (q (q (q (q (w 0x5600180010d16 0x963e485ef16b5 0x54003825d11ca 0xc1ee80050062) (w 0x1e0c6803c800b 0xc473842b0326 0xee1ce870a8073 0x1421584250072)) (q (w 0x9c629403980f6 0x9e00188ef1816 0x25a447e8c3f1221 0x2c4c1bb87e10382) (w 0x9c0fb88e117e6 0x23bc6058bb50ba6 0x1c3c0008c471e3a 0x303c33140278006))) (q (q (w 0x15ec3a1874714e6 0x8bc68183150aea 0x17ac5c98a230456 0x13e3b580c30022) (w 0x23aa032c03911c1 0xc6248001009e 0x13c03188de809f 0xe4013806511ce)) (q (w 0x15ec2508076809f 0x8ac117804d062a 0x442f58b931446 0xc38788eb0186) (w 0x18242ff88d90002 0x18340c180490ba6 0x19c00187cb0ba6 0x9c027806511ce)))) (q (q (q (w 0x2f5c02140118072 0x362c4778e0f00fa 0x4002800311ce 0xd42db80848073) (w 0xd60368bc103e2 0x317c6468759191d 0x2bd407d803511d6 0x1e3420c800300da)) (q (w 0x109401c83a3073a 0x443b780050002 0x119407d8e1e8073 0x1cbc5bd833b0dda) (w 0x21c215404f83e2 0x10ac053803880c7 0x308c3df4039800a 0x23fa032cc0b009e))) (q (q (w 0x10c03bce39187e 0x2f5c02a8979129e 0x134c2e980030002 0x19404185f70bfa) (w 0xc38788e7188e 0x382a042c76f0002 0x21e20485eb0186 0x29342b281b902f9)) (q (w 0x1e4435e82ff129a 0x1d3c3ad8777128e 0x1be46248c5f191a 0x2bd407d808711d6) (w 0xcc4001804f00da 0x2143c6876f0002 0x13e00280110072 0x342045cff9010d))))) (q (q (q (q (w 0x2dec27d8659093a 0x1ec5e081f10e5e 0x1f2c024408f8ede 0x60c04788eb11c2) (w 0x1c3c036860d0c12 0x174c00080050006 0x17dc2fe84d309aa 0xe4042804f11ce)) (q (w 0x241a008c0050022 0x24fa01cc9fd1362 0x1a3c5c9404987b6 0x30c0248a4311d6) (w 0x1e043e18b131ad2 0x10941c6838b0006 0x2512027c0050002 0x13c5e9408f98a2))) (q (q (w 0xc0c68039011e 0x50201cc0050856 0x23c2ff8c5303ee 0x10ac473818d0072) (w 0xe600880050006 0x32744798ec102e1 0x102c4708a4f0802 0x1e047b58a391ad2)) (q (w 0xc3878c470002 0x10044a9404f9e3a 0x30fc4794093928a 0x238420083f31c72) (w 0x13c2e985f709a6 0x13e00180931ed6 0x1401c809791ce 0xec21240398022)))) (q (q (q (w 0x29449b403b8856 0x17602e83748133 0x237a04ccb090131 0xec04c40a1814a) (w 0xe600880050072 0x35a4376872f11d5 0x1e04000876f180a 0x134a01dc0030f86)) (q (w 0x17fc2fb814113ee 0xc3e18f6b0076 0x9b402986b08077 0x238c06788e88133) (w 0xd44758c8d0132 0xe740c983310006 0x10941c5803b11de 0x3ec00280010856))) (q (q (w 0x28c2ff80628147 0x4008806d15ea 0x239c01c876f000a 0x38c04f88fe80c7) (w 0x253c7b58a390816 0x2f5c001870f12f2 0x23ba04fc76f0002 0x311c04f86f9143a)) (q (w 0x1cba04fc0030e1e 0x23bc4a78c050dda 0xc3b780010c2a 0x27e001809f016a) (w 0x244c4bc8077129d 0x25d43e8895e80ef 0x1b7439a84e102e2 0x18040968989168e))))))) (q (q (q (q (q (q (w 0x10240f380770132 0x311c000833117ae 0x134c04680030e1e 0x17fc2fe85f70f6e) (w 0x1de001809f0ba6 0x39cc2b9863d181d 0x15d407287450d9e 0xd419e822b0b6e)) (q (w 0x1dbc5e081f116f6 0xadc3648a20806b 0x253407e8101192e 0x27e4848a4d128e) (w 0x28e3e5898f191d 0x3a4c19e8f6f1011 0x15cc0aa80cb0e96 0x28c526809f0af6))) (q (q (w 0x23ac37c8099191a 0xcc403d8003006a 0x1dbc002807700da 0x281a01ac0fb0002) (w 0x134c4c48b470a3e 0x17dc3db88e10c12 0xd42e987b10bfa 0x1dc045806d15ea)) (q (w 0x400880050006 0x239c03180390ede 0x241a008c07b11ca 0x1f0c0c688390076) (w 0x1a447788e50006 0xe2c1d0839911ce 0x1ec002842b084a 0x9a01cc01104ba)))) (q (q (q (w 0xee03d88e5009e 0x6ec01d83a70335 0x239c00280670002 0x21201dc0110072) (w 0x13e03d88e500ee 0x1e42031c2f51701 0x23aa03bc79504de 0x1e340018c9d18be)) (q (w 0x18043e5809e810b 0x23ac37c846704da 0xc47280850bfe 0x264300809e8117) (w 0x23ac4d889890f6e 0x79c0f8808b006a 0x1d143bb8d93067a 0x13c036806300ee))) (q (q (w 0x2394008825d000a 0xcc403d80030072 0x239c01d876f0002 0x2740bd89448023) (w 0x1400184250716 0xc2f783850022 0x1ec47284190022 0x17bc3e48402806b)) (q (w 0xbe01783868073 0x298c1b289f3064d 0x1ee44ee875b0f12 0xbc26985430dfe) (w 0xe2c5ac8e870072 0x10ac212818300d2 0x106400080030f92 0xd474785ef0f1a))))) (q (q (q (q (w 0x10aa017c0050022 0xbc2ef803b80d2 0x181400280351d1e 0xce4212402f8022) (w 0xd60088003000a 0xe437c8e8711fd 0xe62f787c90f7e 0x9f4337850909a5)) (q (w 0x27cc0f28255148e 0x1e241b284ab064e 0x2646b489dd0eb6 0x17bc3e486f9098e) (w 0x3a3c1d1803911d6 0xc3e4878b006a 0x10ac0c183310832 0xbc3b784250716))) (q (q (w 0x22400280010022 0x1efc37c8032805f 0xc3e48c0b004a 0xc1c080930bde) (w 0xce0208002804b 0xc03d804111c9 0x163a01ac011005e 0x262420282e5042e)) (q (w 0xc3e488e10802 0xe60128c210002 0xa44020c02f11c1 0x239401a80390bde) (w 0x44017807b0006 0x18e2f782be806b 0x23942f7802900c9 0x1f24000876f00f6)))) (q (q (q (w 0x101452a40298006 0x131c02089891a2e 0x1e2c01488eb0df2 0x239401a83310ede) (w 0x1ec00887c9005e 0x4600280030002 0x8a014c001195a 0x8600180211c0e)) (q (w 0x8e34a867904c5 0x11c01480210096 0x4434f868b0d2a 0x244a017c0030002) (w 0x1a2c002896b1b12 0x257a01ac0010022 0x48a020ce07006e 0x22844ba8c4d0ea2))) (q (q (w 0x1a7c33c80030082 0x1e8a025c0010d2a 0x104c01a804b0046 0x1a2c0018047005e) (w 0x400886950d3e 0xdcc022842a8047 0x259471f89410586 0x1092017c68b0cf2)) (q (w 0x1a54002800306fa 0x24ea01ac0010022 0x11616188ef19c2 0x24f449d857f00a1) (w 0xd401d893f0132 0x140018023005e 0x8e00080110d2a 0x19e4001805f008d)))))) (q (q (q (q (q (w 0x434a869f0d16 0xd66568000805f 0x3fc4233851102b5 0x24fc3e58c491942) (w 0xd8a01dc9371272 0x174c2ec8c5f0eee 0x24847f884650b02 0xec529894b129a)) (q (w 0xee0f1855f0cf2 0x2182028c099127d 0x25344848ff10bb6 0x14452984131296) (w 0x1a7c33c82730076 0x157c3b680010d2a 0xc387802f11ca 0x294c59b402f806a))) (q (q (w 0x44011802e8077 0x1b3c73988888047 0xa143a2874b00bf 0x14c0f38211067a) (w 0x14e198870f04da 0x14a032c9ef0001 0x79c4778e590742 0xd4032826d1626)) (q (w 0x1400184250716 0x1dbc00080110d2a 0x1bec47740538046 0x275c4a68751167a) (w 0x87413686711456 0x19e40028a3703ce 0x1dbc00080110d2a 0xa437c80530046)))) (q (q (q (w 0x1b5403c40658006 0x381c17f894700d3 0x19e400188e90df2 0x1b600086950d3e) (w 0x79c0ce86a50679 0xbc203bc26d0ed2 0x32843e58407099e 0x1dc450894d1222)) (q (w 0xb0c76889210892 0xa4032806d11ca 0xcc43b788e700a6 0x1a5400280030046) (w 0x228a002c0010022 0x31c400781b500e2 0xa6c0a6841319b6 0x25042f783cd0b3a))) (q (q (w 0x1c3c4488e3f1622 0x1f24000869f0d16 0x4401880150006 0x379c6984023800a) (w 0x2dc263805112aa 0x1a7c33c80230df2 0xc3e480010d2a 0x140088031002a)) (q (w 0x14604c89628047 0x8c1988029016e 0x1a540028031002a 0xc00080110cf2) (w 0x3dac7608dbe800b 0x1ca406d8a8c8023 0x251400ac39d0bd6 0x1c3c7ac88f30022))))) (q (q (q (q (w 0x2a7c60540118c66 0xa612889028047 0x14e7ac841f0046 0x7dc61781410045) (w 0xd1401e40658f86 0x3d6403d8003001a 0x19447740778002 0xac415e801111ce)) (q (w 0x1960018001000a 0x1e5404d87411d4d 0xaf41588c17106e 0x52045c39d1016) (w 0xaf415886330e1e 0x6341a2800c802b 0x23c40fb808e801b 0x2c4c01440938826))) (q (q (w 0x24c0c684270716 0x239c0328f5907ba 0xac40018011002a 0x460008005057a) (w 0x562ee84fd02dd 0xa600180110105 0x2c4c67a838b1b69 0x196319870f128a)) (q (w 0x1944fe8bd311dd 0xc473802907ba 0x148450540118022 0x108479286111e42) (w 0x20f444588a50122 0xa660b883b0fc6 0x18cc15882bd11ce 0x416380030e1e)))) (q (q (q (w 0x25a008c011000a 0x8b2013c02707ba 0x3acc4758b9300b2 0x1bc04880ef062a) (w 0x20dc3f18bff114a 0x304c06180030e1e 0x16600085eb000a 0x1963ca873b11d5)) (q (w 0x15cc18a8c0f0459 0x19943a385751ce6 0x30c3b586610e76 0x318a037c28d050e) (w 0x235447f894f035a 0xacc032838b00de 0xc02c8287051a 0x46108005055e))) (q (q (w 0x2e7c293884880cb 0x2ffc0c58f250c22 0x1ac026806f1076 0x3084001870f1282) (w 0x42f580051826 0x2424037804c80d7 0x10042098059129e 0x1c3c000806500d6)) (q (w 0x19c02cc0050006 0x239c00880270c66 0x2f4402d89388023 0x250449f894511e6) (w 0x25d40fb88fc80b7 0xbdc22983f480cb 0x7045c288970e92 0x2124633861080d7))))))))) (q (q (q (q (q (q (q (w 0x204c5cf8121002a 0x1c061803d002b 0xd841c6841b1eb2 0xac4001870f00d6) (w 0xf603d80050002 0x24c037c0c30029 0xe341b0803d0842 0x16c032806b0836)) (q (w 0x1064001870f1eb2 0xf600080050562 0x2b426987b707a9 0x1f43b38ba90f3e) (w 0x1f647787c31ed6 0x18c400188e7007a 0x3c82008c4190022 0x33c642888b0e16))) (q (q (w 0xa460b8dad0d92 0xf615e82b1058e 0x1c3c000801111ce 0x1d32008c0050006) (w 0x23ac3b5862b0ae2 0x66c3f0878f0622 0x402c81c11712 0x4401388e700ce)) (q (w 0x34342e98b328023 0x239202cc0031eb2 0x4601a807b0022 0xf7420f80230329) (w 0x4002800317ae 0x1d9429b89128047 0x25e447f803f0f86 0xc7fc8b3f0046)))) (q (q (q (w 0x1c0451340238002 0x23bc048cb13015a 0x1d2011c0030046 0x390203acbfd1966) (w 0x1d44b88043126a 0x1ec3b78003007e 0x25d201fc0011ff2 0xfc3e1897917fa)) (q (w 0x1f401fc0010006 0x106400180230c62 0x8e00888e70112 0x2e002846d0015) (w 0x293c021826110a1 0xbd40058bfd16ca 0x400880050006 0x13c1ee808307ba))) (q (q (w 0xc01188e50022 0x2faa005c8e700f6 0xa2415280730d2e 0x17ac06180871c16) (w 0x23aa011cc131ff2 0xa436480cf012a 0x8c60982c70562 0x4001870f000a)) (q (w 0x14b42938a0a8087 0xfa40b08bff107a 0xbec02f40739826 0x2fba02fc7450e96) (w 0xcf40398beb17da 0x304c0f88be100be 0x304452f405f8ede 0x1b2431580951e3e))))) (q (q (q (q (w 0x23ac0f88be100be 0xc3878c130086 0x1ec000876f000a 0x2e008800b11ce) (w 0x2c4c048838b1455 0x46161897912ca 0x304c16382b10051 0x6c5be880e8053)) (q (w 0x23944ce89210026 0x2e01a800a8027 0x1da00dc3dd00a5 0x6c006808f000e) (w 0xdc4a2802d1eb2 0x1400180411c0e 0x1e000807b0016 0x23bc006c7650245))) (q (q (w 0xc3508007110a 0x1c9c46940078016 0x327c39a86d30aa2 0x3dac68c84d30db2) (w 0x1415780010f86 0x324200dc0030df2 0x30c62680151866 0x106c37c807712be)) (q (w 0x1ac1b0838d0842 0xb1c7ac801b12ea 0xc38780070016 0x5600280010562) (w 0xd8400a806f011d 0x1ac20d8421071a 0x1c3c7ac801b12ea 0xac4163800b0006)))) (q (q (q (w 0x2340038001000a 0x56001800b0df2 0x1c9c1a4802b12a9 0x258c4fe80590faa) (w 0x7c4778045119e 0xb1c0038015110a 0x195400282af0002 0x1ec001800b0df2)) (q (w 0x1ec01388e4800f 0x5400388e6802b 0x10841da8734800f 0x174c2698b010db2) (w 0x2b46028d1907ba 0xabc3e18f6b1c1e 0xc47780158df2 0x1c3b7800b000a))) (q (q (w 0x6e03d88e50002 0x6c02783dd00a9 0x239c00380030016 0x1e1c5a884d2800f) (w 0x147c56d401b8e9e 0x174c2fb860909a6 0x134c36b8dfc804f 0x317c3c38a590036)) (q (w 0x1e3446f8a5316d2 0x1be4350882b004e 0xc00282af0016 0x128c2eb805c8037) (w 0xadc28f8609094e 0x104c36b89090e66 0x2644fe8a5300ae 0x1be415780c30036)))))) (q (q (q (q (q (w 0x14003803d11ca 0x18cc03d870f0002 0x2c7f884650d42 0x1a449b401b8006) (w 0x1a8400d803b05fe 0x239400586f90c66 0x40028007007a 0x6e03d80030e1e)) (q (w 0x24443068a510099 0x10046248f510ba6 0x24fc4a688fd0f96 0x1a9c471402b8e1e) (w 0x1af447087cb0e62 0xac35c81c11712 0x2c37c82af1842 0x14003803d11ca))) (q (q (w 0x1ec001870f0002 0x401e80670036 0x1c00280030e1e 0x3c40658af48037) (w 0x64c2108ed3002e 0x222c0678f21083e 0x20dc41d86c91002 0xb1c1588029182e)) (q (w 0x1e4200bcc130ede 0x9c35e80850eee 0x20ac04c848f05fe 0x1be432a82af0d42) (w 0x8c47283310016 0x400280070036 0x9e03d80030e1e 0x396419e828917fd)))) (q (q (q (w 0x2a3449682190e96 0xae227856514be 0x238c65086a700f1 0x9c474802b11c2) (w 0x8c609801711ca 0x1c3c000801b0ede 0x1ec00580050006 0x13da003c8e7000e)) (q (w 0x159478d8e6f0446 0x5e36482b1089e 0x1954001804b008d 0x6e00086950d3e) (w 0x24ec477800d12c5 0x1a5433c80030036 0x544ba400d8002 0x14400f40158082))) (q (q (w 0x28dc036401b8caa 0x6c010801507ba 0xb0c00683310ede 0x1a5434f800b0006) (w 0x400280070442 0xc3878028802b 0x400280070d2a 0x6e003802f002a)) (q (w 0xa94144869717d9 0x4a00fc76f146e 0xa4030801f00da 0x6c198876f1826) (w 0x2c001870f002a 0x1c11086950d3e 0x1e4738001000a 0x2e4a28c27127d))))) (q (q (q (q (w 0x227a009cdbf11dd 0x1cac00981eb1f2e 0x1400087c9055e 0x7cc0038003069a) (w 0x3702009c0070006 0x194734804907ba 0x17bc3e4801312ea 0x4e00180070016)) (q (w 0x2c00982cf0005 0x2e00385ef0006 0x2dc74e86a112e9 0x1c001800b0df2) (w 0x258c61388ee8017 0x1c01880030016 0xaa44f3805a8017 0x257a009c6330832))) (q (q (w 0x240c4bc83cd17a2 0x1ac1c5839b013a 0x4c16782b10e1e 0x2c00280010006) (w 0x23ba005c0070bde 0x2c009c6f91d3a 0x2e18e8003000e 0x1c018802511c9)) (q (w 0x25c40f58dbe802b 0x1a5400689791122 0x400a800b0d16 0x2e00380310006) (w 0x646df803f0ecd 0x2c003800303d6 0xc003801311de 0x2dc0088970801b)))) (q (q (q (w 0x19e43458695044a 0x2c0038003001a 0x2e18e80050002 0x2c472838111dd) (w 0x2e00380310006 0x1f2437c84c714a9 0xf3449c400d84aa 0x7144a0812f0116)) (q (w 0x1c00580050006 0x3e5c19940118002 0x233439588f70027 0x1f2400282af0002) (w 0x5600385ef0006 0x23fa00cc76b0115 0x5400c88d50026 0xc3e482af0e56))) (q (q (w 0x1c2f78005058e 0x4e0058c210002 0x23f400ac6d709dd 0x441a68013079a) (w 0x1f2400282af1842 0x46003800b0006 0xf2c14180811185 0x1ef41d181688027)) (q (w 0x367400980a511ae 0x237c1a686d70bde 0x1f2400582c70022 0x1c0018005055e) (w 0x12008c8e90002 0x4e000800b002e 0x361403f80711915 0x17444618c71001e))))))) (q (q (q (q (w 0xf342a9859d19b6 0xd3412a801311c6 0xc3e482af11be 0x4163800b0f1a) (w 0x4400385ef000a 0x1efc050800a801f 0x1c3e485ef0df2 0xd32007c00f0006)) (q (w 0x25044ad8971002a 0x1a2c34f8695016e 0xabc000800f0cf2 0xc00387c9000a) (w 0xf7420d8d02801f 0x17bc47581f10f16 0x2c00187c90ede 0x1c0028001001e))) (q (q (w 0x23ac00488e28023 0xc9c25581e48013 0x34143c9838b06ca 0x134c2a687350d7a) (w 0x296415186770916 0x1a843ab875b0eee 0x35a400689dd0f7e 0x4437c80b7098e)) (q (w 0x2c00187c9055e 0x17bc00280010832 0x3e0078331000e 0x19e434580b711d5) (w 0x40038003001e 0xca007c0070226 0x3c47280630072 0x4600380310006)))) (q (q (w 0x16dc1ee8a5f0039 0x1f2447581f10f16 0x443b785ef0016 0xc00788e50002) (w 0x4400480070062 0x1c01888e50002 0x10040068c9c8013 0x1f242f786f90f7e)) (q (w 0x239400282af11c2 0x1c0188003001e 0x253c00a8c9c8017 0x243458e3f1622) (w 0x3c47285ef0016 0xabc00380310f92 0x18001000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h44 h46 h63 h64 h76 h106 h123 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u127 Z1586 127),(R u127 Z2428 127)⟩,⟨⟨Z287,Z3668,Z287,Z287⟩,(R u85 Z1112 85),Z1797,Z2651⟩,⟨⟨Z529,Z3957,Z529,Z529⟩,(R u121 Z1265 121),(R u37 Z1970 37),(R u127 Z2841 127)⟩,⟨Z775,(R u85 Z1482 85),(R (R Z2191 u44 44) u171 171),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,Z996,Z1620,Z2484⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,(R u85 Z1159 85),Z1831,Z2674⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1325,Z2016,(R (R Z2885 u64 64) u184 184)⟩,⟨Z805,Z1515,(R (R (R Z2273 u76 76) u106 106) u124 124),Z3206⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,Z1655,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z402,Z3872,Z402,Z402⟩,Z1195,Z1869,Z2765⟩,⟨⟨(R (R Z695 u46 46) u142 142),Z4058,(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,(R (R Z1365 u28 28) u155 155),Z2044,(R u57 Z2923 57)⟩,⟨Z898,Z1538,Z2369,(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨Z160,Z3612,Z160,Z160⟩,(R u21 Z1078 21),(R (R Z1760 u97 97) u106 106),(R Z2616 u179 179)⟩,⟨⟨Z459,(R (R Z3925 u12 12) u76 76),Z459,Z459⟩,Z1221,(R u101 Z1933 101),Z2797⟩,⟨⟨Z734,Z4124,Z734,Z734⟩,(R (R Z1443 u76 76) u124 124),(R u57 (R u42 Z2070 42) 57),(R u121 Z2944 121)⟩,⟨Z929,Z1556,Z2400,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R u65 Z19 65),(R u65 Z19 65)⟩,Z979,Z1591,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z292,Z3691,Z292,Z292⟩,(R u21 Z1131 21),Z1801,(R u60 Z2655 60)⟩,⟨⟨(R Z533 u12 12),Z3966,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u121 Z1277 121),(R u101 Z1985 101),Z2851⟩,⟨Z785,Z1496,(R (R Z2195 u44 44) u171 171),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1010 u28 28) u148 148),(R (R Z1630 u64 64) u160 160),Z2488⟩,⟨⟨Z359,Z3816,Z359,Z359⟩,(R u85 Z1170 85),(R (R Z1844 u44 44) u164 164),Z2680⟩,⟨⟨Z648,Z4035,Z648,Z648⟩,Z1337,Z2022,Z2890⟩,⟨Z812,Z1519,(R u37 Z2290 37),Z3210⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3560,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,Z1712,Z2588⟩,⟨⟨Z406,Z3902,Z406,Z406⟩,Z1200,(R u37 Z1879 37),Z2770⟩,⟨⟨Z718,Z4069,Z718,Z718⟩,Z1375,Z2049,(R u57 Z2927 57)⟩,⟨(R Z904 u17 17),Z1542,(R Z2376 u106 106),(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z173,Z3635,Z173,Z173⟩,(R u21 Z1082 21),Z1771,Z2627⟩,⟨⟨Z476,(R (R Z3932 u12 12) u76 76),Z476,Z476⟩,Z1225,(R u101 Z1937 101),(R Z2803 u117 117)⟩,⟨⟨Z743,Z4133,Z743,Z743⟩,Z1447,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨Z941,Z1565,(R u127 Z2411 127),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3446,Z35,Z35⟩,(R Z983 u81 81),(R u127 Z1597 127),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z317,Z3753,Z317,Z317⟩,(R u21 Z1141 21),(R Z1814 u97 97),Z2660⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,Z1294,(R u101 Z1995 101),Z2862⟩,⟨Z792,Z1504,Z2214,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,(R (R Z1015 u28 28) u148 148),Z1638,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z375 u136 136),Z3823,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1187,Z1849,Z2689⟩,⟨⟨(R Z666 u69 69),Z4043,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1341,Z2029,Z2907⟩,⟨Z819,Z1525,(R u101 Z2304 101),(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u42 Z1727 42),Z2592⟩,⟨⟨(R u1 Z420 1),Z3909,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1206,(R u101 Z1895 101),(R Z2778 u53 53)⟩,⟨⟨Z722,Z4075,Z722,Z722⟩,(R Z1390 u123 123),Z2053,(R u121 Z2932 121)⟩,⟨Z921,Z1546,(R Z2381 u106 106),Z3305⟩⟩,⟨⟨⟨Z180,Z3644,Z180,Z180⟩,(R Z1102 u150 150),Z1775,(R Z2642 u123 123)⟩,⟨⟨(R Z480 u12 12),Z3940,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1231,(R u101 Z1941 101),Z2813⟩,⟨⟨Z751,Z4141,Z751,Z751⟩,(R u21 Z1456 21),(R u42 Z2126 42),(R u57 Z3013 57)⟩,⟨Z945,(R Z1577 u63 63),Z2415,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3471,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,Z1606,Z2478⟩,⟨⟨Z333,Z3757,Z333,Z333⟩,(R Z1154 u151 151),Z1821,(R u60 Z2664 60)⟩,⟨⟨Z558,Z4018,Z558,Z558⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z1999 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z799 u12 12),Z1511,(R Z2221 u123 123),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,Z1647,Z2551⟩,⟨⟨Z384,Z3866,Z384,Z384⟩,Z1191,Z1865,(R Z2698 u124 124)⟩,⟨⟨Z672,Z4053,Z672,Z672⟩,Z1358,Z2033,Z2911⟩,⟨Z883,Z1532,Z2325,(R u127 (R Z3258 u123 123) 127)⟩⟩,⟨⟨⟨Z147,Z3608,Z147,Z147⟩,(R u85 Z1066 85),Z1750,Z2606⟩,⟨⟨(R u65 Z443 65),(R (R Z3919 u12 12) u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,(R u37 Z1908 37),Z2793⟩,⟨⟨Z728,Z4106,Z728,Z728⟩,Z1421,Z2057,(R u121 Z2940 121)⟩,⟨Z925,Z1550,Z2387,Z3317⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3651,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1107 85),(R Z1787 u33 33),Z2647⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3951,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u57 Z1245 57),(R u37 Z1960 37),(R u127 Z2837 127)⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,(R u21 Z1467 21),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R Z957 u17 17),Z1582,Z2421,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z1587,Z2430⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,Z1128,Z1798,(R u60 Z2652 60)⟩,⟨⟨Z530,Z3959,Z530,Z530⟩,(R u121 Z1268 121),(R u37 Z1971 37),Z2842⟩,⟨Z777,(R u85 Z1487 85),(R (R Z2192 u44 44) u171 171),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R (R Z1627 u28 28) u160 160),Z2485⟩,⟨⟨(R Z349 u69 69),Z3774,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R (R Z1839 u44 44) u164 164),Z2676⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1326,Z2017,Z2886⟩,⟨Z806,Z1516,(R (R (R Z2275 u76 76) u106 106) u124 124),Z3207⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1656,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z403,(R (R Z3895 u12 12) u76 76),Z403,Z403⟩,Z1196,Z1870,Z2766⟩,⟨⟨Z700,Z4061,Z700,Z700⟩,(R (R Z1366 u28 28) u155 155),Z2045,(R u57 Z2924 57)⟩,⟨Z899,Z1539,Z2370,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1079 21),(R (R Z1763 u97 97) u106 106),(R Z2618 u179 179)⟩,⟨⟨Z465,(R (R Z3928 u12 12) u76 76),Z465,Z465⟩,Z1222,(R u101 Z1934 101),Z2798⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,(R (R Z1444 u76 76) u124 124),(R u57 (R u42 Z2074 42) 57),(R (R u121 Z2945 121) u123 123)⟩,⟨(R Z930 u81 81),Z1558,(R Z2406 u63 63),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u127 Z1592 127),(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨Z293,Z3694,Z293,Z293⟩,(R u21 Z1132 21),Z1808,(R u60 Z2656 60)⟩,⟨⟨(R Z534 u12 12),Z3969,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1280 121),(R u101 Z1986 101),(R u127 Z2852 127)⟩,⟨Z786,Z1500,Z2203,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨Z370,Z3817,Z370,Z370⟩,(R u85 Z1171 85),Z1845,Z2683⟩,⟨⟨Z651,Z4038,Z651,Z651⟩,Z1338,Z2025,Z2891⟩,⟨Z813,Z1520,(R u37 Z2291 37),(R u127 Z3241 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u42 Z1723 42),Z2589⟩,⟨⟨(R u1 Z408 1),Z3903,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771⟩,⟨⟨Z719,Z4070,Z719,Z719⟩,Z1381,Z2050,(R u57 Z2928 57)⟩,⟨(R Z906 u17 17),Z1543,(R Z2377 u106 106),(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z174,Z3639,Z174,Z174⟩,(R u21 Z1083 21),Z1772,Z2630⟩,⟨⟨(R u42 Z477 42),(R (R Z3933 u12 12) u76 76),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1226,(R u101 Z1938 101),(R Z2804 u117 117)⟩,⟨⟨Z744,Z4134,Z744,Z744⟩,(R u21 Z1449 21),(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z942,Z1570,Z2412,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3447,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R u127 Z1598 127),Z2467⟩,⟨⟨(R Z323 u5 5),Z3754,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1142 21),(R Z1817 u97 97),(R u60 Z2661 60)⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,Z1296,(R u101 Z1996 101),Z2863⟩,⟨Z793,Z1506,(R Z2217 u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,Z1016,Z1642,Z2541⟩,⟨⟨(R Z376 u136 136),Z3824,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1188,Z1853,Z2692⟩,⟨⟨(R Z668 u69 69),Z4046,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1352,Z2030,Z2908⟩,⟨Z823,Z1527,(R u101 Z2311 101),(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u42 Z1729 42),Z2593⟩,⟨⟨(R u65 Z434 65),Z3910,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790⟩,⟨⟨Z723,Z4077,Z723,Z723⟩,(R Z1391 u123 123),Z2054,(R u121 Z2933 121)⟩,⟨Z922,Z1547,Z2382,Z3306⟩⟩,⟨⟨⟨Z183,Z3645,Z183,Z183⟩,(R u85 Z1103 85),Z1782,(R Z2644 u123 123)⟩,⟨⟨Z491,Z3945,Z491,Z491⟩,Z1235,Z1957,(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z756,Z4144,Z756,Z756⟩,(R u21 Z1458 21),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨Z946,(R Z1578 u63 63),(R u127 Z2416 127),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3473,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1608,Z2480⟩,⟨⟨Z334,Z3765,Z334,Z334⟩,(R u85 Z1156 85),Z1822,(R u60 Z2665 60)⟩,⟨⟨(R Z559 u76 76),Z4019,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2000 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z800 u12 12),Z1512,(R Z2222 u123 123),Z3193⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,Z1650,Z2553⟩,⟨⟨Z396,Z3867,Z396,Z396⟩,Z1192,Z1866,(R Z2699 u124 124)⟩,⟨⟨Z677,Z4055,Z677,Z677⟩,(R (R Z1362 u28 28) u155 155),Z2034,(R u57 Z2919 57)⟩,⟨Z894,Z1533,Z2358,(R u127 (R Z3259 u123 123) 127)⟩⟩,⟨⟨⟨Z148,Z3609,Z148,Z148⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1751,Z2610⟩,⟨⟨(R u65 Z447 65),(R (R Z3922 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R u37 Z1911 37),Z2794⟩,⟨⟨Z729,Z4107,Z729,Z729⟩,Z1422,Z2060,(R u121 Z2941 121)⟩,⟨Z926,Z1552,Z2389,Z3318⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3661,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),(R Z1788 u33 33),Z2648⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R u57 Z1248 57),(R u37 Z1961 37),Z2838⟩,⟨⟨Z772,Z4163,Z772,Z772⟩,(R Z1470 u157 157),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z959 u17 17),(R u127 Z1583 127),(R u127 Z2424 127),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,(R u127 Z1588 127),Z2435⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,Z1129,Z1799,Z2653⟩,⟨⟨Z531,Z3964,Z531,Z531⟩,(R u121 Z1271 121),(R u37 Z1972 37),(R u127 Z2849 127)⟩,⟨Z780,(R u85 Z1488 85),(R (R Z2193 u44 44) u171 171),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1002,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486⟩,⟨⟨(R Z352 u69 69),Z3810,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R (R Z1842 u44 44) u164 164),Z2677⟩,⟨⟨Z645,Z4030,Z645,Z645⟩,Z1335,Z2019,Z2887⟩,⟨Z807,Z1517,Z2276,Z3208⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z1657,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z404,Z3896,Z404,Z404⟩,Z1197,(R u37 Z1873 37),Z2767⟩,⟨⟨Z703,Z4063,Z703,Z703⟩,Z1372,Z2046,(R u57 Z2925 57)⟩,⟨Z901,Z1540,Z2371,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3632,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1080 21),Z1765,(R Z2619 u179 179)⟩,⟨⟨(R u42 Z466 42),(R (R Z3930 u12 12) u76 76),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1223,(R u101 Z1935 101),Z2799⟩,⟨⟨Z741,Z4126,Z741,Z741⟩,(R (R Z1445 u76 76) u124 124),(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨(R Z932 u81 81),Z1559,(R Z2408 u63 63),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u127 Z1595 127),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z296 u69 69),Z3696,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z1811,(R u60 Z2658 60)⟩,⟨⟨Z550,Z3971,Z550,Z550⟩,(R Z1282 u81 81),(R u101 Z1987 101),(R Z2855 u117 117)⟩,⟨Z787,Z1501,Z2205,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u148 148),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z372,Z3820,Z372,Z372⟩,Z1180,Z1846,Z2685⟩,⟨⟨Z654,Z4041,Z654,Z654⟩,Z1339,Z2026,Z2897⟩,⟨Z817,Z1521,(R u37 Z2296 37),(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3599,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),Z1724,Z2590⟩,⟨⟨(R u1 Z414 1),Z3906,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,(R u101 Z1889 101),(R Z2776 u53 53)⟩,⟨⟨Z720,Z4071,Z720,Z720⟩,Z1384,Z2051,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z908 u17 17),Z1544,(R Z2378 u106 106),(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z177,Z3641,Z177,Z177⟩,(R u21 Z1084 21),Z1773,Z2639⟩,⟨⟨(R u42 Z478 42),(R (R Z3936 u12 12) u76 76),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1227,(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z745 u143 143),Z4137,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u21 Z1452 21),(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z943,(R Z1575 u63 63),Z2413,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3469,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u81 81),(R u127 Z1599 127),Z2474⟩,⟨⟨(R Z326 u5 5),Z3755,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1143 21),Z1818,(R u60 Z2662 60)⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,Z1305,(R u101 Z1997 101),Z2869⟩,⟨Z797,Z1507,(R Z2219 u123 123),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,Z1644,Z2547⟩,⟨⟨(R Z377 u136 136),Z3825,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1189,Z1854,(R Z2694 u124 124)⟩,⟨⟨(R Z670 u69 69),Z4048,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1353,Z2031,Z2909⟩,⟨(R Z824 u76 76),Z1529,(R u101 Z2320 101),(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z139,Z3604,Z139,Z139⟩,(R u85 Z1060 85),(R u42 Z1732 42),Z2594⟩,⟨⟨(R u65 Z440 65),Z3911,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z1905,Z2791⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,(R Z1392 u123 123),Z2055,(R u121 Z2934 121)⟩,⟨Z923,Z1548,Z2383,Z3310⟩⟩,⟨⟨⟨Z186,Z3647,Z186,Z186⟩,(R u85 Z1104 85),Z1784,(R Z2645 u123 123)⟩,⟨⟨Z502,Z3946,Z502,Z502⟩,(R u57 Z1239 57),Z1958,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z757,Z4146,Z757,Z757⟩,(R u21 Z1461 21),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3015 57)⟩,⟨Z954,(R Z1579 u63 63),(R u127 Z2418 127),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,Z1609,Z2482⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,(R u85 Z1157 85),Z1825,Z2666⟩,⟨⟨(R Z560 u76 76),Z4022,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2009,(R Z2882 u184 184)⟩,⟨(R Z802 u12 12),Z1513,Z2254,Z3204⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,Z1653,Z2560⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,Z1193,Z1867,Z2753⟩,⟨⟨Z683,Z4056,Z683,Z683⟩,(R (R Z1363 u28 28) u155 155),Z2042,(R u57 Z2921 57)⟩,⟨Z896,Z1536,Z2359,(R u127 (R Z3260 u123 123) 127)⟩⟩,⟨⟨⟨Z151,Z3610,Z151,Z151⟩,Z1076,Z1754,Z2613⟩,⟨⟨(R u65 Z450 65),(R (R Z3923 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1219,(R u37 Z1912 37),Z2795⟩,⟨⟨Z730,Z4110,Z730,Z730⟩,Z1425,Z2064,(R u121 Z2942 121)⟩,⟨Z927,Z1553,Z2391,Z3319⟩⟩,⟨⟨⟨Z284,Z3663,Z284,Z284⟩,(R u85 Z1109 85),(R Z1791 u33 33),(R u60 Z2649 60)⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,(R u57 Z1251 57),(R u37 Z1962 37),Z2839⟩,⟨Z773,(R u85 Z1475 85),Z2170,(R u57 Z3124 57)⟩,⟨(R Z962 u17 17),Z1584,(R u127 Z2425 127),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3420,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z972,(R u127 Z1589 127),Z2444⟩,⟨⟨Z291,Z3690,Z291,Z291⟩,(R u21 Z1130 21),Z1800,Z2654⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,(R u121 Z1274 121),(R u37 Z1973 37),(R u127 Z2850 127)⟩,⟨Z781,(R u85 Z1493 85),(R (R Z2194 u44 44) u171 171),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1005,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,(R u85 Z1168 85),(R (R Z1843 u44 44) u164 164),Z2679⟩,⟨⟨Z647,Z4034,Z647,Z647⟩,Z1336,Z2020,Z2888⟩,⟨Z811,Z1518,(R u37 Z2287 37),Z3209⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1658,Z2579⟩,⟨⟨Z405,Z3897,Z405,Z405⟩,Z1199,(R u37 Z1875 37),Z2768⟩,⟨⟨Z710,Z4067,Z710,Z710⟩,Z1373,Z2048,(R u57 Z2926 57)⟩,⟨Z903,Z1541,Z2375,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3633,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1081 21),Z1770,Z2626⟩,⟨⟨(R u42 Z469 42),(R (R Z3931 u12 12) u76 76),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1224,(R u101 Z1936 101),(R Z2802 u117 117)⟩,⟨⟨Z742,Z4129,Z742,Z742⟩,(R (R Z1446 u76 76) u124 124),(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨Z936,Z1561,Z2409,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3445,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z982,Z1596,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z308,Z3752,Z308,Z308⟩,(R u21 Z1140 21),(R Z1813 u97 97),Z2659⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,Z1288,(R u101 Z1988 101),Z2859⟩,⟨Z791,Z1503,Z2211,Z3167⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u148 148),Z1634,(R u121 Z2516 121)⟩,⟨⟨(R Z374 u136 136),Z3821,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1182,Z1848,Z2686⟩,⟨⟨(R Z665 u69 69),Z4042,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1340,Z2028,Z2906⟩,⟨Z818,Z1524,(R (R Z2299 u46 46) u173 173),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u42 Z1726 42),Z2591⟩,⟨⟨(R u1 Z415 1),Z3908,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1205,(R u101 Z1891 101),(R Z2777 u53 53)⟩,⟨⟨Z721,Z4072,Z721,Z721⟩,(R Z1389 u123 123),Z2052,(R u121 Z2931 121)⟩,⟨Z920,Z1545,(R Z2380 u106 106),Z3304⟩⟩,⟨⟨⟨Z179,Z3642,Z179,Z179⟩,(R u21 Z1085 21),Z1774,(R Z2641 u123 123)⟩,⟨⟨(R u42 Z479 42),(R (R Z3938 u12 12) u76 76),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1230,(R u101 Z1940 101),Z2812⟩,⟨⟨(R Z748 u143 143),Z4139,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u21 Z1455 21),(R (R Z2112 u97 97) u106 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z944,(R Z1576 u63 63),(R u127 Z2414 127),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3470,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1600,Z2475⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,(R u21 Z1144 21),Z1819,Z2663⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z1998 101),Z2875⟩,⟨(R Z798 u12 12),Z1510,(R Z2220 u123 123),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1019,Z1645,Z2548⟩,⟨⟨(R Z379 u136 136),Z3854,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1190,Z1859,(R Z2697 u124 124)⟩,⟨⟨Z671,Z4050,Z671,Z671⟩,Z1355,Z2032,Z2910⟩,⟨(R Z825 u76 76),Z1530,(R u101 Z2322 101),(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,(R u85 Z1062 85),(R Z1735 u33 33),Z2604⟩,⟨⟨(R u65 Z441 65),(R (R Z3918 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u37 Z1906 37),Z2792⟩,⟨⟨Z725,Z4105,Z725,Z725⟩,(R Z1393 u123 123),Z2056,(R u121 Z2939 121)⟩,⟨Z924,Z1549,Z2386,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3649,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1106 85),Z1785,(R Z2646 u123 123)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3949,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u57 Z1242 57),(R u37 Z1959 37),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z761,Z4150,Z761,Z761⟩,(R u21 Z1462 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3105⟩,⟨Z956,Z1580,(R u127 Z2420 127),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,Z1614,Z2483⟩,⟨⟨Z336,Z3769,Z336,Z336⟩,(R u85 Z1158 85),Z1830,(R u60 Z2667 60)⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,Z1317,Z2011,(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z803 u12 12),Z1514,(R (R (R Z2272 u76 76) u106 106) u124 124),Z3205⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z1654,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z401,Z3871,Z401,Z401⟩,Z1194,Z1868,Z2764⟩,⟨⟨Z688,Z4057,Z688,Z688⟩,(R (R Z1364 u28 28) u155 155),Z2043,(R u57 Z2922 57)⟩,⟨Z897,Z1537,Z2365,(R u127 (R Z3262 u123 123) 127)⟩⟩,⟨⟨⟨Z157,Z3611,Z157,Z157⟩,(R u21 Z1077 21),Z1757,(R Z2615 u179 179)⟩,⟨⟨Z455,(R (R Z3924 u12 12) u76 76),Z455,Z455⟩,Z1220,(R u101 Z1932 101),Z2796⟩,⟨⟨Z731,Z4112,Z731,Z731⟩,Z1431,(R u57 (R u42 Z2067 42) 57),(R u121 Z2943 121)⟩,⟨Z928,Z1554,Z2395,Z3321⟩⟩,⟨⟨⟨Z285,Z3665,Z285,Z285⟩,(R u85 Z1111 85),Z1796,Z2650⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,(R Z1256 u17 17),(R u37 Z1969 37),(R u127 Z2840 127)⟩,⟨Z774,(R u85 Z1481 85),Z2188,(R (R Z3129 u53 53) u63 63)⟩,⟨Z967,Z1585,(R u127 Z2427 127),Z3412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
