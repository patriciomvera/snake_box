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
private def s2064109 : Store4 := (node (node (node (node (node (lf 155655) (lf 6375989319) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 15839592677) (lf 55528357437477) (lf 55528357437477)) (node (lf 91882494649641645491191824) (lf 8255135803) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 139100905971869) (lf 3244383) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1771031555610981269512) (lf 132505178546321) (lf 1771031555610981269512) (lf 1771031555610981269512)) (node (lf 26940786647049) (lf 860233) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094074917) (lf 17248821441) (lf 4094074917) (lf 4094074917)) (node (lf 35738356260897) (lf 3309947) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 10404369013426501148690) (lf 123709890977949) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094042157) (lf 13429788191944442740780) (lf 4094042157) (lf 4094042157)) (node (lf 8254890043) (lf 3227925) (lf 8254890043) (lf 8254890043)) (node (lf 178127595208776) (lf 123158187999296) (lf 178127595208776) (lf 178127595208776))) (node (node (lf 35736342732817) (lf 14967070879) (lf 35736342732817) (lf 35736342732817)) (node (lf 16040468655) (lf 62129856946225) (lf 16040468655) (lf 16040468655)) (node (lf 68723839311917) (lf 3178801) (lf 68723839311917) (lf 68723839311917)) (lf 647245))) (node (node (node (lf 2617434119) (lf 1712209) (lf 2617434119) (lf 2617434119)) (node (lf 1315106070263595045) (lf 7047012391) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 132503030849681) (lf 8389607484) (lf 132503030849681) (lf 132503030849681)) (node (lf 4362592315) (lf 3342687) (lf 4362592315) (lf 4362592315))) (node (node (lf 7674638256168252833928) (lf 573462) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 468400752277356552) (lf 62129453998121) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12617973941) (lf 3187075) (lf 12617973941) (lf 12617973941)) (node (lf 35738289143840) (lf 1376296) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 4093878299) (lf 1008927827197264028) (lf 4093878299) (lf 4093878299)) (node (lf 7315234853) (lf 139104396091597) (lf 7315234853) (lf 7315234853)) (node (lf 4501284810151336230938) (lf 3178785) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 4899528711) (lf 131956428636256) (lf 4899528711) (lf 4899528711))) (node (node (lf 10625612834976808796176) (lf 6510329888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 26941189333009) (lf 508966138500743216) (lf 26941189333009) (lf 26941189333009)) (node (lf 106115557187765) (lf 3178821) (lf 106115557187765) (lf 106115557187765)) (lf 1794255))) (node (node (node (lf 1188989885118226438) (lf 62128917192721) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3154452519) (lf 60480119652422) (lf 3154452519) (lf 3154452519)) (node (lf 132503030833297) (lf 140754468831420) (lf 132503030833297) (lf 132503030833297)) (node (lf 106115691405471) (lf 3342701) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 434195) (lf 8255168603) (lf 434195) (lf 434195)) (node (lf 128105521225897) (lf 132506789159081) (lf 128105521225897) (lf 128105521225897)) (node (lf 4228177943) (lf 3260675) (lf 4228177943) (lf 4228177943)) (node (lf 9445602264933595545776) (lf 1835104) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 52231030448159) (lf 6510338079) (lf 52231030448159) (lf 52231030448159)) (node (lf 15906349229) (lf 1957999) (lf 15906349229) (lf 15906349229)) (node (lf 35738222026805) (lf 3227941) (lf 35738222026805) (lf 35738222026805)) (lf 5436416071)) (node (node (lf 123705863954577) (lf 9445746397716005126304) (lf 123705863954577) (lf 123705863954577)) (node (lf 35737416605737) (lf 9445818464106941382832) (lf 35737416605737) (lf 35737416605737)) (node (lf 139100906021021) (lf 3162443) (lf 139100906021021) (lf 139100906021021)) (lf 893005))) (node (node (node (lf 95118293082253) (lf 132506252353743) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782919) (lf 1908841) (lf 2751782919) (lf 2751782919)) (node (lf 434227) (lf 17249050849) (lf 434227) (lf 434227)) (node (lf 12953575583) (lf 3342703) (lf 12953575583) (lf 12953575583))) (node (node (lf 188435) (lf 14967087323) (lf 188435) (lf 188435)) (node (lf 1433773) (lf 68727060930605) (lf 1433773) (lf 1433773)) (node (lf 4161060886) (lf 3178761) (lf 4161060886) (lf 4161060886)) (node (lf 9445602263833815416992) (lf 109961632350236) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 1318945) (lf 15101321435) (lf 1318945) (lf 1318945)) (node (lf 7449485359) (lf 16175194287) (lf 7449485359) (lf 7449485359)) (node (lf 68723570860061) (lf 3162411) (lf 68723570860061) (lf 68723570860061)) (lf 1044953874766045382)) (node (node (lf 123708011454609) (lf 6778806309) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416572945) (lf 811059) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557073053) (lf 3342667) (lf 106115557073053) (lf 106115557073053)) (lf 15906611405)))) (node (node (node (node (lf 17314234374) (lf 7449731143) (lf 17314234374) (lf 17314234374)) (node (lf 55528894308389) (lf 129757943210148) (lf 55528894308389) (lf 55528894308389)) (node (lf 106114751783081) (lf 1702428837122097210) (lf 106114751783081) (lf 106114751783081)) (node (lf 139100905906333) (lf 3277151) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 2951623176328392572936) (lf 6375923735) (lf 2951623176328392572936) (lf 2951623176328392572936)) (node (lf 468400752277372964) (lf 860201) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 32988906012708) (lf 141304224555201) (lf 32988906012708) (lf 32988906012708)) (node (lf 35738356162593) (lf 1179664) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 102815008792731) (lf 139103322218701) (lf 102815008792731) (lf 102815008792731)) (node (lf 7315267629) (lf 139104396091621) (lf 7315267629) (lf 7315267629)) (node (lf 4228341787) (lf 3277077) (lf 4228341787) (lf 4228341787)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279))) (node (node (lf 53328528777233) (lf 14966972575) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040452239) (lf 508967238281003088) (lf 16040452239) (lf 16040452239)) (node (lf 68723839311901) (lf 3244337) (lf 68723839311901) (lf 68723839311901)) (lf 745549))) (node (node (node (lf 4764917767) (lf 62128917192783) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 7449894983) (lf 99517413531813) (lf 99517413531813)) (node (lf 106114751766697) (lf 68727664902204) (lf 106114751766697) (lf 106114751766697)) (node (lf 4362592303) (lf 3178861) (lf 4362592303) (lf 4362592303))) (node (node (lf 188435) (lf 1835225) (lf 188435) (lf 188435)) (node (lf 101716705222821) (lf 132506789388489) (lf 101716705222821) (lf 101716705222821)) (node (lf 12349513892) (lf 3195139) (lf 12349513892) (lf 12349513892)) (node (lf 35738289045536) (lf 1474612) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 4093911069) (lf 1826911) (lf 4093911069) (lf 4093911069)) (node (lf 7315365933) (lf 139104127590605) (lf 7315365933) (lf 7315365933)) (node (lf 12819341499) (lf 3244321) (lf 12819341499) (lf 12819341499)) (node (lf 647239) (lf 138553498501216) (lf 647239) (lf 647239))) (node (node (lf 10625756967207516225564) (lf 6510215200) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 62125695688745) (lf 132507192107217) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115557187741) (lf 3227973) (lf 106115557187741) (lf 106115557187741)) (lf 14631420108))) (node (node (node (lf 1188989886728839174) (lf 101553310987325458780586000) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3154452519) (lf 60480119652390) (lf 3154452519) (lf 3154452519)) (node (lf 132504104607913) (lf 140754468700348) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953575611) (lf 3211631) (lf 12953575611) (lf 12953575611))) (node (node (lf 434205) (lf 6376087579) (lf 434205) (lf 434205)) (node (lf 8560118009301034123428) (lf 1941613) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4161159206) (lf 3293443) (lf 4161159206) (lf 4161159206)) (node (lf 9445602264933595545760) (lf 1867876) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 52231030431759) (lf 6376087583) (lf 52231030431759) (lf 52231030431759)) (node (lf 1433647) (lf 7584210991) (lf 1433647) (lf 1433647)) (node (lf 35738222026781) (lf 3260709) (lf 35738222026781) (lf 35738222026781)) (lf 7047094345)) (node (node (lf 123708011454623) (lf 827491) (lf 123708011454623) (lf 123708011454623)) (node (lf 26941055115281) (lf 9445818463007429755056) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115557138605) (lf 3195211) (lf 106115557138605) (lf 106115557138605)) (lf 630797))) (node (node (node (lf 9961593105864873598982) (lf 132505178579145) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 385063) (lf 860261) (lf 385063) (lf 385063)) (node (lf 483379) (lf 17249050817) (lf 483379) (lf 483379)) (node (lf 12819325087) (lf 3252619) (lf 12819325087) (lf 12819325087))) (node (node (lf 2080563207) (lf 14832853147) (lf 2080563207) (lf 2080563207)) (node (lf 12483674284) (lf 68726792429613) (lf 12483674284) (lf 12483674284)) (node (lf 106115288703145) (lf 3211529) (lf 106115288703145) (lf 106115288703145)) (node (lf 630857) (lf 109961766567966) (lf 630857) (lf 630857))) (node (node (lf 35736342749213) (lf 123710025195679) (lf 35736342749213) (lf 35736342749213)) (node (lf 7449468967) (lf 16040714415) (lf 7449468967) (lf 7449468967)) (node (lf 35738221977645) (lf 3244331) (lf 35738221977645) (lf 35738221977645)) (lf 972891882211819656)) (node (node (lf 1008894837821505680) (lf 7315726437) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62126769446953) (lf 8188084274) (lf 62126769446953) (lf 62126769446953)) (node (lf 139101174472861) (lf 3244369) (lf 139101174472861) (lf 139101174472861)) (lf 1695823)))) (node (node (node (node (lf 1543577607) (lf 7449862223) (lf 1543577607) (lf 1543577607)) (node (lf 1315079681447624741) (lf 15571132580) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 132503030849705) (lf 2072701) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298023808194401632412) (lf 3293535) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 2951695242168969052172) (lf 770118) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 468396903785332744) (lf 7584161893) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 103366442524836) (lf 141303419248833) (lf 103366442524836) (lf 103366442524836)) (node (lf 35738221944865) (lf 1277980) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 1286173) (lf 123709890863261) (lf 1286173) (lf 1286173)) (node (lf 4094009381) (lf 132507057823949) (lf 4094009381) (lf 4094009381)) (node (lf 8254906427) (lf 3326229) (lf 8254906427) (lf 8254906427)) (node (lf 5302198343) (lf 125357748158536) (lf 5302198343) (lf 5302198343))) (node (node (lf 53330676293661) (lf 1843297) (lf 53330676293661) (lf 53330676293661)) (node (lf 1450033) (lf 508967238281003056) (lf 1450033) (lf 1450033)) (node (lf 68723570810925) (lf 3211583) (lf 68723570810925) (lf 68723570810925)) (lf 745551))) (node (node (node (lf 4765048839) (lf 62128917192781) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 6644359207) (lf 125905692598437) (lf 125905692598437)) (node (lf 132503030833321) (lf 8389492796) (lf 132503030833321) (lf 132503030833321)) (node (lf 4362592287) (lf 3244397) (lf 4362592287) (lf 4362592287))) (node (node (lf 417811) (lf 1777864) (lf 417811) (lf 417811)) (node (lf 101716168319113) (lf 132506789388457) (lf 101716168319113) (lf 101716168319113)) (node (lf 12617949348) (lf 3227907) (lf 12617949348) (lf 12617949348)) (node (lf 35738154827808) (lf 1572928) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 4093878285) (lf 6510338139) (lf 4093878285) (lf 4093878285)) (node (lf 15906250925) (lf 1080994217999302828) (lf 15906250925) (lf 15906250925)) (node (lf 104466222637210) (lf 3178789) (lf 104466222637210) (lf 104466222637210)) (lf 581639)) (node (node (lf 106113677910173) (lf 9445746397716005191888) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737416622097) (lf 9445818464107210014896) (lf 35737416622097) (lf 35737416622097)) (node (lf 103916399665309) (lf 3293509) (lf 103916399665309) (lf 103916399665309)) (lf 663629))) (node (node (node (lf 110512261111943) (lf 101553901283135817486237712) (lf 110512261111943) (lf 110512261111943)) (node (lf 2751782919) (lf 57181181886502) (lf 2751782919) (lf 2751782919)) (node (lf 132503030800529) (lf 140753462083774) (lf 132503030800529) (lf 132503030800529)) (node (lf 106115691307167) (lf 3244399) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 151736094523410) (lf 8255135771) (lf 151736094523410) (lf 151736094523410)) (node (lf 8560118009301034107016) (lf 68727060930661) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4161159190) (lf 3326211) (lf 4161159190) (lf 4161159190)) (node (lf 9445602264933595480224) (lf 1966192) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 8191210140627843104918) (lf 6375989279) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3288719399) (lf 1648379043718479918) (lf 3288719399) (lf 3288719399)) (node (lf 68723839311931) (lf 3309861) (lf 68723839311931) (lf 68723839311931)) (lf 5436416009)) (node (node (lf 106113677893777) (lf 1876069) (lf 106113677893777) (lf 106113677893777)) (node (lf 62125695672361) (lf 1007715) (lf 62125695672361) (lf 62125695672361)) (node (lf 106115557138589) (lf 3244363) (lf 106115557138589) (lf 106115557138589)) (lf 14832771277))) (node (node (node (lf 96217938927759) (lf 132506252353741) (lf 96217938927759) (lf 96217938927759)) (node (lf 11678310534) (lf 7047258153) (lf 11678310534) (lf 11678310534)) (node (lf 417811) (lf 17248952545) (lf 417811) (lf 417811)) (node (lf 12819226783) (lf 3187075) (lf 12819226783) (lf 12819226783))) (node (node (lf 253975) (lf 122060556427418) (lf 253975) (lf 253975)) (node (lf 1417261) (lf 13429734148748914294828) (lf 1417261) (lf 1417261)) (node (lf 4228358203) (lf 3244303) (lf 4228358203) (lf 4228358203)) (node (lf 827465) (lf 109962437656616) (lf 827465) (lf 827465))) (node (node (lf 35736342749201) (lf 15101321423) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228243471) (lf 131957436039342) (lf 4228243471) (lf 4228243471)) (node (lf 68723839311925) (lf 3309867) (lf 68723839311925) (lf 68723839311925)) (lf 1044949476249747592)) (node (node (lf 1351717) (lf 7315693605) (lf 1351717) (lf 1351717)) (node (lf 62125695639569) (lf 8389615707) (lf 62125695639569) (lf 62125695639569)) (node (lf 103915996946589) (lf 3293521) (lf 103915996946589) (lf 103915996946589)) (lf 5436465223)))) (node (node (node (node (lf 4764803079) (lf 16040714383) (lf 4764803079) (lf 4764803079)) (node (lf 1315106069726691365) (lf 15839568036) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 132504104607919) (lf 8389607532) (lf 132504104607919) (lf 132504104607919)) (node (lf 1564735) (lf 3318163) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252850312) (lf 770070) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 468400752277372936) (lf 7584161865) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 103366442524836) (lf 3162371) (lf 103366442524836) (lf 103366442524836)) (node (lf 35738289143856) (lf 1294366) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 2214830107) (lf 139103322218653) (lf 2214830107) (lf 2214830107)) (node (lf 3020201997) (lf 132507057823917) (lf 3020201997) (lf 3020201997)) (node (lf 8254873627) (lf 3244315) (lf 8254873627) (lf 8254873627)) (node (lf 598087) (lf 125359358771296) (lf 598087) (lf 598087))) (node (node (lf 53330676293649) (lf 6510329936) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416622121) (lf 508967238012370992) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723570745373) (lf 3350935) (lf 68723570745373) (lf 68723570745373)) (lf 181425459019852))) (node (node (node (lf 40134925950983) (lf 62128917192777) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229469349) (lf 7449665575) (lf 125906229469349) (lf 125906229469349)) (node (lf 132504104607917) (lf 140754468831452) (lf 132504104607917) (lf 132504104607917)) (node (lf 11732417495893935505438) (lf 3309933) (lf 11732417495893935505438) (lf 11732417495893935505438))) (node (node (lf 237587) (lf 1794139) (lf 237587) (lf 237587)) (node (lf 101716705222793) (lf 128108474212521) (lf 101716705222793) (lf 101716705222793)) (node (lf 3422871575) (lf 3252619) (lf 3422871575) (lf 3422871575)) (node (lf 106115288670369) (lf 1638472) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 270233571774644236) (lf 6510338127) (lf 270233571774644236) (lf 270233571774644236)) (node (lf 15906218149) (lf 1135037413527748780) (lf 15906218149) (lf 15906218149)) (node (lf 1548349) (lf 3195173) (lf 1548349) (lf 1548349)) (lf 1646665)) (node (node (lf 123705863954589) (lf 9445746397716005191840) (lf 123705863954589) (lf 123705863954589)) (node (lf 62125695688721) (lf 9445818464107209818288) (lf 62125695688721) (lf 62125695688721)) (node (lf 139100906021045) (lf 3342661) (lf 139100906021045) (lf 139100906021045)) (lf 7315529805))) (node (node (node (lf 110512261177481) (lf 132505178595529) (lf 110512261177481) (lf 110512261177481)) (node (lf 335911) (lf 60480119423014) (lf 335911) (lf 335911)) (node (lf 8855234388183685070992) (lf 17249050865) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12953575599) (lf 3285391) (lf 12953575599) (lf 12953575599))) (node (node (lf 1237015) (lf 67076518273050) (lf 1237015) (lf 1237015)) (node (lf 163831125229612) (lf 62129722662957) (lf 163831125229612) (lf 163831125229612)) (node (lf 3355754518) (lf 3350935) (lf 3355754518) (lf 3355754518)) (node (lf 9445602264933327044768) (lf 2064508) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 8191210140627843072142) (lf 12913153249393756454942) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228259887) (lf 16175194319) (lf 4228259887) (lf 4228259887)) (node (lf 68723570860085) (lf 3326245) (lf 68723570860085) (lf 68723570860085)) (lf 468418346611163144)) (node (node (lf 123708011454621) (lf 7315693667) (lf 123708011454621) (lf 123708011454621)) (node (lf 62126769446957) (lf 1007667) (lf 62126769446957) (lf 62126769446957)) (node (lf 139101174472885) (lf 3293515) (lf 139101174472885) (lf 139101174472885)) (lf 15906513101))) (node (node (node (lf 26940249612297) (lf 132506252353737) (lf 26940249612297) (lf 26940249612297)) (node (lf 26940786663461) (lf 925801) (lf 26940786663461) (lf 26940786663461)) (node (lf 1482805) (lf 17248952513) (lf 1482805) (lf 1482805)) (node (lf 1581121) (lf 3219847) (lf 1581121) (lf 1581121))) (node (node (lf 188423) (lf 139103322218715) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 13429788193594314162220) (lf 3288703013) (lf 3288703013)) (node (lf 4094124083) (lf 3178773) (lf 4094124083) (lf 4094124083)) (node (lf 827469) (lf 109963242962996) (lf 827469) (lf 827469))) (node (node (lf 53330676293663) (lf 15101321375) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449600047) (lf 1974385) (lf 7449600047) (lf 7449600047)) (node (lf 35738221912093) (lf 3326251) (lf 35738221912093) (lf 35738221912093)) (lf 1044953874296258696)) (node (node (lf 29140078370853) (lf 486445941139456036) (lf 29140078370853) (lf 29140078370853)) (node (lf 62126769446929) (lf 8389615675) (lf 62126769446929) (lf 62126769446929)) (node (lf 139100905971885) (lf 3211615) (lf 139100905971885) (lf 139100905971885)) (lf 6376005711)))))
set_option maxRecDepth 65536 in
private def p2064109 : Prog := (q (q (q (q (q (q (q (q (w 0x16e02d818d0351 0xf360e5824f0449 0x64e0c981970175 0xf3e01e81190269) (w 0x2b609680ad0251 0x6460c881950175 0xc4a0cac2730521 0xc4a1e8c1770636)) (q (w 0xb9a1e9c31902fe 0x51c02043d5853e 0x4ec1d64147846a 0xc6418942358752) (w 0xf1e14d83c687af 0xdda085c10b0175 0x2dc0f3835d070e 0xf6e08981b087b3))) (q (q (w 0xd7e05b833706bd 0xeca1eec1810625 0x2da152c3b5054a 0x91c1ee435d86ba) (w 0x17e02f83a687bb 0xd6c1efc39b0659 0x5fc05d43e18006 0xf7c1ba417f82de)) (q (w 0xdd21efc1e70006 0x46409943e38736 0x5c40c180ba87cb 0x60e19b833482e3) (w 0x64219ac0830145 0x1b40dc81b702f2 0xcbc19680028323 0xbc40fb82ce865b)))) (q (q (q (w 0x7c418342cf85da 0x83c15481d6865f 0xcde1f080b68553 0x4ca1adc35b016d) (w 0xdd40f343e185f2 0xf9e0b480ba86eb 0x5b60be816d0175 0x5f619483270005)) (q (w 0xf9a193c18d0271 0x7dc176432982e6 0x7401343e785e2 0x5ac0bc80ba803b) (w 0x49603e8124804f 0x5320b5c107036d 0xb0c188414d8086 0xaac10f82f082f3))) (q (q (w 0x60e0c1800287d3 0x4921f5c2730525 0x9cc14a4125829e 0xe8c07e83b487db) (w 0x79c1f1836a87df 0x43c0dc436b8382 0xf4193410f82e6 0xc9e19980028373)) (q (w 0xa195c32b0005 0xd6405b40038662 0xcc61b881e6816f 0x79a199c37303cd) (w 0xde40f3435986ee 0xc0e1d0830283cf 0xcc205bc39d016d 0xe7c1a74331873a))))) (q (q (q (q (w 0xcae1cf832a869f 0xd02199c39f0665 0xe6c1a843418736 0xd4e1cb835286a3) (w 0xdb2001c3970005 0xe1c1be436d870e 0xdce1c3838486e3 0xd62193c387064d)) (q (w 0xd9c1ab4359870e 0xd161b3834486af 0xd9e0c6803d0269 0x34616680d10625) (w 0xc3a1bbc0ff0355 0x58c02d40d181a2 0x9fc17a830680b7 0x7e406782cc86f3))) (q (q (w 0xdf61888313024e 0x24e0498099066d 0x82e105820d03cd 0x4d21c2c09707d5) (w 0x1f40964387823a 0xe6e04a8136872f 0x9aa1cec1990369 0xad41bc439f841a)) (q (w 0xf8e17f83088743 0xc6c18843f182b2 0xe7618f839c87e7 0xd8608080b706c1) (w 0xfd606b80d50271 0xf8a1fbc0c10619 0x1b41ce415582aa 0xf8e0058294873b)))) (q (q (q (w 0xfae06c80d507d5 0xf8a1fcc27304fd 0x61c09943e38012 0xff613983e287f7) (w 0xc4a061c0c307ed 0x3c41ae43f7862e 0x12411b40e781ce 0xe1410182948093)) (q (w 0x80e04b8273053a 0xe3a11bc2fd060d 0xffe15e81c106da 0x26c09940cb8196) (w 0x33c188409b8316 0x100e161830e8803 0x6ca202c2c505e5 0x89a203c10f0326))) (q (q (w 0xa841de4409807a 0x5f41b481c0877b 0x6600c802886d3 0x6cc18a80e1004d) (w 0xa60c8806d0332 0x6460b080c30359 0x15a205c2d90629 0x9c2206c31501c6)) (q (w 0xbdc09a440f80ee 0x8f612c823c826b 0xb5210bc21705e1 0x66c0a640db81b6) (w 0x4240a6c0bb02da 0xac19b41118222 0x4cc04d81370312 0x49e047812682db)))))) (q (q (q (q (q (w 0x60a081c1030215 0xe6c043410b8062 0xd6c1938351007e 0x324186439b86ba) (w 0x38c10382dc8823 0x594208812281c7 0x4dc0068228840f 0x19c1354411807e)) (q (w 0x5a409344138422 0x74413341278276 0xca40c9816a882b 0x85a087c407021e) (w 0xa6c1f6416b85ae 0xfb614d83fc842f 0x43a1fcc29b07f1 0xa741c2410f863e))) (q (q (w 0xef615183bc870b 0x4f401583e3066d 0x4dc051812301ae 0xcde04b811907ca) (w 0xcdc05180c10245 0x9cc14e80970232 0xcde1b8838e853b 0x9bc138821f0459)) (q (w 0x4f409f813284df 0x35c1f08292827b 0xdfc12b40d981b2 0x8a2199c333027f) (w 0x47409b4371838e 0xcfc01a438f8072 0x2fc04443e182fa 0xe401f83e087fb)))) (q (q (q (w 0x8741228270880f 0x5860b08308882f 0xce220cc10b03cd 0xc9c1aa433982fa) (w 0x5dc1d54087810e 0xea411a83da8837 0xe5c1fc43db833e 0xecc0bb83f30566)) (q (w 0x83e107836a883b 0x16413583cd041a 0x38416681b504ea 0x8bc1da82dd0172) (w 0x5e420e40e183d6 0xec20bcc1770636 0x5dc0f5823f01c2 0x1d40da40e183f2))) (q (q (w 0xb9411a80e507de 0x67c13282490252 0xbe41494075876a 0x6c411a8097026e) (w 0x45a124c177033e 0x3341be80bb024e 0xe9c01e8249035e 0xa7c0bb807300f2)) (q (w 0xe5c0514079876a 0x6d411a80e5012e 0x1d41d880790366 0xacc0fc8177033e) (w 0x7a416d83b5053e 0xfcc18d82d101c2 0x1d60bc83d102ee 0x7ac1318409074d))))) (q (q (q (q (w 0x1d418a824b0472 0xfcc1e881f90636 0x944113407582ee 0x33c0964079807a) (w 0x1d40c9817707e6 0x6641e783a680eb 0x21c09140cd830e 0x33e01583e0810f)) (q (w 0x386127824d06e9 0x71401781bb07bd 0x25c1f241178392 0x5e615c83d882ef) (w 0x420cfc097014d 0xfc11440118672 0x1f409141af839a 0x20407880a883d3))) (q (q (w 0x2640e6821681e3 0x8e613e812283f3 0xc52124c00d0305 0xfb411442638642) (w 0xae604b838e8527 0xb3610281ff05cd 0x89c112800b019d 0x6ac02581a6819f)) (q (w 0xb961b781c085bb 0x73405380050451 0x73414940998132 0x77410f822a8527) (w 0xbf418441dd83be 0xb9e1c1825683bf 0xce604b838f07bd 0x2921bec00d0149)))) (q (q (q (w 0x25c1c1c19f07fa 0x4fa1cbc32706aa 0xc4a09fc2010656 0xc8e191824702f6) (w 0xe941db831907b9 0xeda1e8c3ab0762 0x28a03ac3ab00ea 0x7141ef43dd8112)) (q (w 0xd6c04080a2838b 0xbd404f827e87db 0x69408d81490266 0xbea0a4c0e70346) (w 0x9e41ae81a70282 0x2a40488131025e 0x3c415f8149014e 0x3c603a83ac8153))) (q (q (w 0x42074c0e906b5 0x3ac1ad4025804a 0x3cc07440eb81ea 0x35400880a481d3) (w 0x3ce196835b01d2 0x4be17f81590615 0x28a012c025014d 0xd6a049c09301e6)) (q (w 0x5b20a0c0a30122 0x7841b44149812e 0x4f407580a282b3 0x68e04880a282db) (w 0x5020d3c0f30281 0x48c0ad815101ce 0x37400d41418232 0xbec14582e28037))))))) (q (q (q (q (q (q (w 0xe6c01181450202 0x7cc01280d90142 0x1ac1b481ed03e2 0xd2c08c807f0292) (w 0x5dc00d809706c6 0xcb419e803302b2 0x30409e80f28047 0x25c01180a30246)) (q (w 0x20c14e40238232 0x522011c02300d7 0xc3203fc14100fe 0xd6a050c36903e2) (w 0x71c01140c181ae 0x8e01f803d0072 0x1040088061009d 0xf41b481e3072e))) (q (q (w 0xfc01c832d068e 0x89401180f08083 0xb541c240d9844e 0xbea06ec1830732) (w 0x27c13c8133028a 0x124185409f8236 0xce405182fd04fa 0xfc11281cb012e)) (q (w 0x40606781bf044e 0x89206ec3eb01b9 0x3140204141838e 0xda4051835b03e6) (w 0xb74098818b0312 0x3c401f8039065a 0xe5a020c227019e 0xfc01c80f90022)))) (q (q (q (w 0x89401181410082 0x50c0274041844e 0x3a408d813d0266 0xe5c04b8011003e) (w 0x7e196836903e6 0x894011804101e1 0xbf40244041844e 0x59c1ee404983be)) (q (w 0x45c00f80a1012e 0x8c06780410092 0xe41938355044a 0xfb2020c227007e) (w 0xb74098818b0312 0x33c020832d01e2 0xe401f82250046 0x27c1fc4117844e))) (q (q (w 0xfac07a82e106b6 0x27e19680dd070a 0x54c0d480470151 0x3ec07380110312) (w 0x60c1c8832701f2 0x1040de81bf01b2 0xfc1128023019e 0x11e08b82270072)) (q (w 0x4cc054c2f7060d 0x3cc04880d704fa 0x3ac07480e706c2 0x11c1f881010186) (w 0xcb41938041037a 0x8c01f8039019e 0x892011c227044a 0x7b41334041882a))))) (q (q (q (q (w 0x894005802b06d2 0x1060118041044e 0x27c0cf404780d6 0x99c03181fd0022) (w 0x8c0de80cf04d2 0x2c023802b0082 0xf22011c227044a 0x712020c319062e)) (q (w 0xa02023c1bb0392 0x42a04fc2c30556 0x11c0f382290076 0x95412980310376) (w 0x30e003837c8077 0x8a400480050149 0xc8c1d240a58186 0x366196838c8187))) (q (q (w 0x7b406ec1f105d1 0x94c166803b06d6 0x82c06e81e68077 0xc6c18c83c081bb) (w 0x30e06183b081d7 0xc4196832700fd 0x4da03fc1190822 0x46401e80f3812e)) (q (w 0xa5c06f82d481eb 0xb940e3809702ee 0x3e61cc81e503c6 0x814080c097052d) (w 0xe2412b81178402 0x5060758314827b 0x5041e182630795 0x5dc14b818705a2)))) (q (q (q (w 0x78c17281c7012e 0x3d4085824b027a 0x464208802300fe 0x3ce11180f2827b) (w 0xe7c17480fd00d1 0x5dc14b80df05aa 0x7c403f80f3012e 0x94412780e103da)) (q (w 0xcb41cc8349027a 0xcc018810b02fa 0x1ac08c84110046 0x79c16682bc80d7) (w 0x77c103830d03e2 0xe440ae815501ce 0x25c090816c80ff 0xc419680f903be))) (q (q (w 0x3ce08c84110216 0x55c07481a306b9 0x81c18680690242 0x95c0f681f104d6) (w 0x45c1c4811903ce 0xd2403f80f501e6 0x42c0be8327065a 0x1ac01980230062)) (q (w 0xf9203fc1190822 0xd74048833501ae 0xc40ab8165064e 0x104403f80830246) (w 0xed2035c06b0232 0xd5203fc3b104de 0x75c1c181c106da 0x7fc11480050012)))))) (q (q (q (q (q (w 0x2411440058402 0xd540e4800f0706 0x16002835906d6 0x26129825507be) (w 0x60a041c039070d 0x25c0dc4091871e 0x1c1c140e981e2 0x8a207ac09501e7)) (q (w 0xcac01f809501e6 0x25c04840f3869e 0x78c172835701ea 0x3e6111837101eb) (w 0xb4417c83fb0629 0x3f604b8101052a 0x52417480c90145 0x10417c81d501f6))) (q (q (w 0x25c07e82950706 0xd3403580230496 0x8a401f802b02fa 0x8a4015803f06d2) (w 0x1ac01181e301f2 0xdfc15c80f28083 0x1ac011804104ae 0x8c03580e9022e)) (q (w 0x3d41734041876e 0x7341b8838f0006 0x92c07e8223012e 0x80407e400381d6) (w 0x3a412580eb0006 0x8c03583050082 0x3a608d82fa8007 0xb5417c80df0265)))) (q (q (q (w 0x37e04b8101052a 0x6ec008806304d5 0x93412781e703da 0x2441f080230006) (w 0x6bc0be834d0706 0xe04b806b071e 0x79c008c1ed04d5 0x18e1f0818300ca)) (q (w 0x3a2044c0c90111 0x59c15e409185fe 0xaa417a83070612 0x71c007838b07c6) (w 0xdac198818306e2 0x12c186400f83ce 0x3c0f681f104d6 0x8c126824f005e))) (q (q (w 0xdc40158034801f 0x12e0f3836b068a 0x29404c835307f9 0x1ac01a83e10686) (w 0x3e00780998572 0xe9a064c003076e 0x63a039c3b100e6 0x37c1f8813305a6)) (q (w 0x40414a820505f2 0x3d412b40df812e 0x32406f8201038e 0x3cc1c9837f06ca) (w 0x6bc03583e10046 0x92064c097071e 0x7cc0288053003e 0x2409c837103da))))) (q (q (q (q (w 0x1ac1f08023007a 0x32404b838f035e 0x28a001c003076e 0x39c04482dd0262) (w 0x5f41938229069a 0xbdc12b84110402 0x77c184830d06fe 0x16c1f8816301e6)) (q (w 0xc0358023005e 0x18a004c099001e 0x9ac0f6802f000a 0x934127806b00ca) (w 0xc00480410046 0x49418640038132 0x9b2002c2b506f2 0xc7403f4009845a))) (q (q (w 0x304053400f876a 0x1c08d81390102 0xd042088095014a 0x8a415c803507c2) (w 0x1e001806b080e 0x9dc15d8091034d 0x59c185401f865a 0x4bc13f809305ea)) (q (w 0xdd200fc0a5003e 0xcb40df827d046e 0x1c0de802f003e 0x9600182030006) (w 0x9f401280a90821 0x1c0de802f003e 0x419c40078006 0x40fc832c8003)))) (q (q (q (w 0x6127824d01c2 0x80c0fc81bf0671 0x6fc000401f8006 0xeda000c0030046) (w 0xb441c24007800e 0x10040964025862a 0x6740cd817f0176 0x7c12983a7004a)) (q (w 0x1ac1d583b10632 0x400180230496 0xe1d48001800e 0x212003c01703b5) (w 0xad41d0830d018a 0xf6c16c8328803f 0x7c1da831f062a 0x6640df837506a2))) (q (q (w 0x47c1d683b7074e 0x92c000824f049a 0x6cc0b48102803f 0x1cc0cc8321036e) (w 0x8d41d683a70762 0xc000801f0047 0xbc0e6832c803f 0xf40df83750452)) (q (w 0x960878077074a 0xec401280050769 0x411a83ad076e 0x7c129825504a2) (w 0x6fc2088418803f 0x93c012c3ab0232 0x7aa020c01f049a 0x3c20b82d70482)))))))) (q (q (q (q (q (q (q (w 0x95a007c3b1076a 0xad4171823703fe 0x42c1d28389001e 0xc5420882d10066) (w 0x1cc0cc83210232 0xedc1d383b10756 0x106020801f0496 0x10412a82530049)) (q (w 0x104200fc01f075a 0x14608580418232 0x14e135839f041d 0x4ec1d9808f0255) (w 0x1ae00f800300b7 0xc541ce82d9004d 0x1fe0cc831f0226 0x34c17f81f102f1))) (q (q (w 0x53c0138309061a 0x1a4077835c8103 0x21c06e834b02ae 0x81c085832d064e) (w 0xed402981190082 0xcc01883a500fe 0x41db83ab074e 0x944127824d0006)) (q (w 0xb1c0c940898496 0x44c156831505da 0x1dc19083b5001e 0x2ac142400f8762) (w 0x21c0a781b50162 0x1040cc8029040e 0xeac00083a70232 0xecc1d880770642)))) (q (q (q (w 0x6d2014c3b70006 0xec04080e5019a 0x3c014825504a6 0xcc01883a500ee) (w 0xecc1d883ab0642 0x224001824b076e 0x21a007c01f00d6 0x2fc06e401f840e)) (q (w 0x104091810b010e 0xa601880010232 0xab404682c70505 0x3e00783ac8077) (w 0xed410680e507a9 0x1fc07082d1036a 0xcb418a817b00da 0xc40208199074a))) (q (q (w 0xc1403a83a70066 0x944125831b0006 0xcc03a406b801e 0x3c03583050186) (w 0x674205400f875a 0x1b6094806b82fe 0xfd203ac0510755 0x20c0d5832d007e)) (q (w 0x6441ae40778316 0x7b403a81e680ff 0x7a03ac24d049e 0x57402080310232) (w 0x41db80250756 0x1fa00fc24d049e 0x7a4141402582aa 0x1fe18482b305ee))))) (q (q (q (q (w 0x18a012c0770049 0xae114802b007e 0xbec18182bb0619 0x684146835d0096) (w 0x20c1c7818b0312 0xd641a08035023a 0x194126824f01c2 0x18e20382290097)) (q (w 0x4d203bc15d0619 0x206197830d0342 0xedc012806500c5 0x93412780e106b2) (w 0x2060f8808080c7 0xc22044c2f70245 0x2361d583b702ba 0xedc03284070101))) (q (q (w 0x47c03181ed04d6 0x6940144063801e 0x7a014c05101ba 0x4e200fc00f00c6) (w 0xcfc00680b70316 0xbea006c03507c2 0xb6016838f051a 0x6e404182490451)) (q (w 0xccc0f3818d007a 0xe041b98024806b 0xd9c20382570102 0xcbc18682f702c6) (w 0x960f881e303c2 0xa42031c2af0509 0x101c0b1830905ea 0x3c10082050452)))) (q (q (q (w 0x8a4016800c8103 0x77c0b08163080e 0x7c04080350462 0x940078155023e) (w 0xedc08f801f001e 0x48c13e8086801b 0x46403b815d040e 0x41d580310082)) (q (w 0x361db800f001a 0xbdc03b815d0471 0xc2200fc08d0756 0x104c1d140258112) (w 0x76c1588017076a 0x12c135820903b2 0x8ac015811f0386 0x47c132824f049a))) (q (q (w 0x80410281948057 0x9fc15b835a805b 0x4ac0bf807d01a6 0xbec196811b0252) (w 0xed4018c2730526 0x94c11883a700da 0xc64125802d006a 0xac1e8802f0762)) (q (w 0xc0df81bd075e 0x3c08f800d060a 0xd74069817e8097 0x20615982b70622) (w 0x13c17480610425 0x21406380c5017e 0xdec1a6808104fe 0xcb40be83270236)))))) (q (q (q (q (q (w 0x4139829305f6 0xbc0df81bd023e 0xbc416c817e80c3 0x20e0ee80af015a) (w 0x1841da82b1043e 0x6f41d780030386 0x2161d8802d0632 0x65410b806101b5)) (q (w 0x8a401f832d072a 0xd41188233010a 0xc64017804b005a 0xc1401583b107a2) (w 0x6fc001800d023e 0xae00781bd075e 0x1941d281810259 0xecc047800d00a6))) (q (q (w 0x93412780030056 0xb0c141402d801e 0x6e409f404b855a 0x7c417181cd051e) (w 0x14e007803503da 0x78c0e6837106d1 0x7aa029c22300a6 0xc5416d82870596)) (q (w 0x8bc096817f033a 0xe9c196838104ae 0x14c114803d007e 0xbc1d883190496) (w 0x12c1da802d07a2 0xc01583b3011e 0x14e08f800d060a 0x3dc01f80d90581)))) (q (q (q (w 0x814166822905c6 0x14c0f0820103fe 0xed401683d1005e 0x3c1d9808f0096) (w 0xc08f800d060a 0x94c01a402b8056 0x134010402d84aa 0xddc07f801b035a)) (q (w 0xc5407180568037 0x1032010c0bb0336 0x67418a4035833a 0xebc04f83b48097) (w 0x6fc0dd83b30052 0x9ac1d5805103ce 0xa6127824d00ea 0x1361d280330755))) (q (q (w 0x1bc0d4818d074d 0x53c0fb827100b2 0xc641eb830f01a2 0x1bc137804d048e) (w 0x9d40df802d074e 0x13412383190496 0x12c0b8402d8762 0x9c410482e305a2)) (q (w 0x12e123831900de 0x1460c683cf0755 0x100c1d3804b0769 0xf5c18782b300a2) (w 0xc64125802d0766 0xa41d8804d048e 0x36006800f0056 0xfda007c0350041))))) (q (q (q (q (w 0xc4a010c31700d6 0x2ea014c31902e2 0x16a015c105021a 0x16408783b5000a) (w 0xeb4078823504d2 0x1600180010756 0xebc1da82b103b1 0x1a410481d10422)) (q (w 0x8ac001826904ce 0xcb41a581c304ca 0xf401c82250066 0x160028041044e) (w 0x7441d18007075d 0x9a413380670412 0x8940e182650456 0x160068003000a))) (q (q (w 0x5fc01582d905dd 0xc3c18881f502de 0x102401140078592 0x3400080030756) (w 0x23c0314023800a 0x7c40e58374805b 0x58c024832d061a 0xfc01c8225019e)) (q (w 0x1060068023044e 0x1c40d680ff0745 0xf5c007814f00b2 0xed418c825f07a6) (w 0x3c02c804e8093 0xfe405e815f018e 0x51c04d808106b6 0xc41ba82f70602)))) (q (q (q (w 0xc61a3806d037e 0xebc018802d0765 0x90c0f581fb038e 0xc9c1da8049047e) (w 0x97c001806d065a 0xedc1e88319074e 0xe401b83ab0082 0x89c01e8225007e)) (q (w 0x1400683b10046 0x8641588082805b 0x8fc0e381eb075e 0x97c1da80070042) (w 0x1e18c81c3074e 0x164038801b0745 0x22c096401b874e 0x6c01a800f02fe))) (q (q (w 0x7ac0fd81c70026 0xb7c024823f0486 0xcac19e833b000e 0x97c0018001065a) (w 0xf4418c83ab074e 0xe401b8041076e 0x89c01e8225007e 0x1400683b10046)) (q (w 0x141d84001805a 0x10c08181b4800f 0x15401a804d004e 0xe9c03980cd04be) (w 0x89c1908037007a 0x47c002800d075a 0xe00180070002 0x1dc02381f10381))))))) (q (q (q (q (q (q (w 0x77c182811f003e 0x2c085836f02ba 0xc1138039044a 0xa2001c00d0002) (w 0xedc18c8247006a 0x1bc12f80370006 0xe9c0038033074a 0x340008227007a)) (q (w 0xb6408283e88003 0x1616282828007 0x72003c19b0055 0xaac002400b8212) (w 0xe18e8002800b 0xb5c0b580070629 0x3603283a4800f 0x2007c06f04e1))) (q (q (w 0xa02009c3b30536 0x4c16180010532 0xa6c15083c48037 0x414f83b4803b) (w 0x1a00dc01b003f 0xa841df40078562 0x8e15083ae8043 0x48a013c325081d)) (q (w 0x65c0c2402982ba 0xa2015c14b0172 0x86c202402d8232 0x35c0f783d88063) (w 0x5540d681a9061a 0xaac01840358322 0xde00d83b68063 0x1da01cc1630141)))) (q (q (q (w 0x8da01fc15d00fe 0x1060f181df0196 0x3e120825b001d 0xeaa013c241004d) (w 0xb1c01980bb024e 0xea4001811305e6 0xa6401383a50546 0xe12c831d043e)) (q (w 0x9e01781af0071 0x3e1d3800f0749 0xf40dc82890451 0x73c0008027001e) (w 0x9d400f831d043e 0x400f8003075a 0xeb2001c01b076e 0x1f408983ab005a))) (q (q (w 0x7a002c005011e 0x5ac0f5400f863a 0x7c00082990062 0x6aa013c00f0006) (w 0x1c0c383a700ba 0xe8c16b825d062a 0x45400281eb075a 0x7c01380e50226)) (q (w 0xea400780370006 0xe00980010546 0x411b827b0081 0xef401d801c800b) (w 0xa8420483ba800f 0x92c12f80030002 0xedc01483ac801f 0x1f404780210232))))) (q (q (q (q (w 0xef414c801b050a 0xc7418a8193003a 0x40018007001e 0x4e15083b8800f) (w 0x8ec00440278066 0x90401340298006 0xa041758029047a 0xef414c808f0042)) (q (w 0x1c16b81eb003a 0xc740008003001e 0x400e8299050a 0x87400440078006) (w 0xc0078007063a 0x23c01980208013 0x2412280130506 0xef400e8007058a))) (q (q (w 0xed400180010532 0x1c15383ae800f 0x8da003c0010006 0x261c881e7057a) (w 0xeaa007c03504d5 0x7c41ff40138652 0x81c012830d04fa 0xcdc15e401d8232)) (q (w 0xeaa010c1ef042a 0x9ec1b5402582ea 0x4da013c32f060e 0x8a401382f70512) (w 0x22c1d540278002 0xb60b983aa8053 0xeaa017c13b0755 0x4441d54031821e)))) (q (q (q (w 0xe60a683aa806b 0xee18f81070361 0x101c113824f004d 0x2d41d44027806e) (w 0xd400c8038807b 0x17c1d8400b8016 0x3600683b08033 0xea201ac0670761)) (q (w 0xd41d140398562 0xee0cb803a806b 0xea2002c005006d 0x44c1d440298052) (w 0xbe01783a88083 0xea200bc0170751 0x2cc1d44015802a 0x7fc0ef800e8087))) (q (q (w 0x6c2007c26904d6 0xa40c94047805e 0x2a40e980208053 0x6ac07680d50266) (w 0x7fc004835f0316 0x9a4008819104d6 0x8c000400982aa 0xa9401f80368023)) (q (w 0xdaa010c0010532 0x1403b83cd03e2 0xa6c16f81cf006e 0x4401080010762) (w 0x2a010c3ad000e 0x6401a8221002e 0x9d41d8800900b2 0x14013400b85be)))))) (q (q (q (w 0x73c0058005878e 0x6c1db804505be 0x7c00080210022 0x3400483b08017) (w 0x261db82df04ea 0x140b18065001d 0xb7c0e78009078e 0x7c005801b076e)) (q (w 0xeb400080210022 0xe9a001c0110006 0x7403c814f073a 0xdc01983b1074a) (w 0x10400882df039e 0x272002c003003e 0xec01e8043002a 0x12004c0410072))) (q (q (w 0xa40044005800e 0xbc18f8041008e 0x884130807a800f 0xf9c17883e903d6) (w 0xac16c840b059e 0xc7c0b580310026 0x1c01680250836 0x1401c8041005e)) (w 0xe0088003003e 0x182a30001 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2064109 : (runProg 5 (evenMask 217) (s2064109,get4 s2064109 0) p2064109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h12 h28 h44 h46 h63 h64 h76 h106 h123 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have u27 := (R (R (R Z3924 u12 12) u76 76) u91 91)
  have u43 := (R (R (R Z3930 u12 12) u76 76) u107 107)
  have u51 := (R (R (R Z3933 u12 12) u76 76) u115 115)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u34 := (R (R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u10 := (R (R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58) u170 170)
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u74 := (R u10 Z459 10)
  have u98 := (R u34 Z1712 34)
  have good : Claims4 f s2064109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1969 37),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,(R (R (R Z2588 u98 98) u113 113) u122 122),Z896,Z896⟩,⟨Z1206,(R u57 Z3124 57),Z1206,Z1206⟩,⟨Z1545,Z3753,Z1545,Z1545⟩⟩,⟨⟨(R Z374 u136 136),Z2056,(R Z374 u136 136),(R Z374 u136 136)⟩,⟨Z1001,(R u60 (R u51 Z2655 51) 60),Z1001,Z1001⟩,⟨(R u10 Z1305 10),(R u127 Z3300 127),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z1609,Z3871,Z1609,Z1609⟩⟩,⟨⟨(R Z644 u5 5),Z2359,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1078 21),(R Z2778 u53 53),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),Z3415,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u34 (R (R Z1735 u2 2) u33 33) 34),Z4070,(R u34 (R (R Z1735 u2 2) u33 33) 34),(R u34 (R (R Z1735 u2 2) u33 33) 34)⟩⟩,⟨⟨Z791,(R u127 Z2424 127),Z791,Z791⟩,⟨(R u85 Z1159 85),Z2863,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1515,Z3545,Z1515,Z1515⟩,(R u37 Z1873 37)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2011,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z908 u2 2) u17 17),(R u51 Z2604 51),(R (R Z908 u2 2) u17 17),(R (R Z908 u2 2) u17 17)⟩,⟨Z1218,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z1218,Z1218⟩,⟨(R u27 Z1554 27),Z3757,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨Z405,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z405,Z405⟩,⟨(R (R Z1015 u28 28) u148 148),Z2666,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),Z3318,(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z1337 u74 74) u89 89) u122 122)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3922 u12 12) u76 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u10 Z677 10),(R Z2377 u106 106),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u21 Z1083 21),Z2793,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1470 u157 157),Z3469,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u43 Z1774 43),Z4137,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩,⟨⟨(R Z798 u12 12),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1188,(R (R Z2885 u64 64) u184 184),Z1188,Z1188⟩,⟨Z1527,Z3632,Z1527,Z1527⟩,(R u101 Z1895 101)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z2031,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u27 Z941 27),(R (R (R u51 Z2615 51) u59 59) u179 179),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1224,(R (R Z3206 u122 122) u125 125),Z1224,Z1224⟩,⟨Z1582,Z3817,Z1582,Z1582⟩⟩,⟨⟨(R u42 (R u10 Z469 10) 42),(R u37 Z2290 37),(R u42 (R u10 Z469 10) 42),(R u42 (R u10 Z469 10) 42)⟩,⟨Z1033,Z2692,Z1033,Z1033⟩,⟨(R u27 Z1358 27),Z3323,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z1654,(R (R Z3931 u12 12) u76 76),Z1654,Z1654⟩⟩,⟨⟨Z734,(R u43 Z2389 43),Z734,Z734⟩,⟨(R u85 Z1111 85),Z2806,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1501,Z3491,Z1501,Z1501⟩,(R u34 Z1819 34)⟩,⟨⟨Z812,Z2485,Z812,Z812⟩,⟨Z1193,Z2910,Z1193,Z1193⟩,⟨Z1536,Z3661,Z1536,Z1536⟩,(R u37 (R u34 Z1911 34) 37)⟩⟩,⟨⟨⟨Z287,Z2045,Z287,Z287⟩,⟨(R u51 Z946 51),Z2647,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u127 Z3293 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u127 Z1589 127),Z3825,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R u101 Z2304 101),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u85 Z1060 85),Z2768,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3351,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z1658,Z3949,Z1658,Z1658⟩⟩,⟨⟨Z777,(R u127 Z2411 127),Z777,Z777⟩,⟨(R u21 Z1133 21),(R u127 Z2841 127),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1510,Z3517,Z1510,Z1510⟩,(R Z1865 u98 98)⟩,⟨⟨Z823,(R u34 Z2551 34),Z823,Z823⟩,⟨Z1199,(R u57 Z2927 57),Z1199,Z1199⟩,⟨Z1540,Z3670,Z1540,Z1540⟩,(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u37 Z1970 37),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z898,(R (R Z2590 u98 98) u113 113),Z898,Z898⟩,⟨Z1213,(R (R Z3129 u53 53) u63 63),Z1213,Z1213⟩,⟨Z1546,Z3754,Z1546,Z1546⟩⟩,⟨⟨(R Z375 u136 136),(R u43 Z2188 43),(R Z375 u136 136),(R Z375 u136 136)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u60 (R u51 Z2656 51) 60),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3306,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1614,(R (R Z3895 u12 12) u76 76),Z1614,Z1614⟩⟩,⟨⟨Z647,Z2369,Z647,Z647⟩,⟨(R u21 Z1080 21),Z2790,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u21 Z1461 21),Z3417,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1765,Z4077,Z1765,Z1765⟩⟩,⟨⟨Z792,(R u127 Z2428 127),Z792,Z792⟩,⟨(R u85 Z1171 85),(R (R Z2880 u64 64) u184 184),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1516,Z3547,Z1516,Z1516⟩,(R u37 Z1875 37)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2019,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,(R u51 Z2606 51),Z920,Z920⟩,⟨Z1219,(R (R (R Z3183 u46 46) u58 58) u190 190),Z1219,Z1219⟩,⟨(R u27 Z1558 27),Z3810,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R (R Z2272 u76 76) u106 106) u107 107) u124 124),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1026,Z2685,Z1026,Z1026⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),Z3319,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z1338 u74 74) u89 89) u122 122)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3923 u12 12) u76 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u10 Z683 10),Z2382,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u21 Z1085 21),Z2796,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z3471,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u51 (R u43 Z1782 43) 51),Z4139,(R u51 (R u43 Z1782 43) 51),(R u51 (R u43 Z1782 43) 51)⟩⟩,⟨⟨(R Z800 u12 12),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1189,Z2888,Z1189,Z1189⟩,⟨Z1529,Z3635,Z1529,Z1529⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z2033,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u51 Z943 51),(R (R (R u51 Z2616 51) u59 59) u179 179),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1226,(R (R Z3207 u122 122) u125 125),Z1226,Z1226⟩,⟨(R u127 Z1583 127),Z3820,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R u42 (R u10 Z478 10) 42),(R u37 Z2291 37),(R u42 (R u10 Z478 10) 42),(R u42 (R u10 Z478 10) 42)⟩,⟨Z1037,Z2753,Z1037,Z1037⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3325,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z1655,(R (R Z3932 u12 12) u76 76),Z1655,Z1655⟩⟩,⟨⟨Z744,(R u43 Z2395 43),Z744,Z744⟩,⟨Z1129,(R u51 Z2813 51),Z1129,Z1129⟩,⟨Z1503,Z3493,Z1503,Z1503⟩,(R u34 Z1830 34)⟩,⟨⟨Z813,(R u57 (R u51 Z2490 51) 57),Z813,Z813⟩,⟨Z1194,Z2911,Z1194,Z1194⟩,⟨Z1537,Z3663,Z1537,Z1537⟩,(R u37 (R u34 Z1912 34) 37)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z2049,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u51 (R u27 Z954 27) 51),(R u60 (R u51 Z2649 51) 60),(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u127 Z3294 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u127 Z1595 127),Z3854,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨(R u43 Z530 43),(R u101 Z2311 101),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2771,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1431,Z3352,Z1431,Z1431⟩,⟨(R u42 (R u34 Z1723 34) 42),Z3969,(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩⟩,⟨⟨Z780,Z2412,Z780,Z780⟩,⟨(R u21 Z1142 21),(R u127 Z2852 127),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1511,Z3521,Z1511,Z1511⟩,(R Z1866 u98 98)⟩,⟨⟨(R Z825 u76 76),(R u34 Z2553 34),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1200,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z1200,Z1200⟩,⟨Z1542,Z3691,Z1542,Z1542⟩,Z1958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R u37 Z1972 37),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z904 u2 2) u17 17),(R (R (R Z2591 u98 98) u113 113) u122 122),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1215,Z3158,Z1215,Z1215⟩,⟨Z1550,Z3755,Z1550,Z1550⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u60 Z2658 60),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R Z1335 u74 74) u89 89),Z3310,(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z1620,(R (R Z3918 u12 12) u76 76),Z1620,Z1620⟩⟩,⟨⟨Z671,Z2370,Z671,Z671⟩,⟨(R u21 Z1081 21),Z2791,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1462 21),Z3420,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u43 Z1770 43),Z4106,(R u43 Z1770 43),(R u43 Z1770 43)⟩⟩,⟨⟨Z793,Z2435,Z793,Z793⟩,⟨Z1182,(R (R Z2881 u64 64) u184 184),Z1182,Z1182⟩,⟨Z1518,Z3608,Z1518,Z1518⟩,(R u37 Z1879 37)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2025,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,(R u51 Z2610 51),Z922,Z922⟩,⟨Z1221,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z1221,Z1221⟩,⟨(R u27 Z1559 27),Z3813,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R (R (R Z2273 u76 76) u106 106) u107 107) u124 124),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1029,Z2686,Z1029,Z1029⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z3321,(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3925 u12 12) u76 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u10 Z688 10),(R u43 Z2383 43),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u85 Z1106 85),(R Z2802 u117 117),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3488,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u51 (R u43 Z1785 43) 51)⟩,⟨⟨Z806,Z2482,Z806,Z806⟩,⟨Z1190,Z2907,Z1190,Z1190⟩,⟨Z1532,Z3639,Z1532,Z1532⟩,(R u37 (R u34 Z1906 34) 37)⟩⟩,⟨⟨⟨Z177,Z2034,Z177,Z177⟩,⟨(R u27 Z944 27),(R (R (R u51 Z2618 51) u59 59) u179 179),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1227,(R u127 (R Z3261 u125 125) 127),Z1227,Z1227⟩,⟨Z1587,Z3821,Z1587,Z1587⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u12 12),(R u37 Z2296 37),(R (R u10 (R Z480 u2 2) 10) u12 12),(R (R u10 (R Z480 u2 2) 10) u12 12)⟩,⟨Z1041,Z2764,Z1041,Z1041⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3327,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨Z1656,(R (R Z3936 u12 12) u76 76),Z1656,Z1656⟩⟩,⟨⟨Z773,(R u43 Z2400 43),Z773,Z773⟩,⟨(R u21 Z1130 21),(R (R Z2830 u53 53) u63 63),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1504,Z3495,Z1504,Z1504⟩,(R u34 Z1831 34)⟩,⟨⟨Z817,Z2541,Z817,Z817⟩,⟨Z1195,(R u57 Z2923 57),Z1195,Z1195⟩,⟨Z1538,Z3665,Z1538,Z1538⟩,(R u101 Z1933 101)⟩⟩,⟨⟨⟨Z334,Z2051,Z334,Z334⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u51 Z2651 51),(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u127 Z3298 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u127 Z1599 127),Z3866,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z2325 u105 105) u125 125),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1076,(R Z2776 u53 53),Z1076,Z1076⟩,⟨(R u21 Z1449 21),Z3385,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u42 (R u34 Z1726 34) 42),Z4022,(R u42 (R u34 Z1726 34) 42),(R u42 (R u34 Z1726 34) 42)⟩⟩,⟨⟨Z785,(R u127 Z2416 127),Z785,Z785⟩,⟨(R u21 Z1143 21),(R (R Z2855 u115 115) u117 117),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1513,Z3524,Z1513,Z1513⟩,(R Z1867 u98 98)⟩,⟨⟨Z883,(R u34 Z2560 34),Z883,Z883⟩,⟨Z1201,(R u57 Z3111 57),Z1201,Z1201⟩,⟨Z1543,Z3694,Z1543,Z1543⟩,(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u101 Z2000 101),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z906 u2 2) u17 17),(R (R (R Z2592 u98 98) u113 113) u122 122),(R (R Z906 u2 2) u17 17),(R (R Z906 u2 2) u17 17)⟩,⟨Z1217,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z1217,Z1217⟩,⟨Z1553,Z3756,Z1553,Z1553⟩⟩,⟨⟨Z404,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z404,Z404⟩,⟨(R (R Z1014 u28 28) u148 148),(R u60 Z2664 60),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3317,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3919 u12 12) u76 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u10 Z672 10),Z2371,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u21 Z1082 21),Z2792,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u21 Z1467 21),Z3445,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u51 (R u43 Z1773 43) 51),Z4133,(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩⟩,⟨⟨Z797,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z797,Z797⟩,⟨Z1187,(R (R Z2884 u64 64) u184 184),Z1187,Z1187⟩,⟨Z1520,Z3613,Z1520,Z1520⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨⟨Z151,Z2028,Z151,Z151⟩,⟨Z924,(R u51 Z2613 51),Z924,Z924⟩,⟨Z1223,(R (R Z3205 u122 122) u125 125),Z1223,Z1223⟩,⟨(R Z1577 u63 63),Z3816,(R Z1577 u63 63),(R Z1577 u63 63)⟩⟩,⟨⟨(R u42 (R u10 Z466 10) 42),Z2276,(R u42 (R u10 Z466 10) 42),(R u42 (R u10 Z466 10) 42)⟩,⟨Z1032,Z2689,Z1032,Z1032⟩,⟨(R u27 Z1355 27),Z3322,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z1649,(R (R Z3928 u12 12) u76 76),Z1649,Z1649⟩⟩,⟨⟨(R (R Z695 u46 46) u142 142),(R u43 Z2387 43),(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,⟨(R u85 Z1109 85),(R Z2804 u117 117),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1500,Z3489,Z1500,Z1500⟩,Z1818⟩,⟨⟨Z807,Z2484,Z807,Z807⟩,⟨Z1192,Z2909,Z1192,Z1192⟩,⟨Z1533,Z3641,Z1533,Z1533⟩,(R u37 Z1908 37)⟩⟩,⟨⟨⟨Z186,Z2043,Z186,Z186⟩,⟨(R u51 (R u27 Z945 27) 51),(R (R (R u51 Z2619 51) u59 59) u179 179),(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨Z1231,(R u127 Z3292 127),Z1231,Z1231⟩,⟨(R u127 Z1588 127),Z3823,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z512,(R (R (R Z2299 u41 41) u46 46) u173 173),Z512,Z512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2766,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3328,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨Z1657,(R (R Z3938 u12 12) u76 76),Z1657,Z1657⟩⟩,⟨⟨Z775,(R Z2406 u63 63),Z775,Z775⟩,⟨(R u21 Z1131 21),(R u127 Z2840 127),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1507,Z3496,Z1507,Z1507⟩,(R (R Z1843 u44 44) u164 164)⟩,⟨⟨Z819,(R u34 Z2547 34),Z819,Z819⟩,⟨Z1197,(R u57 Z2925 57),Z1197,Z1197⟩,⟨Z1539,Z3668,Z1539,Z1539⟩,(R u101 Z1934 101)⟩⟩,⟨⟨⟨Z370,Z2054,Z370,Z370⟩,⟨Z990,(R u60 (R u51 Z2652 51) 60),Z990,Z990⟩,⟨Z1288,(R u127 Z3299 127),Z1288,Z1288⟩,⟨Z1606,Z3868,Z1606,Z1606⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z2358,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u21 Z1077 21),(R Z2777 u53 53),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),Z3412,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u42 (R u34 Z1729 34) 42),Z4038,(R u42 (R u34 Z1729 34) 42),(R u42 (R u34 Z1729 34) 42)⟩⟩,⟨⟨Z787,(R u127 Z2418 127),Z787,Z787⟩,⟨(R u21 Z1144 21),Z2859,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1514,Z3525,Z1514,Z1514⟩,(R Z1868 u98 98)⟩,⟨⟨Z894,(R (R Z2563 u58 58) u178 178),Z894,Z894⟩,⟨Z1202,(R u57 Z3112 57),Z1202,Z1202⟩,⟨Z1544,Z3752,Z1544,Z1544⟩,(R u37 Z1960 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2064109 ok2064109)
