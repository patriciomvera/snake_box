import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12550840499) (lf 140202833862875) (lf 3441009)) (node (lf 1543675923) (lf 106115691405471) (lf 132506789388489) (lf 10469687324)) (node (lf 122606218076303) (lf 8560262142083443769540) (lf 2056419) (lf 131952670539816)) (node (lf 127005875298439) (lf 132506252353681) (lf 3490073) (lf 15772221512))) (node (node (lf 13221601413) (lf 12282388647) (lf 123710025212121) (lf 83572547584016)) (node (lf 47830433718291) (lf 11806492703664705601584) (lf 1639370194860736556) (lf 13087522846)) (node (lf 53330676293663) (lf 7315529805) (lf 17114833147) (lf 17047126142)) (node (lf 1433773) (lf 6510288983) (lf 3506487) (lf 16913268832))) (node (node (lf 7305658333200028598407) (lf 12685107355) (lf 1062975421309026468) (lf 15771762704)) (node (lf 10330573015638421454868) (lf 1613893) (lf 110621361574202983892762670) (lf 12886237248)) (node (lf 123708011454623) (lf 100949364644900102929432590) (lf 1720445434923302974) (lf 109964048269376)) (node (lf 12684992677) (lf 14832853203) (lf 3260747) (lf 17046683755))) (node (node (lf 112710479126669) (lf 139101174472877) (lf 9076870068535266164902) (lf 15302066200)) (node (lf 1286173) (lf 127007083520135) (lf 62129454063665) (lf 16107462768)) (node (lf 125906229502117) (lf 53331750363153) (lf 3252619) (lf 1867843)) (node (lf 62126769446957) (lf 139103053766813) (lf 3375457) (lf 62126769446957)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 140202833862815) (lf 3539313)) (node (lf 14161240211) (lf 140200686117039) (lf 128108474212521) (lf 10469859356)) (node (lf 8191210140627843104918) (lf 8560262142083443753096) (lf 1859763) (lf 12886376512)) (node (lf 1384489) (lf 729109) (lf 3309863) (lf 15033172054))) (node (node (lf 7231862348606289805445) (lf 1581239) (lf 1013431976714764496) (lf 10939924496)) (node (lf 47830433718279) (lf 12953575613) (lf 139104396091597) (lf 15302115358)) (node (lf 35736342732817) (lf 15906513101) (lf 17114816699) (lf 109963377180726)) (node (lf 1532079) (lf 53332287348761) (lf 3440961) (lf 1925348))) (node (node (lf 22541666164741) (lf 16845856923) (lf 1612349146718330950) (lf 86871619387416)) (node (lf 14563877015) (lf 125907571875973) (lf 140203907735759) (lf 13423108168)) (node (lf 123705863905425) (lf 14966972615) (lf 1148555360443547838) (lf 126456722931776)) (node (lf 15906218125) (lf 14967070875) (lf 3375445) (lf 17047715966))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 62129454243881) (lf 131951596797976)) (node (lf 6936696433977169445004) (lf 44535120453641) (lf 111225898279995991730552880) (lf 17046986878)) (node (lf 8412490009117514285188) (lf 132505178595529) (lf 3416479) (lf 1925187)) (node (lf 62126769446929) (lf 139103053652125) (lf 3514795) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 1008928926708908190) (lf 3416479)) (node (lf 1946361877) (lf 140200551866527) (lf 8855486620552901755048) (lf 139648446742556)) (node (lf 1318945) (lf 1794253) (lf 2023607) (lf 1474646)) (node (lf 10920940888539839889416) (lf 52232775721031) (lf 3506473) (lf 16107044950))) (node (node (lf 2617434119) (lf 1482921) (lf 1013430876934635680) (lf 105562780467216)) (node (lf 47832446984199) (lf 869299194305052832) (lf 130307497500845) (lf 139648580960286)) (node (lf 53330676293657) (lf 15906611405) (lf 139104127525053) (lf 126456051843126)) (node (lf 1417261) (lf 5973286937) (lf 3547567) (lf 15772467302))) (node (node (lf 40134926016521) (lf 1423171021246398492) (lf 1612349146650951718) (lf 12080840728)) (node (lf 1269787) (lf 47834058006599) (lf 140203773452463) (lf 15033720928)) (node (lf 1351843) (lf 16040714383) (lf 70927023743073) (lf 16913006656)) (node (lf 16040468655) (lf 1810525) (lf 3359063) (lf 16040468655))) (node (node (lf 113811198828687) (lf 35738356244535) (lf 15638257893) (lf 10469269532)) (node (lf 8117414157133615890572) (lf 99135754491495030974873608) (lf 1085498367919587504) (lf 11274838056)) (node (lf 56628540137479) (lf 123709085556937) (lf 3547567) (lf 2064579)) (node (lf 132503030849681) (lf 69825498701915) (lf 3424615) (lf 132503030849681)))) (node (node (node (lf 9463472261) (lf 170428463505430) (lf 106389051217826615441096736) (lf 3441023)) (node (lf 99516339626117) (lf 140200551768223) (lf 1958123) (lf 12080889886)) (node (lf 18144022437905) (lf 1794243) (lf 2023657) (lf 1474667)) (node (lf 11879653543) (lf 1540282755513507862) (lf 3326251) (lf 126458870415456))) (node (node (lf 11208351879) (lf 1384601) (lf 130307766132901) (lf 9664380944)) (node (lf 1253401) (lf 1614019) (lf 9298226494919463764140) (lf 1474723)) (node (lf 88521357598865) (lf 6376005711) (lf 139104060407996) (lf 16912924726)) (node (lf 11879686309) (lf 14564270233) (lf 3457353) (lf 16107044971))) (node (node (lf 110512261177481) (lf 139100906021045) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 120407060603027) (lf 56630687883271) (lf 9372026984762365821102) (lf 15436374118)) (node (lf 1351717) (lf 62128917192783) (lf 3162371) (lf 704579)) (node (lf 16040583343) (lf 6510321693) (lf 3490135) (lf 16040583343))) (node (node (lf 7674638247921714299016) (lf 69823350956087) (lf 132506789404841) (lf 100066027552796)) (node (lf 105014166282395) (lf 119310502125765) (lf 2056439) (lf 123156577386536)) (node (lf 127005875314855) (lf 123709085556881) (lf 3375385) (lf 123158724870216)) (node (lf 132503030833297) (lf 69825498701855) (lf 3309933) (lf 132503030833297))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 123710025195679) (lf 3457393)) (node (lf 10403094675) (lf 140200686117051) (lf 132506789388457) (lf 123155772080156)) (node (lf 122608365592719) (lf 8560226109437932765320) (lf 2056403) (lf 16912810024)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 3522841) (lf 131954818023496))) (node (node (lf 11074183301) (lf 12819292327) (lf 123710025179345) (lf 85771570872336)) (node (lf 30238650343447) (lf 11806492703664705601568) (lf 139104396091621) (lf 109961766567966)) (node (lf 18143888220177) (lf 7315628109) (lf 16980599003) (lf 105565330604086)) (node (lf 1417379) (lf 5973401673) (lf 3522871) (lf 139653010145376))) (node (node (lf 1122313) (lf 12819325107) (lf 1062977070777794724) (lf 131951059927056)) (node (lf 10330573011789929414664) (lf 5167980613) (lf 140203907735783) (lf 1335363)) (node (lf 106113677893777) (lf 14027448519) (lf 14093889002892771967038) (lf 12885606464)) (node (lf 11611185293) (lf 14832853147) (lf 3293515) (lf 17047576702))) (node (node (lf 918828891648401540) (lf 139101174472861) (lf 9076870067985174806694) (lf 126454038577176)) (node (lf 33537319477269) (lf 927851487757353094) (lf 111225898279995991999184976) (lf 2064419)) (node (lf 125906229436549) (lf 62127843385361) (lf 3293443) (lf 1867971)) (node (lf 35737416572945) (lf 139103322218701) (lf 3440993) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 12148170917) (lf 140202699612319) (lf 3252619)) (node (lf 1220629) (lf 140200686117023) (lf 16175145161) (lf 15771861020)) (node (lf 8191210140627843104910) (lf 12175328519692063703106) (lf 1126035161941164210) (lf 1474627)) (node (lf 57727112241161) (lf 761925) (lf 3375401) (lf 1867862))) (node (node (lf 1105927) (lf 1499305) (lf 1013431976714764448) (lf 92368640737296)) (node (lf 47832447000599) (lf 12953575601) (lf 139104396091565) (lf 126454441230366)) (node (lf 53330676293661) (lf 14832738501) (lf 16846119099) (lf 12214517814)) (node (lf 1925295) (lf 48934106505241) (lf 3473729) (lf 16107995248))) (node (node (lf 40134925950981) (lf 9224227824150620029082) (lf 1612349146718330918) (lf 10200834072)) (node (lf 14563942553) (lf 918844288368394372) (lf 140203907735727) (lf 704547)) (node (lf 1335331) (lf 16040714439) (lf 1148555359906676926) (lf 12885778496)) (node (lf 1433647) (lf 14698569883) (lf 3391829) (lf 1433647))) (node (node (lf 96217938927759) (lf 139100905906333) (lf 57731273269289) (lf 16912678936)) (node (lf 8117288054694580748428) (lf 44535120437257) (lf 111225898279994892218925104) (lf 12080971816)) (node (lf 1368103) (lf 114912858284177) (lf 3449251) (lf 16107044931)) (node (lf 97318524493969) (lf 1008927827197264028) (lf 3539297) (lf 97318524493969)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 1144036915530023070) (lf 3359103)) (node (lf 1677893637) (lf 105015642808479) (lf 893035) (lf 10603487262)) (node (lf 18144022470681) (lf 1925325) (lf 17114783975) (lf 15033860192)) (node (lf 10920940892388331929608) (lf 52232775720983) (lf 3522857) (lf 2064470))) (node (node (lf 4765048839) (lf 1482905) (lf 15504023779) (lf 9664225296)) (node (lf 84022336846697872777953286) (lf 1597507) (lf 139104127393965) (lf 11274616867)) (node (lf 53330676293649) (lf 15906480269) (lf 139105000063196) (lf 12214689846)) (node (lf 4094009381) (lf 53332287234073) (lf 3342663) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 106115557187765) (lf 128108608413863) (lf 100065759117336)) (node (lf 87421711769747) (lf 56630687899719) (lf 131407143362735) (lf 1867811)) (node (lf 1368227) (lf 8781650092566125265038) (lf 70927023743041) (lf 139650862661696)) (node (lf 12819226791) (lf 6510321755) (lf 3408215) (lf 12819226791))) (node (node (lf 97317584773261) (lf 69823350956091) (lf 128108608659625) (lf 10940022812)) (node (lf 1302559) (lf 99135754527523827993837576) (lf 1085498367919390896) (lf 13087604776)) (node (lf 88859811084653856798556166) (lf 132505178579145) (lf 3383707) (lf 17046683715)) (node (lf 132503030833321) (lf 53332690001999) (lf 3457383) (lf 132503030833321)))) (node (node (node (lf 11074084997) (lf 170427993604118) (lf 106390194929471084095537184) (lf 3473791)) (node (lf 810733705035423890) (lf 7084410014100092207262) (lf 1925347) (lf 100066161770526)) (node (lf 35736342749209) (lf 1053962173398220994) (lf 2023641) (lf 1925300)) (node (lf 11879653541) (lf 1540279456911376406) (lf 3359031) (lf 15033262176))) (node (node (lf 11208417415) (lf 864791196094234776) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 18143619768341) (lf 1630403) (lf 1957999) (lf 12214255651)) (node (lf 123705863954585) (lf 6375989319) (lf 2089087) (lf 139650191573046)) (node (lf 12685025453) (lf 123159866572952) (lf 3490121) (lf 16108052592))) (node (node (lf 7379454317793297612932) (lf 139100906021021) (lf 9076870068535266394278) (lf 109961363914776)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 1925155)) (node (lf 1315075282931302404) (lf 62127843418185) (lf 3187075) (lf 1597526)) (node (lf 16040452239) (lf 6241755165) (lf 3539287) (lf 16040452239))) (node (node (lf 7674638256168252850316) (lf 69823350956079) (lf 15638257865) (lf 105563585773596)) (node (lf 122606352326811) (lf 119311039013063) (lf 2023651) (lf 15302197288)) (node (lf 127004935774343) (lf 132506252353737) (lf 3408153) (lf 15302459464)) (node (lf 132504104607889) (lf 69825364451415) (lf 3285391) (lf 132504104607889))))) (node (node (node (node (lf 1204357) (lf 12550856883) (lf 140202833862863) (lf 3482023)) (node (lf 10403111059) (lf 140200686117047) (lf 15638241481) (lf 15302098972)) (node (lf 7010483411371519295630) (lf 8560262138234951729288) (lf 2056371) (lf 139649252048936)) (node (lf 8486322024707362447522) (lf 14698569875) (lf 3522847) (lf 16913072200))) (node (node (lf 13221666949) (lf 9076653868811560468630) (lf 123709890961617) (lf 86871082516496)) (node (lf 47830836387863) (lf 11806492703664705503264) (lf 132507057823949) (lf 10603905054)) (node (lf 35736342732825) (lf 14027432133) (lf 16980598971) (lf 12214362166)) (node (lf 1532077) (lf 5973401625) (lf 3277117) (lf 15436906598))) (node (node (lf 22541666164743) (lf 12819325083) (lf 1892455) (lf 16912613392)) (node (lf 10330573015638421454856) (lf 4899512325) (lf 132507192058063) (lf 1597603)) (node (lf 123705863938193) (lf 14966989007) (lf 1148555360443678942) (lf 123158187999296)) (node (lf 15906218149) (lf 14967070931) (lf 3342667) (lf 16913399920))) (node (node (lf 918828892453707908) (lf 103915996946589) (lf 1908841) (lf 10201423896)) (node (lf 51131384602653) (lf 1646665) (lf 111225898279995991999184944) (lf 2064547)) (node (lf 6641602578041397330052) (lf 62128917192721) (lf 3326211) (lf 15435874371)) (node (lf 62126769446953) (lf 123709890863261) (lf 3473761) (lf 62126769446953)))) (node (node (node (lf 1335431) (lf 12685058213) (lf 140202699514015) (lf 3449251)) (node (lf 1677893651) (lf 105015911309471) (lf 16175145129) (lf 131951865233436)) (node (lf 8191210140627843072142) (lf 1695949) (lf 2089207) (lf 1597620)) (node (lf 10920688686960707141640) (lf 6241689621) (lf 3424553) (lf 15435874390))) (node (node (lf 1543577607) (lf 1499289) (lf 1013431976714698912) (lf 12080775184)) (node (lf 47832446984211) (lf 12953559217) (lf 139104127590605) (lf 131951999451166)) (node (lf 35736342700049) (lf 15906480325) (lf 9372081034554964132026) (lf 123157516910646)) (node (lf 1925307) (lf 6510288969) (lf 3506497) (lf 2064612))) (node (node (lf 22541666230281) (lf 1548349) (lf 1612345848116068390) (lf 10939990040)) (node (lf 14563877001) (lf 1026932878448541828) (lf 132507191861423) (lf 1335382)) (node (lf 303139) (lf 13893165199) (lf 1148553160883421374) (lf 15772155968)) (node (lf 11879702695) (lf 16846119067) (lf 3473749) (lf 11879702695))) (node (node (lf 113810124972175) (lf 7084401006900703232156) (lf 62129453998121) (lf 139648178307096)) (node (lf 8117414157133615939724) (lf 99135754527527676485877828) (lf 132507057856721) (lf 100066832859176)) (node (lf 30239321546759) (lf 132506252353743) (lf 3482023) (lf 16107724912)) (node (lf 132503030849705) (lf 1826911) (lf 3359079) (lf 132503030849705)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 1843297) (lf 3383707)) (node (lf 1946329093) (lf 140200551833775) (lf 909419) (lf 10940039198)) (node (lf 35736342749213) (lf 1695939) (lf 17114783927) (lf 1867956)) (node (lf 10920940892388331913224) (lf 1540282755513507910) (lf 3260715) (lf 17046683734))) (node (node (lf 11208302727) (lf 1581225) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 87421443301511) (lf 565315) (lf 8855504637150434525356) (lf 11275624488)) (node (lf 88521357631633) (lf 8707854109071898083468) (lf 139105000063164) (lf 15772074038)) (node (lf 7315234853) (lf 15101272265) (lf 3375433) (lf 16913317990))) (node (node (lf 110511187370119) (lf 139101174472891) (lf 127008828350631) (lf 105563317338136)) (node (lf 102815008792731) (lf 47833655336967) (lf 140203773255855) (lf 1867939)) (node (lf 1466531) (lf 1712209) (lf 70927023611969) (lf 13422362691)) (node (lf 11745419407) (lf 6241869853) (lf 3424599) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 35738356211759) (lf 16175145191) (lf 92369446043676)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877768) (lf 1085498367650955440) (lf 109962437656616)) (node (lf 88859811120685952352403462) (lf 114912724066449) (lf 3178773) (lf 17047249022)) (node (lf 106114751766673) (lf 69825498701911) (lf 3506535) (lf 106114751766673)))) (node (node (node (lf 13221568645) (lf 1396149973036613654) (lf 106390194929471083827036192) (lf 3506559)) (node (lf 1237015) (lf 9371810785588751548590) (lf 2056427) (lf 105563719991326)) (node (lf 53328528793625) (lf 1679437) (lf 1908953) (lf 16107602032)) (node (lf 15637815465) (lf 1540282755446259734) (lf 3424567) (lf 15772418144))) (node (node (lf 13355901063) (lf 4228358203) (lf 1062977070778040484) (lf 15302000656)) (node (lf 13745439023113) (lf 1728707) (lf 69826572574823) (lf 12215148598)) (node (lf 106113677910161) (lf 5302181903) (lf 1720445434923434078) (lf 12885450816)) (node (lf 11879686285) (lf 6376104027) (lf 3539273) (lf 2064491))) (node (node (lf 86321394720901) (lf 106115557138605) (lf 8781695141208057757862) (lf 10201251864)) (node (lf 981886983818403986) (lf 127007486189767) (lf 1974385) (lf 1925283)) (node (lf 125906229469349) (lf 62128917192781) (lf 3195139) (lf 15033172035)) (node (lf 1450033) (lf 12839366271999406604316) (lf 3277149) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 69823350956063) (lf 15638257833) (lf 10469531676)) (node (lf 122608365609119) (lf 119310502125705) (lf 2023635) (lf 126455112319016)) (node (lf 127005875364007) (lf 123709085524113) (lf 3424537) (lf 126457259802696)) (node (lf 7084346957107568115856) (lf 69825364418639) (lf 3342703) (lf 7084346957107568115856))))) (node (node (node (node (lf 1335429) (lf 12282388627) (lf 123710025097375) (lf 3506545)) (node (lf 12013756563) (lf 106115691307167) (lf 15638241449) (lf 126454307012636)) (node (lf 8191075032088930599054) (lf 8560262142083443769480) (lf 1859795) (lf 12215287862)) (node (lf 8486285992611741450374) (lf 119860928987282) (lf 3309861) (lf 139651399532616))) (node (node (lf 13221798021) (lf 1499317) (lf 123709890961569) (lf 9663963152)) (node (lf 30238247673863) (lf 11806492703664571285536) (lf 132507057823917) (lf 123155906297886)) (node (lf 53328528777241) (lf 14832771277) (lf 17114816731) (lf 13087719478)) (node (lf 1925293) (lf 53332287348809) (lf 3375425) (lf 1867883))) (node (node (lf 40133852209159) (lf 12550824091) (lf 57731273252903) (lf 85772107743256)) (node (lf 10330573015638421438472) (lf 125907840344261) (lf 132507192058031) (lf 13422362659)) (node (lf 123708011454621) (lf 16040730831) (lf 1148555360443678910) (lf 15302393920)) (node (lf 15906349229) (lf 16846151899) (lf 3359055) (lf 139654083887216))) (node (node (lf 1171471) (lf 139100905971885) (lf 62129454243913) (lf 15771828248)) (node (lf 121508719730829) (lf 40136939708425) (lf 111225344864161882050265136) (lf 17046683683)) (node (lf 8412526040113757855906) (lf 123709085573321) (lf 3350935) (lf 15436636262)) (node (lf 62125695639569) (lf 139103322218653) (lf 3490145) (lf 62125695639569)))) (node (node (node (lf 1597575) (lf 12148056213) (lf 1144037465621479630) (lf 3219847)) (node (lf 1946329107) (lf 140200551866551) (lf 15638012073) (lf 16912711708)) (node (lf 8191210140077751713934) (lf 1679555) (lf 2023655) (lf 13423247432)) (node (lf 10920940892388331929636) (lf 1531274456746983444) (lf 3457321) (lf 1925206))) (node (node (lf 4764803079) (lf 1581237) (lf 1013431976446263456) (lf 100065222246416)) (node (lf 47832447049751) (lf 12953559201) (lf 139104127590573) (lf 16912728094)) (node (lf 53328528744465) (lf 13758931085) (lf 139105067180253) (lf 15302311990)) (node (lf 1053944579064430754) (lf 6510288921) (lf 3522881) (lf 17047519358))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 13208364209916567142438) (lf 92369177608216)) (node (lf 7969714099905612644488) (lf 1630279) (lf 140203773452495) (lf 15033172003)) (node (lf 319523) (lf 16040845519) (lf 9408965512754617893054) (lf 131954281152576)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3539285) (lf 12819243183))) (node (node (lf 96217938911367) (lf 1564735) (lf 132506789404901) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 99135164195684672269221896) (lf 1085498367919587536) (lf 105564391079976)) (node (lf 56628540153895) (lf 123709085573265) (lf 3514795) (lf 2064451)) (node (lf 106114751783057) (lf 53332690034775) (lf 3408231) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 170428463505446) (lf 106390194929471084095537232) (lf 3408255)) (node (lf 10182728842672787832836) (lf 140200551833759) (lf 1941739) (lf 92369580261406)) (node (lf 53328528793629) (lf 1794255) (lf 16577781943) (lf 15436513382)) (node (lf 11342766245) (lf 12617996333166656798742) (lf 3309867) (lf 15302656096))) (node (node (lf 13355786375) (lf 1581209) (lf 130307766132963) (lf 109960827043856)) (node (lf 100615985488007) (lf 581699) (lf 9298240007368015970476) (lf 1474595)) (node (lf 123705863954589) (lf 5436465223) (lf 139104999932092) (lf 131953610063926)) (node (lf 7315365933) (lf 15101272217) (lf 3424585) (lf 139653412798566))) (node (node (lf 110511187435657) (lf 103916399665309) (lf 131407143297191) (lf 10201096216)) (node (lf 120407194837147) (lf 56630687948871) (lf 8855513644349823500462) (lf 15435874339)) (node (lf 1859747) (lf 62127843434569) (lf 70926084087873) (lf 13423370312)) (node (lf 16040452263) (lf 6510321741) (lf 3473751) (lf 16040452263))) (node (node (lf 7674566190327676371080) (lf 35738356211743) (lf 132506789404873) (lf 12080873500)) (node (lf 86441664369572614550765582) (lf 99135754527527676485861384) (lf 1085497268139327664) (lf 11274993704)) (node (lf 127005338443943) (lf 132506252353741) (lf 3211543) (lf 13422477384)) (node (lf 132504104607917) (lf 53332690001951) (lf 3539303) (lf 132504104607917)))) (node (node (node (lf 11074117765) (lf 1396149973036613654) (lf 106390194929469984315408416) (lf 3539327)) (node (lf 30238247673875) (lf 1581121) (lf 1941613) (lf 10603749406)) (node (lf 35736342749201) (lf 6241787981) (lf 16510681304) (lf 2064564)) (node (lf 10994736881380318609442) (lf 1777753) (lf 3473719) (lf 131956428636256))) (node (node (lf 13356032135) (lf 12819341499) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 18143619751945) (lf 1859779) (lf 69826572574799) (lf 12885426211)) (node (lf 123705863954577) (lf 7449862223) (lf 1720445434923434046) (lf 13087801408)) (node (lf 15906250925) (lf 14967087323) (lf 3244363) (lf 2064619))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 9076843046387410583718) (lf 123155503644696)) (node (lf 981886983952621714) (lf 113812943986823) (lf 62129856716849) (lf 16107044899)) (node (lf 125905424130181) (lf 62128917192777) (lf 3227907) (lf 15033983072)) (node (lf 62126769446959) (lf 139103322218715) (lf 3318163) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 69823216672799) (lf 16175145189) (lf 109961632350236)) (node (lf 105014032031887) (lf 119311039013061) (lf 2023603) (lf 15771959336)) (node (lf 127005338427527) (lf 132505178546321) (lf 3473689) (lf 13422649416)) (node (lf 8855301943827497320616) (lf 69825364418591) (lf 3375473) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2e16983a70729 0x1f3616b83f30729 0x178e2be860d0bc5 0xa0e1418289035d) (w 0xa261fb83a9072d 0x16d43e7c6150ba1 0x15b42f9844c8fa3 0x5bc1cb856d8bae)) (q (w 0x166a3e9c2d308d6 0x1f5e2bc87d58c2a 0x1f6605583a50181 0x1f6e2a984bd0a7d) (w 0xe643eec7cf0af1 0x13c1d580c50fbf 0x15ac30c85408fc3 0x100c18d456b8baa))) (q (q (w 0x148429947e3880e 0x1f9e30a86128fcb 0xe623f4c0af0735 0x2bc1ff87eb8ad6) (w 0xa223f7c3a30fdb 0x8e43774289814a 0x1c7c3f287208fe3 0x1c7c25187148fe7)) (q (w 0xa1c0d747f58e3a 0xedc3bc42818502 0xed432f42878772 0x14da143c2870cb6) (w 0x8e437547f78a42 0x174430a85c88ff3 0x1fc23fdc395071e 0x18542f047f1846e)))) (q (q (q (w 0x6ba3ffc6130ffb 0x11ec28f48018532 0x18142eb48038a1e 0x18442e548058be6) (w 0x196c24286608c23 0x20263fe85d0900f 0x17a42f3480b872a 0x1952406c5ad0bcf)) (q (w 0x1fc63f8864f046a 0x14d23fcc2330ff1 0x9e42a0480f8a42 0x204e30a85a69023) (w 0x169a059c5770165 0xee438745778faa 0x205e2868794902b 0x17b440cc6150bfd))) (q (q (w 0x207625185389037 0xc2c2cb85df0b85 0x132c0d7481f833e 0xcf619e83949043) (w 0x16660cf85670b31 0x6ba411c2690a6d 0xc9418348258a4a 0x12a429c4305860a)) (q (w 0x81c009482787d2 0xa3e14781ae840f 0x147a414c8130c25 0x18542f6482b8a1a) (w 0x20be25184ee905b 0x67a418c3e10635 0x102421745978b2e 0x206430948338276))))) (q (q (q (q (w 0x20661e1842a8c27 0xc6a41ac3e71045 0x10c41a483bf0656 0x3641e74837885e) (w 0x1a8400940d9870a 0x9e410e46958d2a 0x20e62bb82a28d43 0x147a02bc057019d)) (q (w 0xe7c22980cf8a1e 0x194411386529077 0x8b41198706907b 0x9e410b483d907a) (w 0x9e441c8216907f 0x163430685a89073 0xd241e4840e9083 0x63a082c10d020a))) (q (q (w 0x17641ca484382b2 0xfd410b85a10ade 0x18342ea484584f2 0xe54423c6190bab) (w 0x48413e82a49093 0x213629085449097 0x167630c860d0b39 0x188210bc541042e)) (q (w 0x182c2af484f80a2 0x10fc0e284b68c17 0x99c0d748518876 0x1636306858c90a7) (w 0x16fa429c25910a5 0x182e18580010c16 0xe523fec7fd0b35 0x12b421d485587ea)))) (q (q (q (w 0x2166256843c90af 0x216e12d826b035d 0xcd2418c3e91061 0x6bc00984b3004a) (w 0x35c06a80830636 0x20c442d80f101da 0x4c29180d8804b 0x94030805d0636)) (q (w 0x1502041c1351062 0x91414e485d8ffe 0x159214ec10d020e 0x7040d745658ace) (w 0x816102850a8acf 0x176242fc5e7082d 0x218e2d088618bd2 0xf14432c5230a15))) (q (q (w 0x12cc0d743c5881e 0x14dc29185250636 0x103e418885b0a72 0x8bc41e88450ca9) (w 0x20ec0b582cf0ca2 0xa8a259c66d0cba 0x1942418c41b101a 0x88c0e981830462)) (q (w 0xfc0a985210a8e 0x115c28784b30cd6 0x202e405841a8967 0x13ba433c35f083d) (w 0x106a434c4f5037e 0x794152486b9012 0x13bc43484b890db 0x7340cc81828973)))))) (q (q (q (q (q (w 0x14a629481ae90df 0x16ea438c8630435 0xbd42c888738bd2 0x794236835f0326) (w 0x160e2b8858290eb 0x107243bc09d0189 0x24433b487986ca 0x15842af800090f7)) (q (w 0x15860e981828abf 0x21f60e981cd0561 0x1bda43fc0d50211 0x4c4422827910da) (w 0x220e02680c49103 0x168a2c9c5710b25 0x11b417a45718ae2 0x24406345a386be))) (q (q (w 0x564160843e910b 0x22261af82ec910f 0x6ba2dfc5bf0615 0x95c0d7425384a6) (w 0x1814301425784ca 0x13ac301c5e504cb 0x1494102488b883e 0x7340cc81af0306)) (q (w 0x6660a984f510d2 0xbb243ac05310e9 0x24433f488d90e6 0x2246207868c911f) (w 0x15fc2dcc6050b71 0x82604382089127 0xe3a449c893018d 0xa922b4c5690b96)))) (q (q (q (w 0x224c2d145cb8b52 0x12bc21e45a380a6 0x2256051821c9127 0x225e09881270cf5) (w 0x22bdc6110af5 0x43a2acc55b0ab2 0x9fc44a455b81ae 0x22661178750912b)) (q (w 0x2ac44dc8710735 0x5ac1678739113b 0x1e4c259883b044e 0x163e302858e913f) (w 0x1f741cd48a18afe 0x229605587d91147 0x14a244fc89f0e3d 0x8c40c14529893a))) (q (q (w 0x29c06248a782a6 0x5ac055821a814f 0x1c8c2ec856f0b42 0x22a6167883b10aa) (w 0xdd4455c0d70635 0x216c09a802501da 0x3b6306857c804b 0x22b6060857d8b52)) (q (w 0x20c02e82070789 0x1a6433b862d004a 0xf641aa836505ba 0x1074387827d07a2) (w 0x21d40f282a50836 0x15cc37585a70bc2 0x1c1c2e8817902fa 0x1c7442283f510aa))))) (q (q (q (q (w 0xaec38887210e36 0x5ac0a98415059e 0x960988455007e 0x17633c88450d21) (w 0x1f4082804310ed 0xd541b2862f026a 0x15cc2bc85e1083a 0x215439b869b0ba2)) (q (w 0x105416783f5108a 0x227439d40838262 0x872041c2cf0106 0x9f4436420784ee) (w 0x81c39d87370dda 0x15cc2b785a70b42 0xa2405285d10bb2 0x21ac42a486d8262))) (q (q (w 0x14842a3486b87ea 0x74c41f879510eb 0x5ac0a982310306 0x115c0558711007e) (w 0x21de259850f113e 0x74c0c182310e0d 0x215439d85210a8e 0x54c16788770e56)) (q (w 0x227c41d8457007e 0x21de2e8859b0a1e 0x1f1a437c15310dd 0x9244ec79110aa) (w 0x96167889d0aae 0xa263ca82890d61 0x42414488550e21 0x4c04d802900e6)))) (q (q (q (w 0xc6c0b383cb070a 0x12a4251840f0332 0x21a427781fd092e 0x21d41e2802509ea) (w 0x5f411382230442 0xaec04e887702f2 0x115c01f8153059e 0xbf417d883b08aa)) (q (w 0x147c1dd82dd05f2 0x1054229850f113e 0x962e884b3053e 0x1caa014c2270e21) (w 0xb3c42a80290d42 0x872039c83b02d6 0x21d4395809b84de 0x5ac28787950052))) (q (q (w 0x174401280730736 0x20ec22b82cf0b36 0x21d43904025913e 0xa628782270446) (w 0x103c20d83d90cf1 0x1cdc0e983ed0aae 0x1cd427a8875109a 0x54c014886f0e76)) (q (w 0x21b404140298a1e 0x103c0ea81d302ee 0x13d443583d900ba 0xaec437872b0e6a) (w 0xfc0b58153059e 0x14ec098845708a6 0xf4443540738aaa 0x125c24e878f0a66))))))) (q (q (q (q (q (q (w 0x106c1fa871082cf 0x59c207867707b2 0x1554039817d044e 0x54c16782bb0052) (w 0xbec41d8457007e 0x227c28f83bb05ba 0x4c420a84530a1e 0x942b985e10966)) (q (w 0x220411887108053 0x1ce2aa88450f22 0x103c20d83d90d01 0x21d442681d307da) (w 0x59e0a9878f0f2a 0x17445381d50105 0x81c13788750e42 0x17642b785a1043a))) (q (q (w 0x2ac3ec839b0122 0x4c416e82bb02ce 0x13d403985e10af2 0xbec01f821310de) (w 0x115c20a851f0776 0x942b985a70052 0x12cc44f84530a1e 0x176167816b1076)) (q (w 0x21d404881d31121 0x1e443dd87c70fb2 0x13d4039805d0aae 0x169c014821310de) (w 0x4c401285730af2 0x5ac0a982cf0576 0x12cc41d8457007e 0x147c1dd82dd05f6)))) (q (q (q (w 0x1054229850f113e 0x1c841178752804b 0x168410e826f10ea 0x2ac1cd85d90ade) (w 0x8d42b088748053 0x84c01487430f2a 0x21d2014c16b02a6 0x8a40c1873b03a6)) (q (w 0x21d202ec153046a 0x1743a987230446 0x89c38440298052 0x29434d405d8e46) (w 0x8bc114870680e7 0x215202ec05d0107 0x1c440b580ab10e2 0x22a43a14167845e))) (q (q (w 0xa402e821302ce 0x143c167889f004a 0x12cc41d8457007e 0xa640985d0804b) (w 0x107202ec5d10735 0x1c820b3c3971012 0x1c241a4884d108a 0x8dc171871f0e22)) (q (w 0x147c1dc883d0466 0xaec167850f02d6 0x20ec22b8453007e 0x162a012c0250172) (w 0x6662cd81798c2a 0x147a110c27f0fdd 0xee417142898772 0xe16404841685fb))))) (q (q (q (q (w 0x87e10f88630735 0x1392129c25d04a5 0x147a12ec53d0c26 0xaec2a6834905fa) (w 0x1e8c1db851e85fb 0x8b411c8182872f 0x54c1cb82fd03a6 0xed43d042fd807e)) (q (w 0x15341a4851f05c6 0x60c0e9839790ea 0xf1601f82bb02a6 0x1c7a207c1110859) (w 0xe9438844178a42 0x15dc10e44558ca2 0xed428f44b3854a 0x15141a482e30ac3))) (q (q (w 0x941e28231082e 0xaec22b850f08a6 0xf141188713007e 0x143c2298457004a) (w 0x105e3eb80c0878b 0x143c1e28223072d 0x115c229803f0576 0x143c2b04223804a)) (q (w 0x7942368192872f 0x18543e3858b078b 0x2ac1a1805d09ea 0xe7c3a9879505c6) (w 0x147c0e68053045e 0x1c8411881830e0a 0x1e1c15d82cf02a6 0x19b43d1873b072e)))) (q (q (q (w 0xbf4111816b007e 0x143c2298457004a 0x174113872080bb 0xd34455405d8446) (w 0xaec3f1810d0212 0x88e196843c8213 0xbf604881251149 0xbf21a6c8ad054d)) (q (w 0x9f42a042fd874a 0x2284063439787fe 0x114e029846d0326 0x229222bc2dd0775) (w 0x14c0c9456f874a 0x24433c457388da 0x166e035807c8aef 0x13a22ecc4bd0a79))) (q (q (w 0x183430c46138c26 0x11c4219845e8d03 0x5e42e846a18a1e 0x14c02686368ba3) (w 0x97c3df82528d63 0x1f8e2f485f484a7 0xe6a3f7c4090a91 0x16ea409c44f100a)) (q (w 0xd2c26c45bb8fc6 0x20ee3e882f28fc7 0x1802434c43308b5 0x17c427286018c1a) (w 0x21de2ff84e890db 0x10c2436c86d0895 0x17c2440c3e306e2 0x18142f946818d02)))))) (q (q (q (q (q (w 0x5e60bc85ec8be7 0x13ac2dbc6010b6d 0x17b6028836305ee 0x1162125c0d50495) (w 0x128c29a46018976 0x125c29a87be8c0b 0xdc22f4891893a 0x227e1f6810c913b)) (q (w 0xbda452c51308bd 0xca421848a786c6 0x15962b280009153 0xa3a455c2d3043d) (w 0x16dc17a428f852a 0xd8c25e84e9052b 0x22be25d854e915b 0x22c60f281e30c85))) (q (q (w 0xd4a2d7c5b10b5d 0xb4c40948b380da 0xe8c1cc4813897a 0x17c630685f0916b) (w 0x10aa306c3630c41 0x9540d748b787da 0xb3c300425584c2 0x22e621984588c03)) (q (w 0x1d3a45dc7d105e9 0x16c42c248bd83ce 0x152426585288b0b 0x200640085b18a9a) (w 0x110629985010881 0x14a40d782910a91 0x152c27c854c917f 0x7c0e181688a97)))) (q (q (q (w 0x54c0c241c382a2 0x14b624e852c830b 0x135a26dc49909b5 0xafc21a44d78932) (w 0xb8e15d82e2886b 0xb3215ec2bd070d 0xae416542cd8572 0x60e0a981828597)) (q (w 0x13620c3c153030d 0x125c25a43878932 0x12de24b84b6896b 0x5920b4c15102d1) (w 0x91c104416582a2 0x136624c87e28413 0x5d2250c4930941 0x53c0b94175829e))) (q (q (w 0xb6e15b82da82e7 0x56a260c4950981 0xe8442a415b829a 0x1f8e05782068a9b) (w 0x42241bc2b9106d 0xff419e4109826e 0x17b60f385ec867b 0x22b2409c4671025)) (q (w 0x158c00048ad88ce 0x62ae80008ac7 0xc2a0cfc595033d 0x170c185455d8b82) (w 0xc2e2e2830a8b2b 0xd0630a85c70681 0x22c0c5e90b01 0x17ec0cf40018c1e))))) (q (q (q (q (w 0x15762fd855c833f 0x16522b1c5df0ac5 0xc5400945958bbe 0xae615c8012862b) (w 0x4a159c2b30025 0xafc00942bb8576 0xc3e1878012857f 0x4a18cc3190025)) (q (w 0x1d8c00945c18de6 0x17163ab80128b87 0x4a2e3c73f0025 0x1dd400945df8ee2) (w 0x17ee3b680128bd3 0x4a307c75b0025 0x1d9c00946158e4e 0x196632c80128de7))) (q (q (w 0x4a393c75f0025 0x18d4009470d8e1a 0x46008831a8027 0xc6a31ac6c50635) (w 0x3c18d40098012 0xc6e36e8634801f 0x82221ac1570869 0x1b0c159420982aa)) (q (w 0xafe0ab82be8567 0x170a2e0c6b50b81 0x1b242e245c38daa 0x171e36085c68b8b) (w 0x17a22efc6e50bbd 0x1b842fd45e98dd2 0x183e366860e8bf7 0x1bca30ac6bd0c29)))) (q (q (q (w 0x193432c46358db2 0x1b1636887268cb3 0x4a36ec6b90e19 0x11b42f640138c52) (w 0x9dc05782188bdb 0x1bce2b882188c53 0x13dc29281f304d9 0x120c25185390a66)) (q (w 0x1004202800e8e1b 0x12d40e385368e4f 0x1c3c16987168e7f 0x15240ec829a8eaf) (w 0x1c5a3adc521109a 0x14ca3afc71d097a 0x72403f473f8e7e 0x4c41d9886680ff))) (q (q (w 0x93415347638aae 0x15ee2bd838e8ecf 0x6fc412476d818e 0x15223b8c5390a6e) (w 0x12ec27247758a42 0x5ac0c74825893e 0x7d40f781ae90cf 0x15061f885409183)) (q (w 0x230e1ac835d0615 0x64a125c2010495 0x151210ac0c5042a 0xa9a462c4bb07da) (w 0x125427248c783ca 0x5340c744958926 0x160c10a48c9829e 0x17e425042158b26)))))))) (q (q (q (q (q (q (q (w 0x1ffc20d44a18b2a 0x15061e983f10a82 0x106a04fc09f0431 0x12d21f8c3d307e2) (w 0x8422cac5350662 0x149429b45f982b2 0x9440cf85a49197 0x9461978064833f)) (q (w 0x14da2d2c16f0899 0x442e348cd8662 0x17a22e3c009001e 0x17a63e18009001e) (w 0x312467c35d083d 0x28c10c48d180a6 0x3d62c280f491a7 0x214a46ac2970ee9))) (q (q (w 0x235e0a9849903ae 0x23660248093018d 0x157e2df808d0abd 0x14da140c4ab0501) (w 0xbd22dfc2110a0a 0x9c15c48db80a6 0x29e02280a68573 0x24008800f0b85)) (q (w 0x23762c781928b87 0x237e06388a10329 0x94e12f86e504a5 0x171a15cc1510571) (w 0x132442645c78e9a 0x99c255880e91c3 0xac414084f684cf 0x24007860e8503)))) (q (q (q (w 0x64a307c78f0022 0x153a420c2a51082 0x16a415148e38a02 0x15f406348e581da) (w 0xa94414854291cf 0x23a634085429053 0x312475c7d50431 0x5e40c948ed8b06)) (q (w 0x15fc2dc82f682f3 0xdfc09e828091df 0x12ec29e413d83f6 0x23c629285348503) (w 0x14d2473c8e70549 0x23ce0d788530956 0x116a15cc00f0571 0x11d426185450a02))) (q (q (w 0x1514280845891eb 0x11d447a84c3004a 0x23de2b885f691eb 0x1f5e06287d70439) (w 0x17a247cc61f0a7d 0x209a2f4c7c30022 0x2284062482784d2 0x85415248a18326)) (q (w 0x79420e85eb0b5e 0x15143e148fb8aae 0x107247ec499093a 0x17ea47fc0c70bc6) (w 0x17ee3dd8011001e 0xaec0aa88650635 0x9e447542bf857e 0x11640eb818290cb))))) (q (q (q (q (w 0x3b42e5490188be 0x240e21a850a8b97 0xc0221ac49b0869 0xc02482c307003a) (w 0x169c1524907859a 0x22f2432c27910ca 0x1f5410e48bd83c6 0x242e0b788409213)) (q (w 0x1f12421c58d1085 0x243e3a8890d8aae 0x203a488c1d909ad 0x9dc25948cd919a) (w 0xf6441186789227 0x1ffc29e491587a2 0xa442a347ff8836 0x7e40f88529035e))) (q (q (w 0x7c4035807a922f 0x132c14c85469233 0xfe413e88289237 0x245e48b84f4923b) (w 0x1a9248fc3c10a15 0x6640c849218146 0x249605c83ba9247 0x3de051827701ed)) (q (w 0xadc15a82ed0ea9 0x28e0518206924f 0x116a103c4bb0895 0x24a622c805d80ba) (w 0x192495c50d0a76 0x6603d807d0032 0x24b62038367085d 0x24be28684d70a8d)))) (q (q (q (w 0x21d2033c06700f9 0xaf428549318a2a 0x24d625185329267 0x2272456c2d31159) (w 0x129427b489d806a 0x106c4048398926f 0x7a41b2888a9273 0x24f625e85429277)) (q (w 0x24fe2748603083d 0xb4c3e588c50891 0x129c0b0843c918b 0x250e25187009283) (w 0x9622c802508b5 0x251609083f70839 0x10ea4a3c4330879 0x106a4a4c4710866))) (q (q (w 0x10cc012485d90ba 0xd024a5c50f08e2 0x1f3c25f82d1067a 0xd062868774867b) (w 0xbd2456c04f1159 0xdec27b42f58b6a 0x253e1bd842e929b 0x18ca4a8c0ab0735)) (q (w 0xd541c082ef009e 0x142a4a9c2b5056e 0x15ec06049558866 0x49c1ec83af0af7) (w 0x8bc38549578122 0x1c2c11886f092b3 0x4c4062805312b7 0x257605589590e7a)))))) (q (q (q (q (q (w 0xeac4a885db0b06 0x257e3ac82b70eaa 0x1bc24b0c1310181 0x258e11880c500a6) (w 0x14c216835505dd 0x8c44b186f10222 0xf0c1e482b5056e 0x16e42ed85830156)) (q (w 0xadc1d589510bae 0x1d544af870b0eba 0x44421542ef8eb2 0x20d43b7495f876a) (w 0x15bc048867d0e16 0xf0c4af83cd056e 0x15ac1ce495f8792 0x2442b7496587fe))) (q (q (w 0x2441ec838e92cf 0x19f4411870a92d3 0x174c30889690ede 0x257c3ae83a912a2) (w 0xf3415a82b705de 0x1bc2177c7590786 0x11d424687650b4a 0x1194176835f0ed6)) (q (w 0x17cc2dc82b5056e 0x25ae119870a92bf 0x1c94177896d8cae 0x25be25d894a85df) (w 0x25424b8c13b0855 0x25c24b9c2b7074a 0x4ac20d4971876e 0xe841fa855507b2)))) (q (q (q (w 0x25de12f870a92eb 0x4324bcc9590e79 0x24e24bdc54b03b6 0x45e05783f7022e) (w 0x1d524bec3810859 0xadc3f4497f86f6 0x260616e84588fd3 0x15124c1c513099e)) (q (w 0x176a4c2c5130986 0xadc4b240f581ea 0x3d41ce4965815e 0x2415940f5856e) (w 0x26261b689878022 0x5924c5c769064e 0x98c29c498d838a 0x2646069867c931f))) (q (q (w 0x26222d2c2b70b49 0x10342a5498986ee 0x241448349938992 0x14841308534920b) (w 0x254c4bf4907895e 0x25fe290883492a7 0x1a7a4cac6f30bb5 0x103400449919322)) (q (w 0x6a412088bf119a 0x1b0c06e80db034a 0x265e290850d0ed2 0xadc42a83f50ad5) (w 0x2bc1fb80f49333 0xebc4cc87589337 0x155438582330cae 0x1cf44cb877304f2))))) (q (q (q (q (w 0x267e2b78758933b 0x26410881630ec1 0x2664ce870b04d2 0xa9420e84df0a85) (w 0x21842d785e10c3a 0xe841fa85db0f9e 0x148448d44df8a9a 0xbbc04c82b2933b)) (q (w 0xa643f740998e4a 0x224d0c50d0a42 0x25c421884070652 0x9a43854971876e) (w 0x25ca120c24101ba 0x195c3ac80ab132a 0x9e406f813712e2 0x14e429b87730a4a))) (q (q (w 0x9043b483e70fee 0x494048857a92e3 0xedc3ac86570156 0x17b22bdc2b5073e) (w 0x8cc37886570762 0x18cc2a9870b0462 0x1d544c5836f0ed6 0x101c15a892d085e)) (q (w 0x267a1d8c3d10af6 0x44409d86570122 0xf8c24f80090762 0x9243b985370a6a) (w 0x19f406e80db132e 0x2643ae824112e2 0xbbc3928769056e 0x1d6204cc73d0566)))) (q (q (q (w 0x4c415b855510d6 0x6bc25787608483 0x1dcc20687750532 0x1da436183af0482) (w 0x8cc32b42418a6a 0xfa400482410763 0x9a43b4882307a2 0x141412388350eba)) (q (w 0x37c06e873d09fe 0xbbc04c8209048e 0x10ba04cc9590566 0xcc429a420986de) (w 0x4e402b42418a6e 0x1434206854880af 0x9e413b87730d3e 0x122c415424784de))) (q (q (w 0x20ac23a89028567 0x1dcc3b5850d0946 0x1da42aa85570a6a 0x10dc26784349207) (w 0x203c285851f0a8a 0x21ac1f687730a1a 0x264221ac2b71016 0x10d421bc1210256)) (q (w 0x21c04483a11206 0x101c104408787a2 0x454094869f0c66 0x259c4b641158222) (w 0x1d741f3867d022a 0x21e29b82b7010e 0x1a7c06983eb0a6d 0x3443ae84371336))))))) (q (q (q (q (q (q (w 0x1da41208011048e 0xf9c2bd867c822b 0x21c08a853707a2 0x1cf43ac82410022) (w 0x195a043c76912b2 0xadc385823305fa 0xe041db8430822b 0x46c3b586330cae)) (q (w 0x3d42a98111023e 0x1a7c05783ff12ca 0x45433e80d307ce 0x47e3ac827901a2) (w 0x1dcc34f89650eb1 0x19f408a87588253 0x1d742aa812901a6 0x25e43b98279023e))) (q (q (w 0x19f2043c0870a42 0x1c2c13480d385fa 0x47e3ac8115856e 0x195c08f89770e79) (w 0x1c9404c808712d6 0x11ac2d2408785de 0x1da436188008133 0x4a63b48988823f)) (q (w 0x82612482450a91 0x12f43ed86810891 0x11d428f4241856e 0x3d217ec50f05df) (w 0x33a1c0c27f07fe 0x21c3b7443588e2 0x10de09f842e810f 0xad415b83ad1111)))) (q (q (q (w 0x9062348240875b 0x1cf22bdc3e70edd 0x4440a380f504ee 0x12ec23040f5815e) (w 0x211413c816b0a86 0x1f444a8468187ea 0xeac400c2f30fa3 0x195c23680531017)) (q (w 0xadc11882330de2 0x2226385886b856a 0x1daa481c1370855 0x200c3aa888905de) (w 0xbbe28787590e4a 0x200e20a896b0775 0x8bc10c82790e79 0x25cc2ed85710e16))) (q (q (w 0x1d741db86570156 0x1a02401c7591006 0x1c2c117873d0aaa 0x1d744b988610c3a) (w 0xb841dc83b50cae 0x1d6415b880308f6 0x862340c39f0a1e 0xf0c39e800f048e)) (q (w 0x14844668537045e 0x25a433e876f04d2 0x1a043b982b50ed2 0x18442ed85710156) (w 0xe7c15b89510ba6 0x254c48b49658eb2 0x1dac34f86330986 0x21ac39e811b025a))))) (q (q (q (q (w 0x1b0c28e822f12c6 0x160c055850f0ed2 0x25442eb85b90bb6 0xed43aa839f056e) (w 0x258c4b2875c92c7 0xec434087730eb2 0x1c9404382ef0e16 0x17cc04c895a85df)) (q (w 0x195c3aa89730bae 0xec63ae83b7076a 0x10f2340c86b0ed5 0x13ec29a886b841a) (w 0x258e251851f09f2 0x1cf24b2c68108fe 0x8bc41a865701a6 0xadc28f84f90466))) (q (q (w 0xec44b2876081a7 0xd141bb800e92cb 0x25a621584310792 0x25963b289650e15) (w 0x24ba4b8c04f0189 0x104c0d48249048a 0x25a41e4834501be 0x916005842b0862)) (q (w 0xfb41e480f501b5 0x1dba07ac69f01a2 0x1522124c75912ca 0x104e28685451222) (w 0xf3420983810ee5 0xdc41b3837b001e 0x91408880f50852 0x1d7400580d10ed2)))) (q (q (q (w 0x9243aa87650762 0x3463ac869f015e 0x3441e1857b01b5 0x902068c75d0016) (w 0x122c06940db84f2 0x8bc39e80db0ed6 0x1dbc38582310de2 0x1d741d882490eaa)) (q (w 0x1c943ac82ef0eca 0x9061e4881881eb 0x122c122c92d0825 0x14841a0851f01f2) (w 0x1dcc3b784090a1a 0x9243aa80d101ea 0x1d64043875d0762 0x34617787650e4a))) (q (q (w 0x211207ac3a91331 0x8e4378816f0742 0x155413c80f50cae 0x14343b989590e7a) (w 0x254207ac2b70a3e 0x10207cc2b70752 0x3fc209818505be 0x1dcc1a085210532)) (q (w 0xadc1ca885507da 0x195c05a805505de 0x1c943ac80d101f2 0x17d443083a1010e) (w 0x122c24786f10b4a 0x1d643b780f508ca 0x34417787650e4a 0x25643f1873c8083)))))) (q (q (q (q (q (w 0xe742ed857102de 0x15605782b707ee 0x256a05ac2310e15 0x1d64020869f00aa) (w 0x34417787650e4a 0x1bc40b7889a8083 0x195c055870b0462 0xadc020839f0772)) (q (w 0xbbc3b287250eb2 0x8240de811e8083 0x1a409c807700fa 0x1dcc319876b0a1a) (w 0x10c1f6869f0cae 0x21541aa836106be 0xbcc3e587e901f2 0x17d4439886105da))) (q (q (w 0xad415b846b0132 0x14843b74055874e 0x195a08fc82d118a 0x195a09cc0f90472) (w 0x176c2c1823912ba 0xe9c02a86f10272 0x1d6404380410eaa 0x34417787650e4a)) (q (w 0x10cc0bd88a48083 0x22a429c405585c2 0x9dc08d82a2810f 0x4a6007812881a3) (w 0x23c209cc00f130d 0x1da409441858946 0x1da409c412986da 0x8261ef83ce8273)))) (q (q (q (w 0x1d82124c433087d 0x169416fc76508e2 0x256c232882d0e4a 0x11440b7895a85df) (w 0x143c3b98765097a 0xbbc28f82b70a1a 0x1cf2177c725105a 0x8bc37880db81b6)) (q (w 0x1d941b0c70b0462 0x1dca1c0c725019e 0xe0628f83810a1a 0x18cc34f8409086d) (w 0x64c2b8804d0146 0x5bc2d281e50bee 0x8bc32b86f10e7a 0x1dcc38582330462))) (q (q (w 0xe04232858b0e4a 0xd8439242ef85de 0xb7e1c082df05de 0x1dba177c47f0ec1) (w 0x1c2c177875901a6 0x34e39282df0ed6 0x5ac3b286a10ec1 0x164c41681930132)) (q (w 0x14417885bd0b6a 0x1dac3aa863303ce 0x4a41b3836f0686 0xad415b83df0272) (w 0xb7e28f846506aa 0x1a8423185010e7d 0x64c04c816b0eca 0x16f42da8593105a))))) (q (q (q (q (w 0x18cc0f3805105e2 0xd1c1a1876b0eaa 0x4e4094836706de 0xbbe1aa82b5056e) (w 0x121432b81490705 0x1d6439e84b5022a 0x14cc15781c709da 0xbbc18b85230a6e)) (q (w 0x147c23282df0856 0x5263b780d30e4a 0x12f404c881b09cd 0x1d54319846d03ce) (w 0x4a41b3836f0ed6 0x14cc1e7849f0272 0x1061aa80410e4a 0x79c04c805102f1))) (q (q (w 0x1dac3aa863308da 0x4e4094836706de 0x1d940b7804107be 0x13f4286850f0ee6) (w 0x1c943b7814909f2 0x26541ce404181a6 0x1dcc34f80af04fe 0x1d6409c84010806)) (q (w 0xadc02083ed068a 0x1064ad80d30e4a 0xc9419384410ec1 0x6540ac876f0652) (w 0x79c17885bd0b26 0x2d4378846d00a2 0x1d541aa82b5056e 0x18cc1bb876b06e2)))) (q (q (q (w 0x106069804106f2 0x6bc28081b91125 0x74442981850a6a 0x128c23f84ef09ee) (w 0x1a043b486c312a6 0x16e4385876f0ec2 0x195c3aa89510bae 0xe7c1db83b50eb2)) (q (w 0x10639282b70082 0x119402083ad0eb9 0x16943b240d38b72 0x1d54247847b0de2) (w 0x119439285f301a6 0x195c07c878a81a7 0x1043ae87250466 0x52624287608253))) (q (q (w 0x4a606985d70251 0x2642fa88730759 0x1c9409484710eca 0x1d740a4875508ca) (w 0x47a094c70b0082 0x249c3b985b50a1a 0x1d943ac83a710aa 0xd7c09486f108fa)) (q (w 0x34c2eb81490eaa 0x1043ae82b708ca 0x1dcc06d876481a7 0x147c286850f046e) (w 0x102c09c40db8772 0x14841a088cd048e 0x9e413b87730d3e 0x79409882a504de))))))))) (q (q (q (q (q (q (q (q (w 0x8bc134873d0aae 0x255c385867d0ede 0x1c94020875d056a 0x3e405585db0b5e) (w 0x1043ae80db0cae 0x2d4378872501a6 0x34c444875481a7 0x79427440d38e4a)) (q (w 0x34e069875881b7 0x147c07a850f0ec9 0x122c020875d0e4a 0x3d6069876b0eb2) (w 0x1d843b985210c09 0x9e42aa856a823f 0x45408f812987ea 0x3d41dc865701f2))) (q (q (w 0x1043ae87250ede 0x25e43ac80d30ed6 0x4560b7884481eb 0x147c26188030ee5) (w 0x1d943b0850f1296 0x257c05a86f10132 0x1c9407c85d70be6 0x195c1d980d30ed6)) (q (w 0x1d7407a875512d6 0x9a440e40418082 0x148413486048133 0x1060208758816b) (w 0x106a069c36909e9 0x5ac0c940f587ee 0x10fc4c6843a81f3 0x148449a411f8a0e)))) (q (q (q (w 0x52620288e08273 0x5e628a82970449 0x3aa0f3c2910495 0x13c2075c3e500c2) (w 0x14e442d84c703da 0x92e2898458848f 0x1182102c5170409 0x159a157c4c30a26)) (q (w 0xcac299881d0a4a 0x10f40eb80270596 0x1a8425184590876 0x143c28f83b50866) (w 0x208c38442df88ea 0x21e2177c0910cf6 0x9c0b242f18aa2 0x10f421d81c1064f))) (q (q (w 0x2074299850106c3 0x9a433d43818946 0xe761b588b28707 0x2400780110cb1) (w 0x72403d43a78cce 0xa441a381af037e 0x14341a0884d0532 0x24c2036c06d081a)) (q (w 0x2ac1cc43ad851e 0x8fc0d743b18f9e 0xf0e29b8533038e 0xf263dd80090bf5) (w 0xf360ed835109ad 0x1f5410d80ab0d95 0x79446483cf8b16 0x53c232848b0dbe))))) (q (q (q (q (w 0x11064308950886f 0x239a228c8e50181 0x21a2276c04d03c6 0x134063450782fa) (w 0x15ae25189468acf 0x15ee2cf85f30895 0x10ec1f181630595 0x10cc40e84a3087a)) (q (w 0x11b436b86df0da6 0x8c435986c708d6 0x11a436f45a588ca 0x143c30286d70bef) (w 0xed428f86d309f2 0x119411886b30b4a 0x1b5c25185f68b4b 0x1b4c27d850f087a))) (q (q (w 0x8c435983b50a3e 0x17de23285a5041a 0x1b5c36f856b0da5 0x17dc363846b08da) (w 0x8c435985a5041a 0x494442456b88ca 0x20d428f8671073e 0x20fc37385210a1a)) (q (w 0x162c2c887d50b02 0x15ac0a6814f0322 0x8cc32582310d66 0x89c35d822f0d7e) (w 0x4444b386708b4b 0xb3c41b88350d96 0x147c183830909f2 0x1b1c31383b506fa)))) (q (q (q (w 0x16940218053009a 0x1aec36d82310d66 0x1696119864b044e 0x169411784370d7d) (w 0x89c35d82330c96 0x14c1e78190886f 0x5340a784370d8e 0x8cc32582270d76)) (q (w 0x121c36943cf8ad6 0xf3e2d283cf0d66 0x203a21bc8710731 0x148405a841300da) (w 0x1b9c3498269026a 0xfb41fa83f70ce2 0x1b6c0a583990122 0x2ac1e786cf0752))) (q (q (w 0x13431382270d76 0x160443080c1018a 0xea4055821b0b42 0x8bc35f8131029e) (w 0x1acc36982330c96 0x1aec1e786cf0462 0x224a036c6cb044e 0x12bc45f456b82c2)) (q (w 0x1a4c13484d1101e 0xfd41fb86710dce 0x252c1cc809107da 0x160443080c10da6) (w 0x1b2c055821b0b42 0x1b4287851f073e 0x8bc32586bf0262 0x1b6c0a5814f0466)))))) (q (q (q (q (q (w 0xf3c36782270d76 0x1b1c24286d280db 0x167c2c7819100a6 0x5340a780ab0436) (w 0x1b423282310d66 0x192a036c2270d76 0x1b6365806d0466 0x52e261851310e9)) (q (w 0x1b8a0a6c8e90895 0xd2c171406d80da 0x3d21a5c45b029f 0x132406940f5823a) (w 0xf3e261892a81a7 0xcce19981c90969 0x14da2d2c3d7119d 0x1b435b45f787ce))) (q (q (w 0x7ae0f5859a80db 0x141a1a2c3450861 0x11d41e745078a2e 0x13dc1a384da879f) (w 0x9c16544db89e2 0x10f421d83e90a2f 0xddc27b459b8a72 0xf8c04345fb8952)) (q (w 0x12ec0ee84f0810f 0x144c47a4627854e 0x9628780248c67 0x2552325c50d0a91) (w 0x51407546578a1e 0x3de08d80f681d7 0x128232cc5211199 0x48448e44938926)))) (q (q (q (w 0x19c61d188128943 0xcf2276c12d09d9 0x155c26f433d87fa 0x91e23c824689bf) (w 0x117622e84fb08c1 0xe02230c5550941 0xd5c19e438188fe 0x11e609888fa867b)) (q (w 0x12861e983d70615 0xae204cc3e70131 0x213c32d42b98022 0xccc078467d8d62) (w 0x7e427b43338a72 0x22fa340c4ab03f3 0x1a742868267133a 0xfb41fa83f70ea6))) (q (q (w 0x86a349c74d0d82 0x1d240ae86ef02de 0x1d1c25189490886 0x176c2b8838f0582) (w 0x2ac1cc85d30c22 0x18c20aec7230caa 0x133409784f503e2 0x12ac1b481af0182)) (q (w 0x148c29285390b8e 0x19ec411882704d2 0x1b040ae83d107b2 0xe642ed85830e9a) (w 0x2ac1da87450d26 0x1c8c1cf83b90caa 0x7c63a1848b044e 0x3c4002813701bd))))) (q (q (q (q (w 0x70e0e1816901de 0x922e9c3e70cf5 0xf843a485c7098a 0x142410d882302de) (w 0x208a34fc8270a0a 0x1d1a359c52307c2 0x57235bc269103a 0x19541d782270d26)) (q (w 0xf9c3a283d10466 0x140421e415d8d6e 0x5743c584a30c0a 0x576134808b041e) (w 0x1334107c2ff09dd 0x6bc28f843b0b36 0x18140b084f90a02 0x1d1c13484a3030a))) (q (q (w 0x176c2b8869f0422 0x1d0c34980ab0732 0x9a43a686c102ba 0x89c39182310dde) (w 0x1d141198655075e 0x209c2e386b707ce 0x2ac3e9415d8d66 0x1d243c587410d26)) (q (w 0x57423a847f0916 0x1bbc32a8723075e 0x1d141188233044e 0x1d1a0aec6b707ce) (w 0xcb429c459b88fe 0x30c3ee8950865b 0x1a7e055805305a6 0x1db235bc0ab10e1)))) (q (q (q (w 0xf4402182c10222 0x10a41838301085e 0xfb4349874506f6 0x1adc4a88399059e) (w 0x5bc34f874103e2 0x1bbc0ae867b0122 0x89c39180ab0462 0xc0632a83a50b36)) (q (w 0x1d1c4a882cf05bd 0x14c06185790f9e 0x147c0f883bb0e82 0xe9418087490a1e) (w 0x1c8c3a686c10156 0x19540ae867b0122 0x166c11382310dde 0xcac28b415d8e86))) (q (q (w 0x57216fc43d03e3 0x145446a415d8466 0x14563ef80c08603 0x30a224c2d30891) (w 0x1ea42e1459b8156 0x1a4e1ef83e30b87 0x132c0e383c30b61 0x12a42e18401109a)) (q (w 0x52434987f70a66 0x1a4e29086d50f52 0xe5405082d70c15 0xe6a305c06d0732) (w 0x2b410d46b785a6 0x15642ba80968d77 0x44009409780da 0x4e320800f0012))))))) (q (q (q (q (q (q (w 0x25a1a2c3450855 0x156605580ad0162 0x150a2bac28b0fdd 0xfec29e46138c26) (w 0xb6e2d982da8d7f 0x16ce39f84af0a65 0x1b0e052811b0189 0x1b1e20e831f0835)) (q (w 0x1592000c06d0001 0x1b42b1456580da 0x165e03685968ac7 0x207a2ccc06d0b31) (w 0x1b40cf46cb80da 0x1b6036855e833f 0x5ce2b1858902e5 0x8c00f80df01dd))) (q (q (w 0x1434426401f800a 0x37e1af86128047 0x1eda2afc35f09d1 0x1452367c50d0a1e) (w 0x1b5e04886d38156 0x1b6e3d185570f8d 0x1b6c2a985550f3d 0x2400786c48db7)) (q (w 0x13ba362c79d0022 0xc2a36fc4a906e6 0x3ec07846e38aca 0xcac19640ef81de) (w 0x14e429183ea81f7 0x183432d432d8a6a 0x71c078460d8cd2 0xe941cc41c78392)))) (q (q (q (w 0x600080b28dcf 0x2ce08d80a50a29 0x1bc60d081a904d9 0x14d2392c2c30dc5) (w 0x10f239ec497093a 0x125c189843b0a2e 0xdc17143138936 0x1d56237845a806f)) (q (w 0x1d6622d803f08b1 0x30a3aec0af043d 0x217c30347618b06 0xab615688908ecb) (w 0x1cf23b4c8050f95 0x94e0d587bf04a6 0x10ea16dc56505b5 0x69c3b5c43d064e))) (q (q (w 0x21923b9c49b092e 0xb8a3e9c1310156 0x8c438d47dd876a 0x4c402988408fbf) (w 0x9bc04e82248fd3 0xb64058839a9007 0xdfc18987a8900b 0x1f7c0fe81ff09de)) (q (w 0x125c0d58499034e 0x11fc3d441fd855a 0x6240ff81fd0627 0x7fe0d582ad034e) (w 0x1bfa156c1310549 0x6760fe81ff033a 0x1ea20fec5990bf9 0x7fe113822b0ee6))))) (q (q (q (q (w 0x1a2c06680e700e9 0x4cc09586670c82 0x40c2ab88310262 0xe7c3ce874d01fa) (w 0x108413782a90536 0x21342a3851f07da 0x1eec0d681ab0a1a 0x7fc24c819d09e2)) (q (w 0x14cc1e8873d049a 0x1c6a066c49d092e 0x8cc38d40e784a6 0x150c1fa878e81fb) (w 0x126c01287b1097a 0x12640ce84f10f76 0x1f643c74103892e 0x1e741f3868b0122))) (q (q (w 0x3b407e86670206 0xa8c2d385a90fce 0x125c299873d049a 0x39c3a68279093a) (w 0x3343e181ff0e6a 0xf9c34541038f7e 0x199c09881250f3a 0x1d342a9810301fa)) (q (w 0x14cc06687c301ce 0x13c43dd849d0f7e 0x33624b8499033a 0x127428684090a89) (w 0x78436541038932 0x7863e786b6833b 0x7fe0b780ab0ce1 0x125c24e83e70a65)))) (q (q (q (w 0x126e42485d884a7 0x126a2ccc5b711b5 0xc4c3dd449b85a6 0xaa44484313819a) (w 0x33428c87c30a8e 0x20c2154c499093a 0x23f41f68131075e 0x126428c854704de)) (q (w 0x203c12682a90e9a 0x125c29983d10f86 0x9b22dbc0cd093a 0x40c129829b044e) (w 0x203c2db879d0207 0x125c0d681ab034e 0x33428c87c30a8e 0x1efc1548499093a))) (q (q (w 0xaa407e86668553 0x16de13c890a8553 0x8d437f81ff0f1d 0x1ec43c082290e6a) (w 0x3343d48471090a 0x17f618986670552 0x19063b186030abd 0x49411385b70e69)) (q (w 0x1e74129868b04da 0x1e0425e80530c82 0x1ea423884850f62 0xf443ef86ff03ca) (w 0x12740d3873d0a66 0x3342328497035a 0x1d3418986670552 0x3f607e87bf0bfa)))))) (q (q (q (q (q (w 0x1f0c407810310e9 0x155c2a987bf0f3a 0x6ac24c81a70e9a 0x33428c8497035a) (w 0x336073831301fa 0x1592073c05305ed 0x13aa07ec0a10152 0x9cc2cb4103863e)) (q (w 0xf9c4c741a784f6 0x6b61e885328357 0xe62129c16b0439 0x1282154c3f7015e) (w 0xce4274431386b2 0x1024180433f867e 0x38e07182a0892f 0x1a1c3da897f0f6d))) (q (q (w 0x17741ee44998f32 0x97c1c143dd8aba 0x127601981908707 0x1c7c38984970e41) (w 0x1b7224bc7070d32 0x1286004800f0022 0x1466251848109ed 0x1c8438a81390e39)) (q (w 0xb4437141398e3e 0x8bc328455d858a 0x5400b81948b6f 0x130c219824a802b) (w 0x1b04147401788de 0x19fa125c0cd050a 0x110a142c77907ce 0x1d12147c4a30902)))) (q (q (q (w 0xa2c0a545d38ba6 0x177638b871d0d32 0xb0e16182d50ab9 0x16c4426823f1041) (w 0x10ec0a881c109f6 0x18142518481051e 0x1272147c0cd0a42 0xc04324449d805e)) (q (w 0xc401681908abb 0x40a016c49d0736 0xcfc1de83dd0646 0x1c8c180869c8063) (w 0x10cc26187548207 0x5bc227433f8a26 0xf8c0a484a0893b 0x1c8409c871d07be))) (q (q (w 0x10ea09cc0cd0e26 0x134442641498a02 0x11bc21d44a18a26 0x17f605682188b63) (w 0x1c8438b833f0e39 0x12bc0b246418e2a 0x17762ee87088ccf 0x1c742d8c4330b61)) (q (w 0x19c638a87170fea 0x6ba141c0cd0505 0x33442d41af819a 0x95e06682568d17) (w 0x42237fc0cd10a1 0x33425c4109819a 0x95606682548973 0x22fa38dc0cd10a5))))) (q (q (q (q (w 0x3340044735819a 0x1cf606687708013 0x3a3a6c0cd1181 0x334008400f819a) (w 0x1c9e06687268023 0x23ca09ec0cd0279 0x33448b4755819a 0xf0e06683c28ee3)) (q (w 0x91a1d6c0cd0759 0x33415c4247819a 0x6d60da815a819b 0x64b680810001) (w 0x1ba4370833f0db1 0x63a15cc1530daa 0x2436e46d9836a 0x1e060f284ea8ee7))) (q (q (w 0x185600480110c29 0x17a23c7c0110bbd 0x18d21b8c37106ce 0x18d60048011001e) (w 0xce619d833905d9 0xcee008800f0ee5 0x17023cec26509c9 0x1cd22e0c0090022)) (q (w 0xa640d747a99236 0x92623982488f63 0x11ce004800f0f1d 0x133c1e183e3074d) (w 0x144c426877509a2 0xe6a3c7c5210c9a 0xdf421747bb85aa 0x1f0e14c897a8f7f)))) (q (q (q (w 0x19423efc87b0ca1 0x2c43dd40d181a2 0x206634587f68f77 0x7ce0f681f3035d) (w 0xa36149828d035d 0x104240fc5b70ca9 0x20863ba8875069e 0x1c6a41bc3e10b8d)) (q (w 0x14d427b883f83a2 0x12a625483730dbe 0x194a36fc1c10a71 0x29424b45778aee) (w 0x21161948302892f 0x18522e0c00f0b81 0xcdc1854615801e 0x10741f886c701fa))) (q (q (w 0xadc1fa80bb0126 0x1b1e137810c8177 0x13c2427c525035d 0x1c7438a87f50906) (w 0xb16162872490a3 0x1c9604680930ac9 0x214e20184070675 0x6ba42dc36d0859)) (q (w 0xe5242fc28d10fe 0x128c0a448659076 0x21a649a84830293 0x11f41a5c34b08bd) (w 0x180e30184e890e3 0x19b243cc3410e3d 0x197a442c6910122 0xe52444c6830122)))))))) (q (q (q (q (q (q (q (w 0x21842f383990176 0x19bc04886488177 0x22461e6810a8cdf 0x2296430861d0bb1) (w 0x176429e896f0e2d 0x22ce263845a9153 0x79e0d7852903cd 0x24e22b6c56d12a1)) (q (w 0x22fe05783f70242 0xe6242dc40710b5 0xbd2094c3f50252 0x10f217ac33d05a2) (w 0x6ba241c4a30906 0x134449548c1895e 0x20142b248c588fa 0x18223e6c7cd0616))) (q (q (w 0x12d440748058b5e 0x12ec22d44b58cb2 0x2336392830a9193 0x211e35b88470fb5) (w 0x1f623b0c7610bb5 0x5c410f48cf8b96 0x1f3c3e648d585b2 0xd6416b816691b7)) (q (w 0xb3c4a848e187e6 0x239e08e893891cb 0x1c5c3ab883b0d6d 0x15c404f48e98e1e) (w 0x1adc46a85db058a 0xe1c22c409f8156 0x143c43882e302ee 0x13ac40282a491e3)))) (q (q (q (w 0xdf4316812d03d2 0xa2c325480586aa 0x239a479c6990c97 0x1d7c22448e787ee) (w 0x4a438448f58e2e 0x230a47dc7070156 0xdbc03148fd8e4a 0xb443e8833880c7)) (q (w 0x172e2e580c48673 0x25423e8c04f03d2 0x862173c0c305ce 0x23ac2bc4417882e) (w 0x20ea485c96111d7 0x200241dc7bb05aa 0x20ec392830b05a2 0x20ee47780c49003))) (q (q (w 0x21e2477c2310e29 0x9dc39086990812 0x2392488c26f04f2 0xb2c37f48e58f9e) (w 0x138c0bd88c8922f 0x21cc38e88f10c0e 0xbdc4be836f0866 0x4b405f862d11d2)) (q (w 0x5ee21682e5090e 0x1d5c17bc4bb1171 0x99417684e3059e 0x1c7410c859f0b72) (w 0x20ec027862d12fa 0x4dc215851b02f6 0x115429d87ed0d32 0x121c11a87090156))))) (q (q (q (q (w 0x1fe432887df05ca 0x764345417b8312 0x14343fb8341109a 0xc8c18f817b0e42) (w 0xfb41de833907ba 0x1c7c1e887130d72 0x104383845511de 0x194404887df0456)) (q (w 0xe340c487f90462 0x3444d08698863f 0x169c3fb824d0d16 0xc7c3f583b10e42) (w 0x1c4c05586b90fbe 0x8d4384871f07a2 0x1c1c3fc865108aa 0x34611881890456))) (q (q (w 0xbda18fc0ab0431 0xbb427188f5059e 0x167c2dc85f304ca 0xc8c4be871d063e) (w 0xf74316851b06aa 0x494096842b085a 0x194422a83d10222 0xef41f687130ff2)) (q (w 0x2ac22a841707fa 0xbb61c587f90ca2 0xd0442681d90785 0x1c8428682f78a42) (w 0xf4435c83ed05da 0x268439a42ed8e3e 0x1a6428684af0812 0x1fac05987210fe6)))) (q (q (q (w 0x2ac35c80d105da 0x23bc243871f07a2 0x194422a82350e12 0x8ac02087070ff2) (w 0x34611887130312 0x1c7424f88050851 0x1fac49a853307da 0x20ac28f872109f2)) (q (w 0x2ac068870f076a 0x23bc243871f07a2 0x194422a82350e12 0x62411587070ff2) (w 0x1fba068c2310e26 0x1c8434c850d0a42 0x344137827904ee 0x1c2411587070e3e))) (q (q (w 0x3461188713046a 0x10f4192815f0595 0x121c29985010876 0x254402388ba85db) (w 0x127c0bd82c3058a 0x4dc216835505da 0x1043ef808d07ce 0xfec1fe82e511de)) (q (w 0x1fac1f687ed0d32 0x8ac38386510156 0x1c7c0c487f908aa 0xc7a023c2310e26) (w 0x5ee1c785cf0ae2 0x1a842d082cf0881 0x10cc21f81970432 0x104160809f0e2e)))))) (q (q (q (q (q (w 0xfec1fe88ef090e 0x1c1c32880ab0fd6 0x6243fc84550456 0x1154023817b0462) (w 0x1c1c0c487f90ca2 0x11e06882310456 0x5ac16786a10ead 0x15c43e7821d12a2)) (q (w 0x27e05585cf0b92 0x5ac3e786b70c81 0x1f420bdc7d70af2 0x5ec3614197825a) (w 0x18b434c804f0fa2 0x2ac0888145026e 0x10c033862c809f 0x1b0c3f080f703ba))) (q (q (w 0x15e408d8585054a 0xec434c85db0b4e 0xfb420484230dce 0x76440c40678156) (w 0x1c7c3ba884d07ce 0x1ae43ef804f00ce 0x6243fc865108aa 0x20ac28682350e12)) (q (w 0xb9a027c4870e42 0x8642d0858110c2 0x11c04f804f071e 0x1944055845505ca) (w 0x8ac38381890ff2 0x34447782310e26 0x13e1f38902808f 0x19dc43d8125082d)))) (q (q (q (w 0x1a641f6871f009e 0x20ac39087ed0fd6 0x1154023870f076a 0x6243fc86510156) (w 0x8d4384822b0e0e 0x8c447784870e26 0x8ac38387131222 0x11e11882350e12)) (q (w 0x143428f84870e29 0xeec05581290e42 0x1c24023841505ca 0x1fe43288455046a) (w 0x8c411587070312 0x1f34019817280cf 0x1f543e7821d12a2 0x72c04680930b4e))) (q (q (w 0x93434584510546 0x1c7c33b85210a6e 0xf441ec83d707a6 0x1c8409886b90082) (w 0x8d438480470252 0x1fe432880ab08aa 0x8c411587070312 0x1d407f80e88067)) (q (w 0x24ec3168059026a 0x12ac0df81c90e3a 0x1f7c345880f093e 0x194409886b90116) (w 0xa6439a890b0532 0x1a641f6871f0682 0x1ae401988e71272 0x4a4390850d0262))))) (q (q (q (q (w 0x115411a8709008e 0x6243fc86510156 0x19c387822b0e0e 0x67415340338462) (w 0x1c7438b85af11c2 0x1b9c4ce84d10bb6 0x14dc1f6824d0d16 0x19dc290834110ea)) (q (w 0xf641eb83d30e3e 0x143409886b907a2 0x24e41f6887880b3 0x9dc13a869900b2) (w 0x1c84019826f04e2 0x1c2402381290262 0x194422a82350156 0x1043fc82310e0e))) (q (q (w 0x15e2019c1890456 0xb1c221404783c2 0x1c6c3024067894a 0xfb41fb88f280eb) (w 0x346118871e813f 0xb2a074c9950d6d 0x120c0cd815f0bf6 0x3a438b86710866)) (q (w 0x123426e870f0e2a 0x1fe432880ab08aa 0x8ac38382790312 0x120c0cd894c81ef) (w 0x147c27d88ef0946 0x34424680f7076a 0x143409c40f78462 0x137420a80f70e42)))) (q (q (q (w 0x214207bc23101a2 0x96c34581f30996 0xa3a07fc4dd0d72 0x255c36b82c107da) (w 0x1c5430280ff0cee 0x1c84290882b0776 0x3dc38985550262 0x1fe432884550156)) (q (w 0x1c1c24680330312 0x3de11880d10456 0x3dc07fc2350e11 0x9bc07440f78462) (w 0x9dc07441738682 0x1c840b984090d32 0xed4387839f0aa6 0x5ce05585570e26))) (q (q (w 0x5ee1ef83e30675 0x19dc1f681250dad 0x1fdc1e1868b0eea 0x24ac46284cf02f6) (w 0x19440b987170866 0x148441587f9073e 0x155c39087130a1a 0x1c1c35c81890aa6)) (q (w 0x1c5407f84870456 0x8c406880f70e3a 0xaf432b40338066 0x3fe0b5821a81ef) (w 0x5ce1af83850f95 0x21fa0cdc3f50935 0xed44a7419d8522 0x78620482448397))))))) (q (q (q (q (q (q (w 0x2ca0f9c3b5026e 0x143c438424587ee 0xb6416b86e284b7 0xb0e1a38412851f) (w 0x18a4173c8630731 0x15218fc0af07ee 0x212449e40558912 0x26541cc432385a6)) (q (w 0xce6461841c864b 0x21d21c2c2e308c5 0xe2e28984d10532 0x120a1dec3e71031) (w 0x203a1eec9350a02 0x1a2c0d783fd895e 0x2ca0cec7c3033a 0xddc06640b387fe))) (q (q (w 0x1c34434852306da 0xbc21eec93507ba 0xd940f486030266 0xd961db842e8267) (w 0x147a20bc22b0e0d 0x1852220c50f08fa 0xf0a228c40b081a 0x1dd43c784a107be)) (q (w 0x66a231c64d0a42 0xfa441b419b8aa2 0x9614080248907 0x17da244c4f90c09) (w 0xb3c44d448d84c6 0x138e22d845902d6 0x16161a483430859 0xa26287847b0511)))) (q (q (q (w 0x134c1a783510539 0x76c08286a08b73 0xe1c0eb81d9020b 0x14602888a68b93) (w 0x173e23a847f0f49 0x17ee39484850e5d 0x95414184d10a8d 0x98413186870ce6)) (q (w 0xd3c3ba46038a42 0x142a314c5210a8e 0xefc1e085490486 0x14dc25785c7035e) (w 0x1484360880f0cb2 0x8dc2db46418a1a 0x1c4c0cd871c8b6f 0x1da424e419b8e2e))) (q (q (w 0x151c3ba84bb07da 0x1c22338c2d30a42 0x16dc386c6550466 0x1da613f87ec8b6f) (w 0x24022e4c5b90b91 0x75c350414f829e 0x220a3c7c38705c6 0x9bc46947c3825e)) (q (w 0x95409e82b10d32 0x7ec1bf84f5098e 0x15c42c187c30c5a 0x1c1c05583990bb6) (w 0x95623d83f50d72 0x1f36052811d0a29 0xbfc19381f709ed 0x128c219843b087a))))) (q (q (q (q (w 0x9542db41f788f6 0x95638e80330dd6 0x7d429285950e79 0x7be158874d03de) (w 0x218430e88a90e29 0x154438380ab0732 0x8bc11483f504aa 0x1f0c31641f58b6e)) (q (w 0x19dc2ed81430b06 0x1c1c05586d70732 0x1bac0fa81438222 0x16dc019822f0452) (w 0x154438e41f587ea 0x8bc238871484ab 0x2e40fa83bb0a3e 0x159a0fac4150b6e))) (q (q (w 0xdfc27b4595825e 0x165239ec51f0776 0x4bc17885e38bc6 0x2ac0b78436825f) (w 0x1d36055843685e3 0x8bc38b82f10e0d 0x8bc37547d187ea 0x7d411487d10fc3)) (q (w 0x145a0fac5b70066 0xe044a4843d07c6 0x1fe621987ed8946 0x1a82402c7610731) (w 0x158240cc2cf02d6 0x1d8435b483788f6 0x1d861ef85c08d6f 0x212605283ff1009)))) (q (q (q (w 0x1c4a15ac2b50589 0x121438a4851845e 0xed428f822f10c7 0x21f4459486990a2) (w 0x149419981c7035e 0xf9c0a381ab0a02 0x1ae443d82630bee 0x71e045822f0a3a)) (q (w 0x98c1f381470665 0x147c117847510f6 0xac20e3c08b038e 0x21f422d81d103b2) (w 0x6ac29284af035e 0x21ec13185f7028e 0x11c4219822f0d72 0x1b1c10e4147838e))) (q (q (w 0x24040b5803b0072 0x1f3c1cd82cf0d42 0xfb42bc81410faa 0x212440280c30d32) (w 0x2ac02984710866 0x8bc383870f0e2a 0x1fd40d54147828e 0x1c1c387887b03fe)) (q (w 0x1c3a0d5c22f0e2e 0x71e38b87070d3e 0x51c0d5c1ab045e 0x8a43f0886910a2) (w 0x7d62db803303ea 0x10ec21e8261064d 0x143c3e842618c0a 0x1f840fa85b70a22)))))) (q (w 0x44c28a42b18066 0x10aa193c0a507fe 0x2204429892d02f6 0x5060a083b50857) (w 0xc9234fc22f0e29 0x50434c83ff04fe 0x21440d580ab045e 0xa0c5110a1e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16321605477540953281576964),(4,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155816976),(10,10920940892388331790341),(11,1148550411634647238),(12,515044718053547161499015979150),(15,544759510679549850211432243333),(17,140204713033950),(18,945856316234981824461930242142),(20,2810177),(22,846840451219170722520232132615),(24,500916914047728736808634654312452399169564),(25,92915846938711),(27,113263121064073),(32,1491011),(35,10367534088570737860630),(39,9335065933273478979741),(40,812122821762932697843544432657),(42,9408879935013365555335),(43,65289410566464070132859025),(44,12806452371506402830086340104795806880768607160102131467493398),(46,74357719601440902302195838),(49,68009789024702986265403524),(51,8892375604549394178212),(54,2150158270771006118223683948429316),(57,6715326459403781218327),(58,76473782548155566501773474),(63,71636529450430094686429320),(65,1581110),(67,9335065929974206136480),(75,19948309149407446254534660),(76,9335137994716411764893),(77,1396220891536605206),(79,77078245241763155302670423),(81,11437274089914821238809),(83,84628054247701536751951879),(89,38386641791570352967720980),(90,9408979020804116619421),(93,71282447736864191190079033402181492757),(102,981897982156251301),(103,15571149016),(104,2064553),(105,9408924972659309617328),(108,9224371956933029240979),(109,911162558709727164256689332265),(111,21270224078386015904499766872292966448),(113,792320313167227023218662678549),(115,812120101089506725772176728089),(116,31133086873886978046615574),(117,8301958157414907936913),(118,3449113),(119,67405731857672160349945996),(122,871548476862218111512295497753),(123,9224412494277410963602),(124,10921224649951651635208),(125,139101979844796),(126,15089828501747556081668),(127,170435509936150),(129,77078356052838581608562718),(130,345766600163851215928876623872769630920854),(132,68009604521225754697244822),(138,2576121064631553076641315351355433),(139,316941969902780279293875576861),(143,70126147096801536703266948),(148,38386973837479376276873238),(151,2576145823432560149663351872585745),(153,21270224078386015904499766873299623953),(156,9335160485769869394016),(158,5132046386947922168615372374401169),(160,42041845599753308544278390591682060313),(161,32071317242566037023889628565940281369),(163,23112737946412617290030586907579029892791085113369),(164,9335183037310225391812),(165,1148557009375518910),(166,316951037510582242058978181158),(167,4990064567963310287396450707243142),(173,160531650748420),(174,1139543209762267200),(178,810742502202318980),(179,2596388618048038957796489825615894),(180,1026915284316102788),(185,2596428234849711257023324682379337),(186,10847144912193109417990),(188,9408663734191356371094),(189,1139534415615606964),(193,819750800968704134),(194,1139543212245352635),(195,1035923583082487942),(203,2596428230315353859132041122201617),(204,2548009),(205,594280740356562435908825702473),(206,5172640915810248617503006563475606),(207,3910984495092619116572),(211,14905541226988472623148),(214,139105000063069),(215,102266259734690),(218,160536012824580),(225,310374907631947240924395466014091417723028),(227,4665449439868364366314589049266196),(229,1085491220154228896),(240,5172633491494854340824332420513951),(243,631406246227570903356657623197),(245,62870599741582824055120008),(247,5132043909858622616824215166517393),(248,121509458256037),(249,631424986754742961525400789149),(250,5132058754558557771193225862373440),(251,5132046386646723839473382778634408),(252,8892393620597372199057),(254,1652879341253935148),(255,314470925933311835586177605657),(258,9224412492627606724791),(259,1612420065218322470),(260,76473782476094126723580058),(263,72846562344937563495145669),(266,71946574860353840919886549875855400968),(267,4722938491703528972326),(271,26599578080276729773211670),(272,4722938487855976472607),(273,8560320698774472663204),(288,1013430327178428571),(290,29319698144460634157424660),(291,626470506366937855769185632413),(292,1040457421158686884),(293,1148522920622260288),(296,887303695062114436),(297,1396207697866973206),(298,1080962875273502817),(299,851279847053607069),(301,8523413685532104114310),(302,316951037621289730848450134064),(304,42041906565857311517420139490540159144),(306,3481969),(307,1148557009375109293),(320,1720506457886023774),(321,1148524020670759074),(322,9335047906772287815708),(323,119303454654488),(324,15503794329),(326,860288145685758111),(327,2150190460839210870385628521054212),(330,111527244178577625526616072),(334,5152281742740121736583994464714894),(340,12618009843965538787359),(342,96718788372538105765691417),(343,9408924972660920205478),(344,5131927512966342724980561825947712),(345,140203907547337),(346,32039854985041848588976134),(348,89618654298214),(349,896305396087570564),(350,14631461010),(351,5132058759699407531524040141357188),(353,77078245453464782308622545),(354,262470492037462823644113813510),(357,112163609419908),(358,125358017388676),(365,252563344724350999821138575364),(367,71335183677961896854094021),(369,113263121064070),(371,1400671167065022486),(374,76473265985273361182818473),(375,76473782453559625508921365),(376,31133308239327158300123161),(378,2576145825547958968577912887386120),(379,9408979023552426246306),(382,16175128792),(384,1148557008100057247),(386,8560262140434176327816),(389,15053020595190753755202),(391,923326993851793540),(393,123314603042287727235702850),(394,932334193106534532),(396,986377388634980484),(397,119860593524899),(399,3579064714899979952159),(401,2596462900193347157634280218763326),(402,3468384250457521315862),(403,38386641791551661135831060),(406,9335115473968086614172),(409,626470203840285489743847989396),(412,555399311443214344427040748572495107866656),(413,119860593524916),(414,124826276857160326758129737),(415,1148550411634647206),(416,140204712902846),(418,1013430876934627488),(421,74357498236005667636035718),(422,2596366326361586435410575623372820),(432,71335183677961894706446504),(434,1013431975908999321),(440,9371959419221405409406),(448,9335137994716076212392),(449,1139514621720789020),(450,609138438938087854518983508102),(451,1144046262788145326),(453,1148557008703971487),(459,14093889002891228225567),(462,71939277553794800009076881),(467,981897982155882520),(470,9408979019151762096290),(472,15237433991633413005337),(478,9408979012004332454045),(481,9335178522162974015650),(482,89464679944441726964645896),(484,1080983771162443888),(486,131957436235919),(487,140203907670242),(494,5132046386042113369219328722149532),(504,106390195064580722116984864),(510,1148557008569860269),(519,1013431976714698785),(521,9408965509455546138830),(523,12080980022),(533,76472860098346497109917855),(538,15504023768),(539,3468384250457051414550),(544,15503917225),(548,13208364209916567281737),(552,9408843892471176093750),(553,2292130184724220264900957787332628),(554,12080840793),(555,8523404687681248616600),(558,1071984270166769830),(560,4685968444011913281567),(561,631425893670473104982833037336),(569,138553096519884),(572,153824911779835880272710558003357758464008),(577,9335047910077265846336),(580,1139546511585878204),(582,1139548159779283101),(585,4021795574921199894572),(586,13577380161132121882672),(587,54406310894558284276244503),(588,8486317494715026243612),(589,316951037621258197953403347017),(590,108202919607636518030991401),(592,1148557008704356527),(596,626473226634503924777362038946),(601,316932297389270077608584019990),(602,9408979020254293754028),(603,1135039063399170220),(604,76171219038349435975893196),(608,13503584176538181550126),(619,1080995317645164718),(620,1144046262788087982),(621,76775681939149551442460846),(623,314470925711950905053066805280),(625,4990062092083231716574321881571350),(630,316939248823444847516824272913),(643,8781695141208258961583),(650,28413003779731519931858964),(651,112163609419941),(652,9335137994715271078064),(660,1148555905367113890),(662,1144052860663316666),(672,38690312137562053356797984),(677,140203706269886),(678,1540300898059345990),(684,26296571794549288422514692),(685,67103463518287554891923598),(686,77078356052833639711621144),(687,911162558709727164257830248496),(688,135255501316297),(689,1823994134176776196),(690,1842008532686258180),(691,84628054184646193696636945),(692,1878051628054511636),(693,9335097462319832539309),(694,257522661258232982507327111193),(695,3210048751038095368212),(696,3547447),(697,89464679944432381115809817),(698,9408965512753745240223),(699,819740904289386517),(701,1400679964231917606),(702,2629913),(704,3514649),(705,3547417),(706,1013430876330582176),(710,3449129),(711,3481897),(713,3547433),(714,84628386437713650757304337),(715,1819512527466643500),(716,913631184310907908314039132185),(717,84628054391824420939399176),(718,3137847),(721,2292152472179321693110489315483668),(722,106390195001530327132381216),(727,3547457),(728,1085497268072390852),(729,9335178533160036696237),(731,524312),(732,5152323844489406599036548953661590),(733,2941257),(735,9335043396581295685780),(736,981897982156013608),(737,125358956986572),(738,900800198816596040),(739,981897982156210240),(740,345766766479614919145142971446618248962198),(741,2596366326361660222386870461579272),(743,16175145062),(744,2810153),(745,9335047902374241239068),(746,3449175),(748,14093889002892973367390),(750,77078355863643419344109598),(751,138548264091780),(753,106691282645680633195692049),(755,3514721),(756,1144034165945630846),(758,316946806196354540473571155985),(760,3449191),(761,3481959),(763,1139548159779242141),(764,846776247694557221),(765,128105319039030),(766,1396163717401862163),(768,9076843046387409870919),(769,77078356160925530810269724),(770,1139548160853319868),(773,3813571725788028250200458065588537836364152836),(774,8855337958878606925848),(775,119860593524822),(776,3416405),(777,2596462900193605457090606491222064),(778,981897982156128310),(787,6490967831602653311990723890348064),(788,1148557009710866622),(793,1148550411634589793),(794,1035947774888738918),(800,5172640915810396389631573976531008),(805,1148555358832697503),(811,1126026915805282482),(812,140204712763580),(819,76473302878739515617616004),(823,711654513232298005),(824,347130056084667141846233827430710645284905),(830,900803498021822473),(832,9335137996364538290321),(837,1139514621251829917),(841,9408979023553701380321),(842,711649014467035166),(847,1867969),(848,127008962560166),(856,900799093062967305),(857,139102919237789),(859,255042247670882103814695059464),(861,1396163716931960851),(863,14093889002892771942487),(865,84628054391829918900232200),(866,1008926177124515936),(869,262470492037476332793191841836),(871,16576921702),(873,28413003779744164785365012),(875,28413003779744164785397785),(876,732948758863635599490994716676),(877,1144046261780881473),(878,98965845491844),(879,1139540462862180517),(881,262470492037476332790507159556),(883,1540282755445891094),(888,864795044384989340),(889,238048428613654),(895,76171182117838041390874820),(902,12885426200),(909,1139514621721690274),(914,1842008533156143110),(915,1148541615004549255),(922,77078097798411661318832287),(926,609139345816947037719718199441),(927,9335178533160573698252),(934,3468384250457051414553),(938,76473782548131927001776290),(939,1035937877538299975),(940,9076870068535266394247),(941,631425893670432554441829171358),(942,26599578080276729773211679),(943,1080990366486749295),(944,76472860120867245636517928),(945,106389641527147772022104089),(946,111528129662833258088038480),(947,11806767457876792705056),(948,4722938488406671810591),(949,71335183677961894102401192),(950,27808540784355812424450056),(952,5172623588277066692111766601851025),(953,8043708269822869651590),(954,1148557009710989502),(960,911162558709718157057434591273),(967,628946084324734182054233178246),(974,128453091209504457738747952),(980,631424986976153428354602909855),(984,9408699767386824523935),(989,12617969311018197114887),(991,8302034751047320469649),(993,84628386437713650757320721),(997,12618036870511575359561),(998,29319919509905212927320084),(999,3383639),(1001,316951037030890314055526252569),(1002,3383607),(1003,217896187293743957622208512008),(1004,10330568524683647590420),(1005,14093884491596093202494),(1006,1013429226996031622),(1007,98966516727829),(1008,12953387048),(1009,11437373174605322436639),(1010,140204713017564),(1011,3383679),(1012,21269757543339866656112722941657268249),(1013,38690312124049605140135958),(1014,42041724001886446677280984940200493224),(1015,9408965512753745215647),(1016,4295295000),(1017,129757137502334),(1018,15906275440),(1019,140204712886460),(1020,5132046386949029135409725048258728),(1021,28413151358217948825681940),(1022,2892087),(1023,316951037510550711913650257952),(1024,9683608108583830789752077264584320387134624276488),(1025,9076622340864583655447),(1026,28413003779727671439818760),(1027,128103305773080),(1028,2892119),(1029,257517825001475639486164705288),(1030,2892097),(1031,140204713017532),(1032,14093889002891697987639),(1033,314470925933316346883594305558),(1034,119309092462664),(1035,16576921686),(1036,127008961519655),(1037,3023207),(1038,1139543212245614780),(1039,10201071640),(1040,77078356160942575187378334),(1041,1139548159443640477),(1042,111229994015636605253779504),(1043,1139543210634682525),(1044,316951037510537185169835950112),(1045,17114661080),(1046,3383655),(1047,9335137999664684245200),(1048,2596388618048186536244432255549472),(1049,9408852906269245431961),(1050,1139548159779184797),(1051,135255434207433),(1052,38690311993429820635922464),(1053,2109588500407897874208609993408520),(1054,442392),(1055,9335128965523971645602),(1056,2596405940442917354560615908376584),(1057,15532901661179784798246),(1058,71637415024765417651994760),(1059,2576145825245727513670406363398166),(1060,38386641791551660867354632),(1061,96718788507663686974177311),(1062,1148557009711120606),(1063,1139548706112372898),(1065,1013432525396541599),(1066,12618144956902229598278),(1067,9335097462319832735940),(1068,9335097462319832735908),(1069,8892344074404334141599),(1070,316951037030921854098539528224),(1071,4503148070659668846165739286274198),(1072,3514711),(1073,15638012084),(1074,257519941175138851241958342664),(1075,10921224649951651635236),(1077,8707908163813707849909),(1078,316946806270231605805735870502),(1079,100067437764742),(1082,1148557009711120574),(1083,124524082295756912652320816),(1085,98966515687445),(1088,9335065929974206242976),(1090,1144000077460652053),(1091,1044961022798503973),(1092,1008892088639291413),(1093,21269940112270350741253668589885849632),(1094,129661131472797063147208772),(1095,900805692213108757),(1096,594283460661206683532781674650),(1097,9335097462319832473764),(1098,11437553313091718209561),(1099,864776896871931929),(1100,16912916544),(1102,9076843046387410083975),(1103,7010483411371250794591),(1104,2109588490735310590562870363340808),(1105,1265559879641776150),(1106,12655042965143628341342),(1108,945855407658607864657497301086),(1109,255042247670882124157874913302),(1110,21270224078383899693974583369707757585),(1111,9408965512753543889007),(1112,1080943079768596521),(1114,1540282755446284310),(1115,1013430876934242399),(1118,1080969466973855761),(1119,316941969902780279294546862111),(1120,9335119980315284979874),(1121,123314603042287727034376258),(1122,1148544913740521641),(1123,96718788444595699669344288),(1125,139102986404027),(1126,262470492037476332790977044486),(1127,2596363850481581683160314617733140),(1128,84628054328766330044620822),(1130,31133086873880930262630407),(1131,1139542110049312935),(1132,10330573020586693566469),(1133,4605248180335926218953787019278826513593679876),(1134,15680200863405396246536),(1135,2109588490735310581555671108583432),(1137,9408947493957323702462),(1138,15237906869594286907417),(1141,154485544902678),(1142,15975276702193544249352),(1146,886437612163822146243544145993),(1147,2941239),(1148,1945625416291958846),(1149,475423987851778368209047707673),(1150,2292174757820739162940198594191366),(1151,2596388618048038926244901134958600),(1152,609136625549358428175966994566),(1154,70126110225837986101665990),(1155,1148557008569901229),(1156,1860020734655774742),(1158,1135039056150536257),(1159,1135039060378656865),(1161,316932297130984129881297903638),(1162,76473782282416794570039350),(1163,623994323909329235074046558340),(1164,72845455265533977341075596),(1165,9408965512754818834591),(1167,9224480046622755741874),(1168,711616023815725079),(1169,11474343210751126437896),(1170,123159866572825),(1172,9076870068535266394238),(1173,1148548762434330850),(1174,8302007724501753921695),(1177,9224480046622554079378),(1178,1139548160853319900),(1179,8892375604549595537584),(1180,316941969976585270539126571030),(1183,21269940117222110898395189689482346528),(1184,8892375604550803300525),(1185,9335119980314076512296),(1186,871548476862200096563560718367),(1187,1062977070912282788),(1188,129757876101316),(1189,130857387728993),(1192,12617969311017995788313),(1195,436886549196644374),(1200,84628386437726844896854036),(1201,9335137996365947928757),(1203,3210048751038095400985),(1206,548888),(1207,127008961847393),(1208,84628054328761381772509201),(1210,12987079838376353341469),(1216,74357719601440902302261449),(1217,9408884439714182586569),(1218,1148555360108077278),(1225,1148550410023714975),(1230,9408979023553700946079),(1232,1148557008301318303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc0a0822f0e0d 0x1f8415881f50a22 0xfdc3e641418066 0x7d611787208357) (w 0xa2c0f7427f8a42 0x1ae42ee869909ba 0x10c1aa807e83df 0x31420c82ab0506)) (q (w 0x7bc079811d1042 0x160c2f087c30c5a 0xe641f085db0f9e 0x27c35c887b0286) (w 0x84c20a822f0e42 0x14dc1e885350156 0x21ea03fc44504fe 0xcea08ec26304be))) (q (q (w 0x21ec14183e10c52 0x12bc11787210d72 0x9fc29b85350662 0xefc19d411d823a) (w 0xa0c3ba86290287 0x1ae432c87f7120e 0x1b4a0f7c22f0e42 0x1c8413f8127013e)) (q (w 0x7bc131825f0cee 0x5042db869f023a 0x14340fa425f8106 0x97e0a0825f04ff) (w 0x1dd408983ed0dad 0x123414186990cee 0x148438986b90aea 0x7d4483822f0227)))) (q (q (q (w 0x97c0a085b70d3e 0x5060a0827f0106 0x133c268868b0c81 0x7d636084331296) (w 0x252a12fc4850ac1 0x5743a785510502 0x89c391427f87ea 0x5a409b801e8503)) (q (w 0x7e29c81c50666 0xb3c0c885d112a1 0x134c22d845902d6 0x171c02981ff0e92) (w 0x97c21c84ad0e82 0x6bc1138723003e 0x14042928159038a 0x174c41a85bf0a72))) (q (q (w 0x1b0401986ef0e8a 0xe0c045815d0e9e 0x16dc048867b0d66 0x1d2200fc1410e12) (w 0x18743a385d904fe 0x7c2a883f50176 0x1c240ae874f0b6e 0x25bc3a4401f8282)) (q (w 0x218430e85d90a7a 0x6462a883f50732 0x1c8c07fc0ff0d41 0x1f3c1cd8227059e) (w 0x1adc2bc87490faa 0x97c3a080530186 0x7c3a381910e8a 0x1d3c01986ef0b6e))))) (q (q (q (q (w 0x7e0a0870902ba 0x7c13fc0ab0501 0x7e0a087090b6e 0xfb42f982071099) (w 0x8640b783250b3e 0x12bc3a4824b0e46 0x18a4137874703ea 0x19ec1c18483101e)) (q (w 0x1bbc2db809105de 0x1d4c29087090066 0x19020fac141003e 0xe2c103c4cf0e36) (w 0x92e36084331296 0x225c081840d0905 0x6ac34e851505e2 0x1c6c1fe87348207))) (q (q (w 0x225a140c7750532 0xfb428a81031046 0x1a7412587490502 0x16dc0fa81ab0e8e) (w 0x1c2436080330dde 0x50400f87530a42 0x213425082068207 0x20143a483ed0866)) (q (w 0x97c3a080530d6e 0x20d433d80910e8e 0x1bbc2db81030e8a 0x148438486c10066) (w 0x9fc0a0801f0ea6 0x7e0a087090b6e 0xfc4022835900d9 0x24c062841d0b4a)))) (q (q (q (w 0x1f3c2f085db0b06 0x10da081c3f50732 0x5bc286875307ea 0xcc377850f0e92) (w 0x7c28887230156 0x23720fac5b70282 0x18c42bf804d117a 0x81e088813f0182)) (q (w 0x171c20182410411 0xed4103892d1102 0x24419387410d3a 0x20d43a7867b03fe) (w 0x7d43a2870902ba 0x1d24391816f0156 0x143428785110ea6 0x1bbc00f84f909fa))) (q (q (w 0x7e01985b70282 0x7c3a5822f0e31 0x506262845c803f 0xc01a82cd0605) (w 0x1c7412a88a8806b 0x105428f83bb03ee 0xe64430861d046a 0x19441fa80830156)) (q (w 0x1a620fac22f046e 0x11a444a871d027a 0x98c0fa871702de 0x18b42b886b910f6) (w 0xe642ed85830f86 0x1c5404180ab07ea 0xeec32882350dd6 0x8bc11b84150a3e)))))) (q (q (q (q (q (w 0x62c21b413d88ca 0x20c055813d100a 0x8bc1fa86510dd6 0x4f600f8237046a) (w 0x24408e860300fd 0x20c39082350dd6 0x1a7a03fc22f0e2e 0x1b4c093860303de)) (q (w 0x148404f808300fe 0x1cf203fc22f0e42 0x11a438e87f503f6 0x160c3e1862d00fe) (w 0x2ac04f83990bb6 0x1bac39080830a42 0x8d411b813d103e 0x105400f8465045e))) (q (q (w 0x217a04fc70d00ff 0x5f4082411d869e 0x41408e8386820b 0x6443a34105851a) (w 0x1d3c11387230156 0x1fc04f870902ba 0x190438d8708813f 0x10cc4a584cf09a2)) (q (w 0x1c2208ec6c10e8e 0x57438441278462 0x49c37784690e9e 0x27c3a9811d0e92) (w 0x19a203fc01f00fe 0xb9423686610ff2 0xa1c32f87f10cc6 0xed4394409f88ca)))) (q (q (q (w 0xed40a3411d8e5a 0x27c38986eb0e2e 0x8dc11a822f0a3e 0x7c232807f0452) (w 0x51e1da870e827b 0x4f4375846b0e26 0x1fc11a822f0a3e 0x44a09ec01f08ca)) (q (w 0x1c840418715120e 0x8d4117851f013e 0x7c232807f046e 0x11a409c4083827a) (w 0x8d409e80830dd6 0x20e00f807f045e 0x11b43a7815d0fd9 0x10cc3a084650312))) (q (q (w 0x44e09386ee813f 0x1d141da8747013e 0x7c03f84650a3e 0x11ac089409f8106) (w 0xed43a0809f0e92 0x1fc28f80830e8a 0x1c5a03fc01f08ca 0x982041c50f045e)) (q (w 0x11a438a871d0fea 0x20c27d84f908ca 0x8d43758235045e 0x20e03f801f045e) (w 0x10f416481c102c9 0x1d0425186050876 0x8cc234846b0e9e 0x13e423287f10472))))) (q (q (q (q (w 0x1d243a3865509f6 0x1fc041801f0a1e 0x8ec0ae874e813f 0x7c089818908d2) (w 0x27c05c850f0e92 0x7e03f85110106 0x10da03fc4c509dd 0x10fa041c0b102da)) (q (w 0x10fa04fc43b0cce 0x117a089c2c902c6 0x57c12441278076 0x744283413d8592) (w 0x57e2bd821a82bb 0x17120b6c37b0a31 0x6460088009001e 0x215a0a0c2dd0281))) (q (q (w 0xf8429b41ef858e 0x7de21087f683eb 0xe2c2558291035d 0x13d20fdc80f0296) (w 0x6ec278420785f6 0x13144c042098956 0x7360e684f08453 0x8d63c383b50f45)) (q (w 0x4a120c3b50f31 0xda41bf841d0bc6 0xee411d401386aa 0x132c1d642498a3e) (w 0x1df2125c68b04d6 0x133427742418482 0x7360eb81cc84ab 0x13da130c0b90475)))) (q (q (q (w 0x1dac21e82ff0372 0x11fc219894904c7 0x10cc4a480cf05be 0xd84302426b88fe) (w 0x11fc25184f909f6 0xa0e25d84ee84ff 0x98e23f82630875 0x1484407891b0d15)) (q (w 0xc0b2428b8946 0x19c0bc81c1030e 0xefc28a83eb013a 0x92c48d830107da) (w 0x16bc31341658c0a 0x155420d85eb0ffe 0x1a640b2872107ea 0x1ae41e884a30356))) (q (q (w 0x93400f87130262 0x200c41841658c0a 0x1c841fa85551272 0x21ec345824b039a) (w 0x4c4302824d02ca 0x98c38985010a12 0x1c3c11d865104be 0x9fc28f88150d72)) (q (w 0x11fc1c083d104d6 0x1c54251801f053e 0x147c11683ba82cb 0xa443d841798a22) (w 0x6ae1698114830f 0x5ea0e6c50d0d25 0x1fe298842500fe 0x10ec21e80fb0a2d))))))) (q (q (q (q (q (q (w 0x11fc25186050a02 0x1a64146810c8497 0x21241a881bb013a 0x1f7c27784f70d6e) (w 0x109c21080530272 0x10541f3817b084a 0x84c0bc822d107a 0x1ae428f82e509ba)) (q (w 0xb0444685f482f3 0x13dc221849d06aa 0x8240dd81c10976 0x2bc34c828b04da) (w 0x19c4137823f043e 0xedc38981ab0e42 0x5e4383823b02de 0x1ae438b875708d6))) (q (q (w 0x9fc135851f0496 0x1c54251847f0702 0x594172801f053e 0x11bc4a341658dd6) (w 0xe9c14485c482f3 0x7060048011001e 0x972012c5010049 0x21d2104c539093e)) (q (w 0x143c41b425d89ae 0xd1420185c084c7 0xf9c09b804f1102 0x78609d81e084d7) (w 0xaae1b384070851 0x922158c5251181 0xfa42994249890a 0x8b42ae42c9895a)))) (q (q (q (w 0x198a124c50d0492 0xb3625d84bd1296 0xb7e05480451009 0xbbe12f85110475) (w 0x124a17dc5c91295 0x252c39843218642 0x2402199c4bb097a 0xc0434c433b859e)) (q (w 0x1b4a1a2c3ed07ee 0x3f4189434f8262 0x30446c841b083a 0x16a42d680ed0bce) (w 0x19640a185368183 0x9bc12683410c52 0x143429082ad054e 0xd1406041438262))) (q (q (w 0x194411d81310286 0x1c54242851f102a 0x1c64387829f0aae 0x59438e81e50e16) (w 0x7c37587210a1a 0x9dc3f786988627 0x20cc3ad434584de 0x6940bd8367080a)) (q (w 0x97c1da84b50fee 0xed40f043618a1a 0x2bc17387e283c3 0x1c4c12f87148707) (w 0x1c84286870f0626 0xfc602280c48627 0xd64461806d01fa 0x169420d841d07a6))))) (q (q (q (q (w 0x16a42d680ed0bce 0x194409881430126 0x1c54242851f102a 0x79438587190e1e) (w 0x1c7400f85570a1a 0x1c54130824881fb 0xfb41fb86990602 0x59400f829f01fa)) (q (w 0xc4c39086eb0e1e 0x176c02688ec81fb 0x46c0a283990c5a 0x1cfc34c8881014a) (w 0x19443ef83e703e6 0x97c1da8521003e 0xe0a0f9c2630a1a 0x78441e869902de))) (q (q (w 0x148400f81f30172 0x1d6a0f0c2630e2e 0x4ec1168361047e 0xd9c1de842f0fbe) (w 0x21341a0841303b2 0xed413181e107da 0x143418980fd0e26 0x7c14f87210a42)) (q (w 0x1bac38786b902ca 0x12bc09a810481fb 0xf441ec85390cee 0x1ae44a584bb0ffe) (w 0x7c38e85530a76 0x822082c3f5082a 0x1c5c3ff846907a2 0x93438a81050ebe)))) (q (q (q (w 0x1a64316809d054e 0x2cc09785150182 0x1c6414f88fb0262 0x1c742a981e50e16) (w 0x532082c3f5003e 0x11a4097c27902de 0x8b43af87170e0e 0x1c3c08286510512)) (q (w 0xfd400f871d0aa6 0x6542348174820b 0x16240d381b3031a 0xa94153856304f6) (w 0x16b42c880a9017a 0x1f4c04680930206 0x154c0f281310176 0x18b205dc3f5003e))) (q (q (w 0x1a64099809d00ae 0x1c1c23084690252 0xa24116875f0e2e 0x22c05d8651102a) (w 0x1c2c38c870f020a 0x7c38e855303ca 0xbbc38a405787ea 0x1c1a05ec01f053e)) (q (w 0x154c05e822d025e 0x98c38b8469003e 0x2f438941038dd6 0x2f409d842a817b) (w 0xed408183ff0d32 0x1c4c131875f0e26 0x1c7438780fd00ae 0x23fa02bc6eb02ca)))))) (q (q (q (q (q (w 0x53a05ec13100a6 0x1d9427540fd8006 0x203c29b849f07a2 0x4c42d141038a42) (w 0xb3c14a84e6820b 0x1dac35084bb093e 0x11c40d0817d0a0e 0x51403e412f8866)) (q (w 0x195c165811e8267 0x1e2388155000e 0xef434581f50d89 0x133c29082c9000e) (w 0x11c4219892b09a2 0x14dc1588538823f 0x18a412e41758d16 0x20cc161884c831b))) (q (q (w 0xd7c05e41a78812 0x7ce24f878083c3 0x1a843c7803d0211 0xa340be850709a6) (w 0x14dc00385b30d16 0x1e23883e70592 0x89426980b70f1d 0x143c0be82930a0e)) (q (w 0xb2c04f40b788e2 0x11640c082e2813f 0x27a0c0c38708b6 0x60418b82bd000a) (w 0x12b4378826d040a 0x10cc2998537095e 0x12bc36f8892800b 0x149405b81ae813f)))) (q (q (q (w 0x143c002809f0a0a 0x21da002c43308e2 0x27e1ab833d097e 0xb3c17480f90d41) (w 0x1754132839501b6 0x187c30c861b0b26 0x3e60f2846d0d7e 0x1074345812b0ced)) (q (w 0x40e2ab86b90206 0x9bc33b812b0549 0x40c1f68341033a 0x1f3c2f382a90d32) (w 0x18242ff86070b5e 0x36c41e80c90196 0xeec25d84d10172 0x79435c84351296))) (q (q (w 0x1fca064c557082a 0x175c1e8826503e6 0xd7c236839502e6 0x1c5c17287570aae) (w 0x17fc416849c8197 0x12ec14b80db0e0e 0xfdc42683410d32 0x1c5c3ab80cb07da)) (q (w 0x1c84286846d05ca 0x1c52065c55706be 0x32623682e50192 0x7c065801f06be) (w 0x84c24b41038e42 0xb9402981c70d6e 0x69c34c41738e2e 0xd140b7821f015e))))) (q (q (q (q (w 0x19440c0c3b7107a 0xb9438b875702e6 0x1c4c390850d0a42 0x1a8439382e282e7) (w 0xf0c0b584ad0682 0x4940bd84530fe6 0x24ac32884cf09a2 0x11c42198677076e)) (q (w 0x5cc38a811f086a 0x1ae417281030e26 0x1bac00f871d03ca 0x59402b87210a42) (w 0xd7c06487208207 0x32600f871d0196 0x1b0c38383b10af1 0x134434c83ed075a))) (q (q (w 0xef40d089a10942 0x7c32887df00a6 0xedc21a40cb8d72 0x11c36140cb8196) (w 0xef44d08699014a 0x7c32887df00a6 0x2e40c040478d72 0x32c38b8757008e)) (q (w 0x40c06487130e2a 0x7c39085210a1a 0x15c0b286eb05ca 0x37c13c883c808f) (w 0x2f438a894b0976 0xfd400f855303ca 0x11b420a819b06be 0x20344a240bd8e3a)))) (q (q (q (w 0xb5400040c99096 0x1f3c00a8855116a 0x18242ff82790b26 0x252c25d855f01be) (w 0x2f405d80c90e2a 0x154c0f2870b0e32 0x66c1af83f5003e 0x638e846d082a)) (q (w 0x1db205ec3e702e9 0x4941e888df110e 0x1ae414f8677000a 0x11c4375871d03ca) (w 0x141405b40058866 0x1a640028007017a 0x8ec32880530166 0xa7c38a8435076e))) (q (q (w 0x11b435c82e5003e 0x4389853b0e3a 0xf8c42940058dd6 0x4ec1db843106ca) (w 0x18b401b8132800f 0xd8c35084d303b6 0x5f4283815d06aa 0x1f7c02980bd025e)) (q (w 0x10d41db823b0ca2 0xa7c002871508e2 0x79423686b905ca 0x4389801f0e3a) (w 0x16ec47a40058dd6 0x2a405082c505e6 0x1c2c38c80530d6e 0x1d5c38b871d08da)))))))) (q (q (q (q (q (q (q (w 0x206c06d403785ca 0x1c3838355093a 0x166406d4007845a 0x4fc1f3842d06aa) (w 0x22b401b862d0fbe 0xfec34c80070ca2 0x1d5c24d83ed07fe 0x1c4c002875f0e2e)) (q (w 0x11c2a9809f0002 0x1c74375846d03ca 0x59400f805705ca 0xdd403083348003) (w 0x1625682c707d2 0x154c26f86011051 0xf2c15e403787ea 0x76c1c240478112))) (q (q (w 0x942037c07100de 0x120403340898042 0x2de23b814080cf 0x3d2064c4770451) (w 0x25b404b40cb8752 0x3d615b82da812f 0x142081c25703cd 0xe9436b405188da)) (q (w 0x4be1d286d2823f 0x16e2099c1390e3d 0xadc1474139899e 0x5061d283268277) (w 0x1ba0aec0b111a9 0xe9428a406f83aa 0x37e2a880de82cb 0xc7a094c3a10251)))) (q (q (q (w 0xeac35b41738742 0x6061ab82f482fb 0xc20cdc51308c5 0x11a40034031892a) (w 0x5060488140800f 0x676092805311bd 0x21ba0d3c2270001 0xb7406980b7006a)) (q (w 0x55c0fd841106d2 0x20ac1e789850776 0xd632c852108ea 0x9a42fb86b30f56) (w 0xd205bc2330a42 0x14844c28537077e 0x73c10382ae806b 0x55c01a871b03a6))) (q (q (w 0x130c1e7814b0776 0x1eac11984751056 0x4941f6811e806b 0x19fc394865b130a) (w 0x2dc01a82630f06 0xd6290801f0466 0x8c05bc4cf0b85 0x7c397834f07da)) (q (w 0x1924206884c81a7 0x194c0e088bf099e 0x143c00f855701a6 0x208c32c83d10f2e) (w 0x8cc29082690d66 0x1cbc2be87d881a7 0x155c0f28131055a 0x1dd413787970cc2))))) (q (q (q (q (w 0x196429b83eb077e 0x1c6a0a5c521003e 0x2ac34d86bd0716 0x934098834d014a) (w 0x1c6c1c586488383 0x191c32683d9022e 0x7c2ab81c10ca6 0x1c6c1f684a08383)) (q (w 0x197c3688125023e 0x52c0e0872d0d06 0x794287823301a6 0x8cc32d40d3803e) (w 0x34c131877a8297 0x3fa01ac7af006a 0x15bc2bc82cf0faa 0x19b409880ab0fb2))) (q (q (w 0x1e1c13182330f46 0x34e01a801f0e76 0x14dc100891f0791 0xae438d81af0cb2) (w 0xf3c290850f088a 0x71e15d890081ff 0x3c00880090636 0x79e21986b30592)) (q (w 0x14dc100891f0c29 0x1af438d81af0cb2 0x90c0d741f38a42 0xf043ba865702aa) (w 0x196429b83eb077e 0x24ac26885210a1e 0x1c6a0aac4710866 0x15ac0aa81c10da2)))) (q (q (q (w 0x10cc49584d10466 0xf7c0c8415588e2 0x1b2438d87f70cb2 0x7940f3815504c6) (w 0x24ac26784d101fe 0x10cc2b580d30a42 0x143c00f803508e2 0x1f541378218806b)) (q (w 0x34e1f685790eea 0x4c41a780ab0fb2 0x98c11986f90c9e 0xd437a86ed0e0a) (w 0x166a01ac50f003e 0x8cc336415580a6 0x1f1c0f285728383 0x11640b588d70496))) (q (q (w 0x163c4a882cf0d42 0x5542bc857f0f9e 0x10cc23882e50a1e 0x7c39d87af0382) (w 0x34c40241e7806a 0x7d602980ab02aa 0x8cc287872f0cc2 0x254440c857283f7)) (q (w 0x15e42bf87cf0b1e 0x1c6c0fb420582aa 0x794102864d0336 0x13441dd80ff03e6) (w 0x15ac4958233099e 0x7ec2388433086a 0xb94287801f03ce 0x8cc32740ff806a)))))) (q (q (q (q (q (w 0x1fdc32c87608337 0x133c26883bb0e36 0x10cc21a892b0466 0x1c1435a86fb08e2) (w 0x69c01a82e501fe 0xfb409740358002 0x10c4214811101ff 0x79e1f386b306e2)) (q (w 0x7ce2bc87d50435 0x20fc29a41f792c2 0x5b41bd84f909de 0x128c0fb87a304be) (w 0x5b624286e90f8e 0x64c2d2804911b5 0x1f542c785eb0d76 0xfbc2bc857f0b06))) (q (q (w 0x1b6c1a7813112c2 0x2ac0b787c10f46 0x7de0f2846909ba 0x1a4409281f30fb1) (w 0x5b40fb83b503ce 0x1e1c00f816f0156 0x5f20b6c1c10f5e 0x5b40e080530156)) (q (w 0x1043db87050e76 0x12a422887a882db 0x1484286848b04ce 0x1d9c32c41c18d7a) (w 0xa041f684510182 0x1cdc0f285570e5e 0x4c4122869b0382 0x1af42868041003e)))) (q (q (q (w 0x97c39741c18e66 0x1ca40e0872d0a1a 0x34c4b041c1907a 0x143400f8799069e) (w 0x1f5404d40d38156 0x26e1f685790eea 0x2ac00f834f12c2 0xfb425d802283cf)) (q (w 0x5bc05582f102be 0x1e7c265807482bf 0x57c1f684690046 0x79c368852105e2) (w 0x1d6a011c50d02de 0x8c3cb40758502 0x1434069816f03ce 0x1df412f87a48047))) (q (q (w 0x7343d540d38a1a 0x4ba0afc15f08d2 0x19fc09287d90136 0x34c0b7815f04be) (w 0x7c0558023106a 0x8e0e085210a1a 0xa641d3871b0cb1 0x191a04dc40d0816)) (q (w 0x34e1e883d91046 0xb1c32c820d0885 0x102c1d3415f895a 0x5cc32481cd881a) (w 0x5cc32441f3803e 0x201c0af81f30502 0x196c286801f0cc2 0x97c33041f38c9a))))) (q (q (q (q (w 0x8c32d81f30cbe 0x1bea011c50d0382 0x9141f686970502 0x70635a801f069e) (w 0x70437c825f0df5 0x8c37a86ed0c9e 0xd40d3816d0a1a 0xa443aa40238002)) (q (w 0x4119802283e7 0x147c23f872e8047 0x105408283bb0e6e 0x7c05c82d305ca) (w 0x1024140872e820b 0x29434d81050e5a 0x1af4286805302fa 0x7d2052c731107a))) (q (q (w 0x198a082c0a50a1a 0x26c14041f58466 0x143432686490cc2 0x1aa414c81f28137) (w 0x26a0f9c5210daa 0x9bc10f80af0466 0x11ac169850d0ce2 0x198204dc1f502de)) (q (w 0x102414041f78466 0x81613b875c83f7 0x193432f81fb0c91 0x26c0fb82050466) (w 0x4140fa816f05a6 0x5b4286801f014a 0x49441a86748137 0x7c0e0856f0df2)))) (q (q (q (w 0x1a5a052c5210a1a 0x41645f83ed0502 0x1bb416980a50335 0x5b4011809b0dfa) (w 0x8e0008035034e 0x153420e833701e9 0x160c2ea85e711b2 0xfd430f86190c3a)) (q (w 0x12ec48a87fe806b 0xd4012872f1296 0x4c416f81650142 0x1cb432983f50aaa) (w 0x111423d82630466 0x1ffa012c729003e 0x1acc1e880130506 0x9a4251881d104e))) (q (q (w 0x1243e7860a8027 0x6cc27288df0bfe 0x9cc13d819f036e 0x20a415383d707a6) (w 0x79425e80c10ffe 0x384009873708d2 0x104098872f05be 0x1ccc00f855507ea)) (q (w 0x13bc1bf862e8027 0x160c39b85950946 0x1ffc2f584bb0666 0x4c33c83d912ea) (w 0x1ca409885fb0e5e 0x15541fa80250e62 0x1852009c83d003e 0x4dc35982ab010e))))))) (q (q (q (q (q (q (w 0x181201ac26907ce 0x18ba043c4a310d6 0x182409f85830ace 0x127c30a84e5125a) (w 0x14dc29a83df07c6 0x16ac24f879c8137 0x83415380a5887a 0x154c25e809b049a)) (q (w 0x21c39b846903ca 0x121412f84f909f6 0xd433c81250e5e 0x20f400f80b30d36) (w 0x1cc4009872d023a 0x1e5a009c729004a 0x7c055812904c6 0x148c16380cc804b))) (q (q (w 0x21c064894902f2 0x10cc23d850f0946 0x240401d85c8806b 0x143c16e839d0d42) (w 0x41a04dc43308f6 0xb8403486a10076 0xf8406b80d90632 0x4d404d86c50a46)) (q (w 0x1613186d1000a 0x143418125119d 0x1fac0f2863b07da 0xd436d879f09da) (w 0x1a9c01284330226 0x14ec14f847b04c6 0x2ac09480b304f2 0x1e5a012c01f0026)))) (q (q (q (w 0x72a01dc0ab0252 0x1f641cc811107da 0x8742d0858110c2 0x7c13c87a502de) (w 0xfb43f5409b8156 0x1aac3d9804f0aa6 0x22da060c01f04f2 0x21843ec83990222)) (q (w 0x5bc10e85a10b02 0x2ac13c83e70182 0x188a060c01f0166 0x4b409283ed0f7e) (w 0x21843ec83990222 0x5bc10e85a10b02 0xed404d80c10f4a 0x2ac00f82790076))) (q (q (w 0x13bc0e881ae8077 0x9a40c2809b89ee 0x1a0c251837f0d02 0x4b4092879f0c76) (w 0x160430f87d90fb6 0x5bc10e85a10ae2 0x4a413c87990da2 0x306242801f0156)) (q (w 0x4940f28553119d 0x32613c86870f66 0xb3c311837d060d 0x254409681250086) (w 0x160443087d90186 0x3240b7821d0b42 0x13e427d8835010e 0x121406083b504be))))) (q (q (q (q (w 0x7c13c80250076 0x642012c0130156 0x4dc359882710b6 0xca41b781908077) (w 0x1fac31b83ed085a 0xec3c1855309da 0x9a435981370a72 0x1a8c13c867f050a)) (q (w 0x2ac09487790166 0x23ac3ec403b803e 0x9401d80c1824a 0x7c00982790156) (w 0x4440f28036804b 0x252c01a85c90cd2 0x2bc32486610866 0x8cc32f8129013a))) (q (q (w 0xa7c287847b04c6 0xde00f82790a76 0x8c0d3802503ed 0x15ac04d403b8002) (w 0xe9c04dc50106d2 0x209c3598535030a 0x122c119864d04d2 0x155410b40c98946)) (q (w 0x258a066c27907ea 0x5bc01d80cd050e 0x7c24582330cc6 0x69c0098025006e) (w 0x53201dc0010046 0x12f42a9846907ea 0x36625e814c819b 0x93410680a50541)))) (q (q (q (w 0x14d424f886c814b 0x147c27c84fb014a 0x154c25e80cd050e 0x19a40b7846903ca) (w 0x7c13c82330cc6 0xdc01d81f7090a 0x8c0d38013004a 0x69c012814b0002)) (q (w 0x2412009c0010046 0x259c2548087059e 0x19d427c84fb024a 0xed41bd826b0a3e) (w 0x1bb405581290df2 0x9635a848b044e 0xed402780c10ce9 0x4a43f586f907da))) (q (q (w 0x89c37682790156 0x1a5c01287010aa6 0x1bd40cd801f0166 0x4e01180010026) (w 0x173c11380cf0e61 0x31c2bc87cf0f96 0x1cb2012c3f50262 0x7c1dd8025044e)) (q (w 0x5e2012c0b905ca 0xde251824b041a 0x140416081ad0ed9 0x19e421e8443024a) (w 0x92c23f8099041a 0x94113872f0946 0x96029801f05ca 0x1cb439b83f503c1)))))) (q (q (q (q (q (w 0x7c113853b0db6 0x10b41a184588077 0x12b430a840709a6 0xf9c05e81370a72) (w 0x10cc35e82690d66 0x994412845a809f 0x5642bf816b087a 0x4940ce80c708a6)) (q (w 0x11c4219804f0cf2 0x79423680530a1e 0x16d441684488183 0x28405482b505e6) (w 0x126c0be84bd07f6 0x1cbc060873105a6 0x1cdc23685530302 0xec11387330d36))) (q (q (w 0x7c0598053004a 0x2ac4758154804b 0x9600f802504f2 0xbf4331403b907a) (w 0xb941dd865f0356 0x30600f82330143 0x79430982cd0cc1 0x19a41fa835f08da)) (q (w 0x14ec36d82790cbe 0x12e02586e2818f 0x3361fa896f01bd 0x187c22d859310cd) (w 0x3e40ac88110976 0x143c16082b5087e 0x11b404f843308e2 0x1fac05680b103ca)))) (q (q (q (w 0x3941c740df84f2 0x185c2d786110542 0x3e62a188290c3e 0x21941ed83d50095) (w 0x12ec22c82cf0ff6 0x2c405680df01f2 0x11c428782790fd6 0x794236809f0866)) (q (w 0x17f401682b48097 0x17fc2b885930f9e 0x1eec15a402d8c12 0x162c3ea87cf0bfa) (w 0xb43c082eb032a 0x10ec21f849f02b2 0xb60f2846d0582 0x994272832109d1))) (q (q (w 0x93c072838f0b9a 0x14fa06fc2a1054a 0x37e06f85a70fce 0x17fc06f8031071d) (w 0x17bc41682b50c22 0x204c22783fb015a 0xb4c0ae8323097a 0x8cc063403182de)) (q (w 0x7c01d80250182 0x8cc01b8660815b 0x940fb40c185ca 0xf442b485ee818f) (w 0x14041608935089a 0x110c0b782d308d6 0x8cc1068663087a 0x31c23f84a30496))))) (q (q (q (q (w 0xec01282e50182 0x11640e981088183 0x82425684bb08b6 0x9a41f380bd0a72) (w 0x12c3f58647013a 0x1934219827912da 0x19240f2846d0cca 0x8cc00f85530442)) (q (w 0x1882025c50f08e2 0x12b42f683a706de 0x4dc29c842d093e 0x39613483e70d66) (w 0x64c08880190cf9 0x3e62d78593054a 0x144310813f0031 0xd0c03880f90b7a))) (q (q (w 0xb8c4378183061a 0x116c22c816b007e 0x39432380df0976 0x12c1f683fb005a) (w 0x154c04f82210c92 0x1994334846d03ca 0x11c421982330ad6 0x944b682e50a1e)) (q (w 0x7c01d82790426 0x6606380c1015a 0x7942a9809f0061 0x1994334866308da) (w 0x64119827912da 0xec05684150182 0x1eca00cc025003e 0x1bb2012c46d08d6)))) (q (q (q (w 0x66a018c019044e 0x1be401dc3f5069e 0x12e00f80310032 0x6417280370df5) (w 0x12b41b785c0806f 0xf9c3598539085a 0x1f54129405184d2 0x1f6416785790d42)) (q (w 0x14433a812512ce 0x1bec1f6862b027e 0x9e405587eb032e 0x154c11086970096) (w 0xc400f80370e02 0xde00c819b0032 0x64018803b003d 0x1bec42389428077))) (q (q (w 0x19d413483e70a72 0x9e4055856f024a 0x1bf4169801f0062 0x6401d86f9006e) (w 0x8c00980190336 0x1dfc01940138002 0x8e20b80128033 0x117c0b581e70e41)) (q (w 0x1c542b78433059e 0x8c00f87130262 0x1944009847d0a1e 0xca018c0130472) (w 0x1c5c28681e7088e 0x4c42b787210e32 0x194401bc713003e 0x8c00982390062))))))))) (q (q (q (q (q (q (q (q (w 0x119424780188063 0x1c840a3882a8033 0x4c01880198032 0x15e422389088063) (w 0x10ac08887d90ade 0x98c1da80330e2e 0x1c4c38c870f0d32 0x9e405581290166)) (q (w 0x8e4328403b803e 0xc4011803b0097 0x8e00982310026 0xda018c7a70065) (w 0x2e420a83bb0882 0xd0201dc713006f 0x19dc1e1812501fe 0x231426783bd02f6))) (q (q (w 0x119c38b84331256 0x121c01986b90266 0xec39085210a1a 0xb9400f80370e2a) (w 0x8c0258719082e 0x121c01840378026 0x7b427b403188ca 0x108c086403b85da)) (q (w 0x227401e81d903d6 0x1ac12d86a108b6 0x4fc219850f02ee 0x1fc12383dc807b) (w 0x3a203fc6b9019e 0x1fc125409f8156 0x1fe38a87f50e3a 0x138c2b884bb11f1)))) (q (q (q (w 0x10cc03f85530432 0x1c4c04f87170a1e 0x2ac13c88fb0e2a 0xb9414f84170426) (w 0xdc025801f0062 0x4c11880130046 0x19b4403882a8027 0xc641587208047)) (q (w 0xde3c384850f5d 0xe7c01888630e1d 0x1c4a018c0130746 0xbbc330404b8742) (w 0x1c34c407f8cb6 0x11a406c83ff0722 0x9fc3af871d0aa6 0x1c5c38a827902de))) (q (q (w 0xe7c28f86eb0e0e 0xe9414f807f045a 0xc402582630746 0xe8c38788630026) (w 0x115400940078026 0xc411b87088063 0x23dc24e4007800e 0x3641c98391043a)) (q (w 0x19a42a98469097a 0x97c27c84fb010e 0x8c330880704f2 0xe7c113865302de) (w 0xe8c32d82630cc6 0x4c1d283a10cbe 0x8c11786548047 0x1c00983a50c9e))))) (q (q (q (q (w 0xc2003c0070466 0x1c11880070472 0x13bc263871a800f 0x58c165837701f6) (w 0x11bc21981790876 0x11a40c740138946 0xb440fe84c08047 0x1e040db827104ea)) (q (w 0xa943e583950abe 0x16bc3e78265054e 0x10742f585e10bca 0xd7c2ab81e508da) (w 0xb9411380568063 0x1fe2ac81288097 0x24c02085e90c2a 0x1564397409f8122))) (q (q (w 0x2b604880930082 0x2b439781290f5d 0x2ce1cf801f015b 0x10433c807f0d21) (w 0x6ba03fc0910126 0x13bc2b580c1899a 0x61404d40c78a02 0x2cc04f86050946)) (q (w 0x1fc13488270d66 0x26e245839f003e 0x934185831d0659 0x20e416b85650a82) (w 0x5bc08a80950256 0x128c06486630c8e 0x2040588661006a 0x19b42aa812904f2)))) (q (q (q (w 0x26c332883d0c9e 0xd6020839f003e 0x128c3028185018d 0x1acc36283690f2e) (w 0xd44448269104e 0x2ac09440358916 0x1ba432686bd0137 0xe7c00f80350da2)) (q (w 0x1bb405d8736806b 0x2ce020873b0e66 0x2c29282011265 0x115c2698901035e) (w 0x252c2b581ef013e 0x1474374851b0866 0x4a403f87af0d66 0x7c01a80b30156))) (q (q (w 0x164c36c40bb873e 0xf5c2c385eb1116 0x4ec2b185a506ba 0xfbc063c56d05b2) (w 0x1edc0b784690e9a 0x24c36d80410176 0x7943e0808d0262 0x2ac09487c70e0a)) (q (w 0xe7c00f80350166 0x7d423480148177 0x187c17d80970b26 0x20a42a181110256) (w 0x19a40f2829f059a 0x20404e827907ea 0x1da432481290162 0x198436d86530cda)))))) (q (q (q (q (q (w 0xd405d864f002b 0x1f5a040c39f003e 0x13409686a102d6 0x14362863b08ae) (w 0xe7c219811303de 0x9e414f865f0df2 0x25e172811d0f46 0x63c15081b302b5)) (q (w 0x1f542c3858f0b4e 0x57410e85630b3e 0x2c63cc816f08d2 0x14743598797012e) (w 0x1e7c37c81e50082 0x1fac1f687690d4e 0x47405586db04f2 0x1e8c00f865f05ca))) (q (q (w 0x2224049808d073e 0x12c01a80810cbe 0xb94003839f00ae 0xe941d0865e806b) (w 0x6c01383088103 0x14d410884ab02d2 0x13e427f83690c0a 0x209c359851f013e)) (q (w 0x1fc134808b0916 0xf4c2f083388037 0x9e1cc89390f9e 0x176c3928583014d) (w 0x9e0558399004e 0xc2c4a888090b49 0x234049872501ea 0x24044728578812f)))) (q (q (q (w 0x10cc04b802b014e 0xfbc1f987b70d9e 0x10438287c1004e 0x5bc23480c68057) (w 0xdc01383ef0056 0x1f043e381e50f5e 0x2cc05581290e0a 0x4c4046801b0db6)) (q (w 0x104172801f0126 0x13ec04386608037 0x54245851f09f2 0x20400f801b0c9e) (w 0x1e5c244851e802b 0x172a00dc2690916 0x12015c04d025a 0x2c424284330226))) (q (q (w 0xfb43cb802b0c76 0x1da43f581e50d4e 0x2ac00d86db0f3e 0x1cb4049808d04f2) (w 0x197c44486f90f46 0x15c0258041002a 0xa7c00382e5006a 0x2b2002c081003e)) (q (w 0x7c03f82690496 0xe342f58762802b 0xd7c062883b0b06 0x1e1c3e3846d00a6) (w 0x2cc05581290e0a 0x5600f8131002a 0x79423680cd0cc1 0x9e433180a10cd2))))) (q (q (q (q (w 0x193c33686530356 0x20400f80150cb6 0x92c3cb4015844e 0x39c37985bc8037) (w 0xb6016880106b6 0x1e643cb84710866 0x11b40ff818107f6 0x6c36d879f0fd6)) (q (w 0x14c13482790156 0x222437c87a30e5a 0x5432f87790f36 0x1400082270082) (w 0x160038081003e 0x5600282330001 0xe8400dc2330e25 0xa92002c005002a))) (q (q (w 0x89c397401581c6 0x3c39a8694806b 0x132c18d80090022 0xde286884d0992) (w 0xdc081840d0635 0x99c28680f3133a 0xc92025c8270d66 0xfdc01b40578742)) (q (w 0x2084137832507da 0xe8435988270096 0x1a1201bc2670a1a 0x244339407f8122) (w 0x2bc0f940978c9a 0x1acc02580371042 0x1fc33040378a1a 0xde01a80370097)))) (q (q (q (w 0x198203fc2270aed 0x3c0e3409f8156 0x143423d89830012 0x10c03c863c8013) (w 0xe8409880c50f86 0x16041e683470cc2 0xfb42d0884d0826 0x63413783250432)) (q (w 0x84c28685210012 0x165a004c3a1003e 0x9d42ab85630f72 0xc9449c808304e2) (w 0x20e10980410742 0x20c1f680b71099 0x7c0498131011a 0x1244330850d0742))) (q (q (w 0x27c00483bb0a3e 0x72410885090406 0x68c0d881c5037e 0x196425a83d10342) (w 0x9a43598823101e 0xd428685210116 0x83a004c04b006e 0x1d5422183bb0996)) (q (w 0x964106851f012e 0x128c302847f016a 0xa0201ac50d0a42 0x32c20d869b07da) (w 0x9bc15285ad0bce 0x18542ab81e50c52 0x1acc28686bd0e6e 0x148441183d10592))))))) (q (q (q (q (q (q (w 0x15dc11386530262 0xe84000801f000e 0xfdc14086ac806f 0x18a4137805707da) (w 0x1acc28683c90dc2 0x15e05585210592 0x874062818b09c9 0x16ac3ea80ed04ca)) (q (w 0x12ec15285a70b52 0xfb41a0884d04de 0x14342ab81e51272 0xd402b80ab0262) (w 0x208c1e883a1003e 0x9a4407849f0a42 0x1924206828080af 0x19a41d38557117e))) (q (q (w 0xb241e880570c9a 0x7c29086b31046 0x15e01a850d0742 0xfb41fb82810cdd) (w 0x9a041c0970a1a 0x244344868d0aae 0x732013c3a10262 0x201c337828102be)) (q (w 0x155c01881170cb6 0x34c32386690256 0x25c04180270cca 0x89c020803700ae) (w 0x14840038009006a 0x14ec1d08001003e 0x1d2004c0050a1a 0x8cc00440278a1a)))) (q (q (q (w 0x24e2004c3a10002 0xd43808557020a 0x19d441183d10df6 0x1bb409880910156) (w 0x148400382270c9e 0x14341d08001003e 0x8cc00486b5000a 0xa92004c3a10002)) (q (w 0x9dc05783990052 0x152a014c3f70242 0x13c41f581cf077e 0x24d425184810952) (w 0x181438d84cb016a 0xe8401440318a42 0xde00487968053 0x24aa01ac2330069))) (q (q (w 0x15e2198471099e 0x9c0c782010bf1 0x10dc2cf83ed0b1e 0x1e640b78469043a) (w 0x1b14314826f00ae 0x2ac13486b30592 0x1484045865f1112 0x1cb414f850d0da2)) (q (w 0x7c01a879f03ca 0x401b82270466 0x1400486f9000e 0x1400d8080800b) (w 0x7140e140058012 0x1acc29c85bf0a4a 0x261f3883504d2 0x12a00dc88f0cb5))))) (q (q (q (q (w 0x22c00480278466 0x193c04886748013 0x140048006806b 0x13c39840098002) (w 0xe5c272869b097a 0x162c2c987e70c12 0x154c0f2846d032a 0x1cec376873700a6)) (q (w 0x20f424f84390e52 0x14e40ac825f044e 0x26413485bf09f2 0x22c03f83e7106a) (w 0x134c4944037803e 0x4dc216404b8bd2 0x116435183ed0686 0x154c26987690fd6))) (q (q (w 0x13e13c87830322 0x5ac21681110fad 0x116422d83490686 0xafc480407589a6) (w 0x14c03a800f0022 0x7c0258279009e 0x3e05583e70426 0x12e0b782d30ad9)) (q (w 0x13e11a8499004a 0x5bc3ed859d0439 0x1d613c82410f06 0x10b203fc9230439) (w 0x1aac1f6813f06de 0x65c11087eb0c7e 0x5bc3d986350aa6 0x1d4029802500fe)))) (q (q (q (w 0x2ac007804f04f2 0xf9c070801f082a 0x147c28185010d66 0x10b2007c83509f2) (w 0x4dc20380f100c6 0xe9c2a982210c92 0x9633686690cb6 0x1a5c1f6813f00a1)) (q (w 0x65c11087eb0c56 0x1bd438082790aa6 0x94055800f0e0a 0x97c2568439017a) (w 0x5440ac816102c6 0x1acc2df84f90a72 0xf9c41a809904d2 0x2fc152400f803e))) (q (q (w 0x11a42c785a70326 0x167c3ea855303ca 0x5bc043821d0d1a 0x121434384f909f6) (w 0x9613c826304be 0xb2027c16f1155 0x11b43f5818107f6 0x10cc238868d0aa6)) (q (w 0x14c02786870026 0x2ac34480250036 0x25c10980410122 0x842009c01f04f2) (w 0x5405285a91086 0x154c0f28469097a 0x13fc0b780870cd2 0x97c33184f909f6)))))) (q (q (q (q (q (w 0x22c32d880704c6 0x9541d3402584f2 0x24d41ef83e3084a 0x10f427d85010a3e) (w 0x92c23f871b041a 0x1bc083402d8946 0x108421381af01ba 0x16fc100820307be)) (q (w 0xe52028c50f0422 0x13640ec81db113e 0x1a8422d813f059e 0x63c0ca816b0cfa) (w 0x18e23884330a1e 0x1bc22d886f00f1 0xd543068003003a 0x224165871b0976))) (q (q (w 0x216402884e50f02 0x18c0ac81b5087e 0xb433481e50426 0x10cc2b58435003e) (w 0x1272028c50f08e2 0x14433182d3097a 0x158c2c38219013a 0x20b42c682650f76)) (q (w 0x16a42d587d50f9e 0x88400a866f0b4e 0x19a42a981e508da 0x23c01282e5005a) (w 0x9e40098647012a 0x3c04b8885006a 0x22c01b82130082 0x400f8005000e)))) (q (q (q (w 0x2600082330012 0x3e2908835004d 0xf7c28580110579 0x6bc3fb86590402) (w 0x24ac2b584d10e36 0x1484219847100ae 0x24433140138a1a 0x2bc02780130932)) (q (w 0x6c0fd866f04ee 0x105404b80350aee 0x148441a853b003e 0x8cc286800f04be) (w 0x1c0008009044e 0x60038389000a 0x1615683b10b4d 0x2ac38c80591271))) (q (q (w 0xf8400840098262 0x15c1c586dd02ea 0xb2435c813d00aa 0xfbc09d400f8a42) (w 0x179c1cc89510b4a 0x2ac2d385ad0f9e 0x8643fe841e8027 0xa8c126853707a2)) (q (w 0xd041f68008802b 0x138400a826f04e2 0x1c5c009814303be 0xa2c38e8557001e) (w 0x2ac39085210a1a 0x1f7c115870711f6 0x7c0988093053e 0xcc35c870b011a))))) (q (q (q (q (w 0x194400387190002 0x194447d87208013 0x241dd822b1056 0xa7c0008715090e) (w 0x1c1a004c713003e 0x1c4c00f822b02e6 0x2600080090d32 0x1da434c81370855)) (q (w 0x13e429987f50aa6 0xb941da80190a3e 0x8ac38387df07ce 0x1c38c803308ca) (w 0x3e00f80090002 0x100439380110ee5 0x26843ad84ad080a 0x6a439087f30a1a))) (q (q (w 0x1c743fa803a8023 0x1f7c35c80bd07ce 0x1a6401e862c8027 0x1c5c3b48197086a) (w 0x9e400984670aa6 0x1c3c38a80bd0022 0x8ac38380ab001e 0x1c6435c803308ca)) (q (w 0xf9c00f829f0002 0x194400387df0012 0x8c4000823908aa 0x132c27740018002) (w 0xc4302837b0e36 0x6ba003c4a30a42 0x6ba004c71b1196 0xbc07a400f839e)))) (q (q (q (w 0x4e05483f08023 0xe641cd83f30021 0x5605580728023 0x6618683110821) (w 0x6e0f281e90c55 0x6e00d88b10e01 0xa6a00fc0ab0f85 0x25c2012c1a1034a)) (q (w 0x15e436140278246 0x1404435402d8762 0x128c49a881d0702 0xeac025402f88fe) (w 0xce1ff802c8063 0x5ac2bc88e508b9 0xd605587d7018a 0x1162018c46b0061))) (q (q (w 0xfc0c1403788f6 0x189201dc45b08b2 0x18c201ec12d0236 0xf601e869d0232) (w 0x183a020c0010e21 0xb642b6404b8002 0x11c422c404f82e2 0xcfa028c50f0866)) (q (w 0x1caa02ac017007e 0x11c421f40598002 0x1be31987c880c7 0x72a039c0010dc9) (w 0x1cc36640758222 0x1fe251817880e7 0x55c0a9800d0695 0x116c41584d8801b)))))))) (q (q (q (q (w 0x20628784710d42 0xe1a041c58505c5 0x22622f845903ae 0x177a047c47b1201) (w 0xc3c18a860f0002 0x1bfa048c0730632 0x143c0474095890a 0x25e1ba8302811f)) (q (w 0x6840dc81c509b5 0x11fc252843a8133 0x8e0f28022813b 0x18a04fc1271201) (w 0xecc46840638866 0x1b3c02e80508143 0x10438f405d8866 0x29645283988083))) (q (q (w 0x14fc30c85f10895 0x116c01f8082814f 0x97c238843300a2 0xfc43740838a1e) (w 0x24da01fc45908b6 0x15417140a986e6 0x22442a74055802e 0x2be13c853e815b)) (q (w 0xb2a058c2790549 0x3a010c021065e 0x1972007c23f0376 0x437b40b38002) (w 0xb1c4228948816b 0x11c4287889d05c2 0x6a429640b78866 0x7c403f40bb89b2)))) (q (q (q (w 0x17203fc4a30b62 0xe9410f405d88e2 0x35408540bd8156 0x176222805c817f) (w 0x2a201bc50f006d 0xea400f40a98902 0x1e2408006803f 0xaa040c4330101)) (q (w 0x43c5402b83c6 0x4c40558938818f 0x12404980c28193 0x32e000878c8187) (w 0x1c0a069c2330081 0xeac01640d181a2 0x34c335402d80a6 0x1024357802d01ab))) (q (q (w 0xa8206cc3ed01a2 0x24640ee87c50aa6 0x404126825700f6 0x18407583e501de) (w 0x11cc322868f06f2 0x22c088812d024a 0x5540628403080e 0xb42d385790d5e)) (w 0x2ac02983ab0762 0x9e4069866b0e3e 0x1b941f680d90f92 0x2d81a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(2,21269615559049535142201286260532051993),(3,77078356138427324688670882),(4,9335043392732535292066),(6,1108013067185750179),(7,105016045478050),(8,56826565865771693236474029713358135300),(9,84628054391816724827807751),(10,819741999438700567),(11,1148550411634647238),(12,123160269267102),(13,1080956279209861169),(15,84628386433217748785111057),(16,13423386765),(17,89464680079549715785760804),(18,864796144030818462),(19,84628054328759732505067537),(20,38689205287867338644127775),(21,316939248823444847516824289297),(22,76170628674905357863624759),(23,1139543212245614760),(24,3800421132487614603289),(25,314463369556544344706112495624),(26,39549238965584192134316546891953938440),(27,1071983720075436230),(29,609138438975003871658447847592),(30,864777999537676313),(31,74357719601440902302056625),(32,180),(35,1728667),(37,139102852333772),(39,31435871735624142365597703),(40,130857387729094),(42,9408924972111030239432),(43,140203236565199),(44,16980033590),(46,130857387729022),(49,127008962543780),(51,1085493418036633764),(54,2150158270771006118223683948429316),(55,9298244507668302512225),(57,163),(58,1085491220154228769),(63,9335137995816192155848),(64,8855477612803085680806),(65,8781690636508851830944),(67,76473782548157218990866613),(68,628947897750361596845895565510),(71,69823804916398540524421254),(72,9798992004),(74,76171182104325591764902084),(75,70125261608051102956265608),(76,9372031484513433788581),(77,4685909891719199383577),(78,1085493419445952708),(79,609136625549358428175966994583),(80,84628386370159656816549910),(81,11437274089914821238809),(82,316951037621258197953403346966),(83,38690312196115996344827942),(84,1085493418036633776),(86,42374213577184149730500987348122329242),(87,14093889002892771729463),(88,96718788507646094117044256),(89,16979787800),(90,16979918888),(91,1040457421762928775),(93,76776087835077566113988807),(94,3210048754887929675801),(95,67102393593621030745907342),(96,8892407117650882560162),(97,10330573020586223779845),(99,2072804),(100,2596388618048186536256527084740633),(101,16980426854),(102,38386103364559608032874880213799387184),(103,15571149016),(104,2064424),(105,153),(106,2064408),(109,911162558709727164256689332265),(123,9224412494277410963602),(126,4990064567963310287396450707243141),(129,77075699505508196780597405),(137,8560320698774204096645),(143,3468379729263694422041),(151,3468379729263694389268),(156,591805161882311353947127013526),(160,572004983512473625),(164,9335183037310225391812),(167,4990064567963310287396450707243142),(179,2596388618048038957796489825615894),(194,1139543212245352635),(195,1148522919883980959),(204,2548009),(215,102266259734690),(247,9335097462319832735945),(252,8892393620597372199057),(253,631425893670464097780826914975),(266,71946574860353840919886549875855400968),(273,8560320698774472663204),(293,1139543212245450940),(298,8892393620597372477615),(303,135255299989705),(324,15503794329),(334,5152281742740121736583994464714894),(342,96718788372538105765691417),(345,140203907547337),(350,14631461010),(357,112163609419908),(369,113263121064070),(371,1400671167065022486),(379,9408979023552426246306),(382,16175128792),(386,8560262140434176327816),(412,555399311443214344427040748572495107866656),(413,609136625549358419378934169671),(416,140204712902846),(462,71939277553794800009076881),(482,89464679944441726964645896),(487,140203907670242),(510,1148557008569860269),(519,1013431976714698785),(569,138553096519884),(572,153824911779835880272710558003357758464008),(601,316932297389270077608584019990),(602,9408979020254293754028),(603,1135039063399170220),(604,76171219038349435975893196),(660,1148555905367113890),(677,140203706269886),(685,67103463518287554891923598),(690,1842008532686258180),(693,9335097462319832539309),(694,257522661258232982507327111193),(697,89464679944432381115809817),(704,3514649),(705,3547417),(711,3481897),(722,106390195001530327132381216),(751,138548264091780),(758,316946806196354540473571155985),(770,1139548160853319868),(775,119860593524822),(788,1148557009710866622),(793,1148550411634589793),(805,1148555358832697503),(811,1126026915805282482),(812,140204712763580),(848,127008962560166),(856,900799093062967305),(869,262470492037476332793191841836),(883,1540282755445891094),(895,76171182117838041390874820),(909,1139514621721690274),(922,77078097798411661318832287),(940,9076870068535266394247),(948,4722938488406671810591),(949,71335183677961894102401192),(952,5172623588277066692111766601851025),(999,3383639),(1003,217896187293743957622208512008),(1004,10330568524683647590420),(1005,14093884491596093202494),(1006,1013429226996031622),(1010,140204713017564),(1011,3383679),(1012,21269757543339866656112722941657268249),(1013,38690312124049605140135958),(1029,257517825001475639486164705288),(1035,16576921686),(1045,17114661080),(1047,9335137999664684245200),(1052,38690311993429820635922464),(1056,2596405940442917354560615908376584),(1063,1139548706112372898),(1068,9335097462319832735908),(1070,316951037030921854098539528224),(1072,3514711),(1100,16912916544),(1104,2109588490735310590562870363340808),(1105,1265559879641776150),(1111,9408965512753543889007),(1112,1080943079768596521),(1123,96718788444595699669344288),(1126,262470492037476332790977044486),(1137,9408947493957323702462),(1141,154485544902678),(1150,2292174757820739162940198594191366),(1152,609136625549358428175966994566),(1158,1135039056150536257),(1159,1135039060378656865),(1161,316932297130984129881297903638),(1163,623994323909329235074046558340),(1168,711616023815725079),(1170,123159866572825),(1178,1139548160853319900),(1183,21269940117222110898395189689482346528),(1184,8892375604550803300525),(1188,129757876101316),(1189,130857387728993),(1192,12617969311017995788313),(1195,436886549196644374),(1200,84628386437726844896854036),(1225,1148550410023714975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1f1432285530055 0x1eb2030c37706f2 0x1ed419583311292 0xf1203dc0d10062) (w 0x5c35087c502d6 0x14c4a882cf0f5a 0x1f3c01887b50756 0x5e2bf858f0af2)) (q (w 0x14c05588eb0189 0x9e4030840f0756 0x3441d580ab005a 0x1912030c66b00f6) (w 0x444096842d06f2 0x22c00b80c48117 0xeac03d80610f92 0x34433580ab00a6))) (q (q (w 0xcea00bc233005a 0xb04165880b0006 0x10cc23880618dfe 0xbf43e2846d0f5a) (w 0x84c0c48041002e 0x1ed4287805305ca 0x1c7a03dc0d10062 0x1ec06a408b8466)) (q (w 0x1a40bf829c80f7 0x1914480809f0d42 0x2544088812d059e 0x84c2c08861018a) (w 0x10cc28780ab053e 0x168410c406988e2 0x2ac13c853b00d2 0x1ed43d680330d5e)))) (q (q (q (w 0xedc335803100a6 0x3440c4807b073e 0x1344294402d805a 0x15242a581b10067) (w 0x5c236806080d3 0x11c402a823b0f8a 0x14c3da80570866 0x3440c480b90062)) (q (w 0x1434172829f0426 0x3543d6802d0f92 0x12f423480a6802f 0xb62a9827902de) (w 0x177c08680850215 0x116c170806b03b2 0x143c1da845f0102 0x156219813f08f6))) (q (q (w 0x22401b809f0271 0x1540b580bd059e 0x3440c484330226 0xa7c109808b0cd6) (w 0x1eb409f847b0a1e 0x1fac357864507da 0x2ac1d287690056 0xb43da823b0f26)) (q (w 0x62429d82790aa6 0xa7c109808b0cd6 0x1eb2015c0d109ba 0xac3e4850d04be) (w 0xfb403a80c48057 0x218418383990086 0x2f42d082cf0b02 0x5bc05583a5043a))))) (q (q (q (q (w 0x1f243da879304f2 0xacc17e848b06f6 0x3441da802b0f8a 0x872015c08b0cd6) (w 0x1e4a01bc5730332 0x5e0158785002e 0x1c7a015c22f0081 0x5c02ac751045e)) (q (w 0x1861138040802f 0x5e00b806b8e72 0x254403ac2890cd5 0x1ee00b87a10742) (w 0x2332040c0ab00e9 0x4c44b080130b4a 0x2161f783f30742 0x160c2f0808100ea))) (q (q (w 0xb3c03d85db0f9e 0x10cc3b787bd011e 0x252c261890f0f8a 0x1c0c3a880170f42) (w 0x9bc2ad40818e72 0x4c44ab84b30d1e 0xe4144866b0156 0x27c22f82c102d6)) (q (w 0x2dc170809508e6 0x1d4448781e50102 0x10cc02b850d0e06 0x1e844a584c30f8a) (w 0x1a3a040c739002e 0x44406b8095823e 0xa24086810f0cd6 0x11cc04f845f0072)))) (q (q (q (w 0x15c28680b705c2 0x23f201cc7390866 0x4bc009816707a6 0xe8405580c90262) (w 0x1ec2ed858301aa 0x1ef401c808f059e 0x243c3e284330ede 0x5c3d0894b0986)) (q (w 0x1ce438187510102 0x9bc00280748027 0xe8439c80810026 0x1c0c3a881e5121e) (w 0x1e844a584c30f8a 0x89c38f4013802e 0x4e3c2864b0026 0x11cc25882c71291))) (q (q (w 0x15c37285290a4e 0x40c04a87388073 0x1b94098871f044e 0x12c4144866b07da) (w 0x102c23982c71292 0x13443c280390026 0x15c00b87a11296 0xa4035401380aa)) (q (w 0x1f1402a890d03ca 0x5c3d0894b0986 0x1f1423680130d5e 0x5c3d0894b0986) (w 0x4e3d684650e06 0xdfc1fb87710d5d 0x13443086450732 0x1b9410e87d70b42)))))) (q (q (q (q (q (w 0x1d44098850d0742 0x2ac00b87a1045e 0xa6113873902de 0x264c23982c70139) (w 0x151c3578501078e 0xa413782770a96 0x20ac1dc866b0a1a 0x89c39c822f0ea2)) (q (w 0x2a40dc81028053 0x47c239868f00ce 0xe637283ed0816 0x1cd42a485011281) (w 0x1ce428686e50072 0x8bc3a88131044e 0x1e8441583b90cd6 0xb9c0514055802e))) (q (q (w 0x19e05583a107ee 0x13417f81f90c89 0x129c0b087d70886 0xe402a873504de) (w 0x132426580670d5e 0x4c4055816f0052 0x8bc11387510e72 0x5c3d083a10dca)) (q (w 0x20ac1dc866b0a1a 0x1eb43c2871f0053 0x1ed4234846b0f8a 0x4e23287030026) (w 0x26c01cc2330cd5 0x1c7c44c80170f42 0x4e03580130f92 0x1e843a8809b00e9)))) (q (q (q (w 0x245a02ac7c9002e 0x224480830d0006 0xfd403740758866 0x1be00b87a107da) (w 0x10cc3b880190971 0x1f241e786330986 0x1d441dd809b06fe 0x7c322822f05fa)) (q (w 0x2ac37385db0b06 0x11d4037808b0cd6 0x1c0c00b87a10dca 0x663da850f0e3e) (w 0x178402285650671 0xf4c10a8093011a 0x1409785db0f9e 0x7941d086e70192))) (q (q (w 0x212002c1310156 0x176c3e785830bc2 0x234008401f8156 0x30c4b080c50142) (w 0x4609880ab0742 0x9bc13a80690d95 0x231c15685a5047a 0x16042c185ad0bd6)) (q (w 0xfcc1f7801f0022 0xe84098800507da 0x1dbc3de803903ca 0x143c38f80130dca) (w 0x243438187c50f6a 0x4600b87a10032 0x9e43c280cd0f59 0x79400887c900aa))))) (q (q (q (q (w 0x1c0c00b87a1053e 0x643e287b50026 0x1f62008c71f1132 0x18241eb806d0b06) (w 0xb5c02780db127e 0x1dbc00283ef0ada 0x4c445080490f7a 0x440b780ab03ca)) (q (w 0x5c3d083a10026 0x149c45740198e06 0xd541b584730032 0x13418283070c8a) (w 0x143413788a10086 0x143e484b307da 0x243c0f2809b0262 0x2ac3b787bd0ea2))) (q (q (w 0x15b416780310f0a 0x5bc00b87a10742 0x1f1438180130022 0x29200fc71f045e) (w 0x11605583f50aa2 0x2b2024c2c7012d 0x6ba027c52701ae 0x135403b80bf00be)) (q (w 0x13c239839d06a2 0xb044ab868f026a 0x238a027c6e50606 0xbfc00c86ff0976) (w 0x1914024804f06aa 0x1abc1378043009a 0x19c25988a107da 0x243c0f28131000a)))) (q (q (q (w 0x1f24286822f0ea2 0x1ef43e2801f008a 0x2ac222871f0ede 0x1e841d0856d059e) (w 0x1214009816f002e 0x4438180310f0a 0x1f2404d8898800b 0x1e8424280050052)) (q (w 0xc43c2871f002e 0xe43d680110e06 0x1522002c06b0e3e 0x102009c5270816) (w 0x1600280198462 0xfe442e401f8f26 0x13ca014c27d0242 0x13241b6854b001e))) (q (q (w 0xf7c1f1860f080a 0x1b3449a84a30c0a 0xf8c307400f8a42 0x1014307403987be) (w 0x11bc4a040438802 0x400240458866 0x126242851e800b 0x1e82026c0b3003d)) (q (w 0x1ce2027c7890002 0x1fc017405580b2 0x10f40b1876a80b3 0xc3437f84b70596) (w 0x11640d0817f05c6 0x17e219803b08b6 0x1e8202ac06100a9 0x50433d4017802e))))))) (q (q (q (q (q (q (w 0x19e32a869d0e86 0x1a629583c10cad 0x1ae37b80010e05 0x1b63c580010f59) (w 0x1e52037c001002d 0x43a1407b800a 0x206111806280ff 0x132042c04b08e5)) (q (w 0x2ac490404d81a6 0x9e400d84b28113 0x1dc0de80648037 0x228c013407780fa) (w 0x1a3432183ab0156 0x42013c7830f22 0x10411884450002 0x11c43c5401180aa))) (q (q (w 0x245a008c01100fb 0x22e219805f01fa 0x5a008c011019d 0x236020823100b2) (w 0x20623884330101 0x195c01980bb00e9 0xaf404081610416 0x2c006808b0622)) (q (w 0x11c42198231029e 0xce28780550426 0x12b41f1820d0a71 0x148c025407590b2) (w 0x206004853709a6 0x2041ef852f01ed 0x18c4a4820b041a 0xcc2b580750596)))) (q (q (q (w 0x84c0a7800b0006 0x143c006843300aa 0x6a001c23108e2 0x42c0448067007a) (w 0x14bc03b8657008e 0x2e402a83e7084e 0x11b43bb400b809a 0x22c401380351082)) (q (w 0x3603280790d62 0x51409b80890035 0x360888279001a 0x344a4800b0105) (w 0x24402d82cb0406 0x2d401f805d073e 0x74c16780750ad6 0xec22d81d502d6))) (q (q (w 0x1d643ee83490686 0x17c03f80510866 0x13405c83bb0006 0x84c23882310022) (w 0x2e287804100aa 0x1e443bb85ed0c71 0x8400e80790002 0x10f4031849f0582)) (q (w 0x7541a1800b02c6 0x116c01f80b50fba 0x17c02887590076 0x84c28782310006) (w 0x10cc1cf804100aa 0x13405c83bb08e2 0x13a005c08d0022 0x1b4008800b076a))))) (q (q (q (q (w 0xed402c878a8017 0x8c400b80010f12 0x172006c0110082 0x1e443c585530006) (w 0x443a18789076a 0x1bc020800b001a 0x132001c041045e 0xc20a8011124a)) (q (w 0x131c427400b85ca 0x252c0398045010e 0x1e4423a878b0866 0x7c00180410002) (w 0xfb41378340801b 0x155c117807e8023 0x169c3f380ae802f 0x252c0f284bb0162))) (q (q (w 0x1d0c098878b0dee 0x40208017045e 0x134001800d003e 0x804034400d80aa) (w 0x134400481af010a 0x1ec2b581ef00ae 0x1e2c00684331296 0x403e87770462)) (q (w 0x2c0018041003e 0xefc042400380e6 0x2629086590a6e 0x1f9417b84ad0085) (w 0x5bc011400b8d9a 0x5e0b08040801b 0x10200dc20d0081 0x7ec020401d8e36)))) (q (q (q (w 0x1e0038040803f 0x8623f81490c09 0x1d0a000c0010d49 0x22439540238056) (w 0x95400e4015802a 0xc01880ca804f 0x6403580b30f16 0x1f9c3ed403181a6)) (q (w 0x4c412688388067 0xcc2c540358aaa 0xd4a006c279001a 0xbfc1f684cd00e2) (w 0x2174025800105f2 0x6bc16380290092 0x841e884f90a46 0x92c0178605030a))) (q (q (w 0x56400b800d0f22 0xebc00180cb0d9a 0x9e406980b30262 0x14d2000c1890aaa) (w 0x128c23f843d0a02 0x5e3c58035001b 0xbc01c836d004d 0x1b34251800d08fe)) (q (w 0x1e42006c189018e 0x86001878d005a 0x11fc24580310eed 0x20bc0c280c08053) (w 0x341b680270132 0x1e2c251802f0072 0x62401486cd0a76 0x3c3c5400d8006)))))) (q (q (q (q (w 0x1aa006c00d0f2a 0x36006800f8032 0x3600680610e55 0x1e52013c47f0f15) (w 0x147c1dd8017000e 0x128c366843d09f6 0x1e24069865d0f16 0x184395816f001a)) (q (w 0x5e001878d004e 0x1c3ca80350001 0x34c32e878b0d9a 0x1cac0b7800d0f12) (w 0x5c001878d00c2 0x400d824a8003 0x8c007878b002e 0x1e12f87768003))) (q (q (w 0x205c3ca800b0f15 0x1d0c03580010042 0x2e030872b0056 0x5425a8037000d) (w 0x9bc3c881e5004a 0x151426a801d0c52 0x148440b83e30086 0x1e340b780210f2a)) (q (w 0x1b3401c80010006 0x1d0c030872b0016 0x1ac069865d0056 0x1c00f878a800f) (w 0x843ca88170d9a 0xac3a1806b0002 0x11e2003c0610e56 0xd7c02987e90022)))) (q (q (q (w 0x2e2ab81e50766 0x12b4163801b0885 0xd0400980850012 0xff2004c4850c52) (w 0x2414c8187003a 0x1a9400a89128013 0x1e2c00587770012 0x1c3c485570262)) (q (w 0x5bc0108795102e 0x1d0c0f280610e56 0x1b3403584690056 0x34c32e80030f1a) (w 0x1e4c00c80010f22 0xa 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h58 h59 h62 h92 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1268 121),Z2411,Z3828⟩,⟨(R u1 Z408 1),Z1582,Z2685,(R Z3951 u107 107)⟩,⟨Z765,Z1865,(R u121 Z2939 121),Z4030⟩,⟨Z982,Z2057,Z3437,Z4109⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1369 92),Z2462,Z3895⟩,⟨Z516,(R Z1628 u28 28),(R (R Z2778 u50 50) u62 62),Z3968⟩,⟨Z787,(R u37 Z1908 37),(R u121 Z3132 121),(R Z4049 u26 26)⟩,⟨(R u85 Z1060 85),(R u42 Z2224 42),Z3578,(R Z4139 u62 62)⟩⟩,⟨⟨Z139,(R u85 Z1481 85),(R Z2592 u122 122),Z3913⟩,⟨(R Z588 u28 28),Z1712,Z2832,Z3988⟩,⟨Z813,Z1983,(R (R Z3234 u59 59) u61 61),Z4067⟩,⟨(R u85 Z1107 85),(R u101 Z2307 101),Z3666,Z4160⟩⟩,⟨⟨Z288,Z1541,Z2645,(R Z3932 u50 50)⟩,⟨Z671,Z1801,Z2878,Z4010⟩,⟨Z927,Z2029,Z3322,(R Z4087 u50 50)⟩,⟨Z1197,Z2365,Z3758,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,Z2418,Z3832⟩,⟨(R u65 Z450 65),Z1588,Z2689,Z3955⟩,⟨Z773,Z1870,(R u121 Z2943 121),(R Z4035 u26 26)⟩,⟨Z989,(R u58 (R u42 Z2133 42) 58),Z3505,(R Z4124 u107 107)⟩⟩,⟨⟨Z87,(R u124 (R u92 Z1427 92) 124),(R Z2482 u128 128),Z3899⟩,⟨Z521,(R u92 Z1633 92),Z2793,(R Z3973 u50 50)⟩,⟨Z791,(R u101 Z1934 101),(R u121 Z3144 121),Z4053⟩,⟨(R u85 Z1066 85),Z2230,Z3616,(R Z4143 u50 50)⟩⟩,⟨⟨Z155,(R u85 Z1493 85),(R (R Z2615 u49 49) u59 59),Z3919⟩,⟨(R u92 Z601 92),Z1754,Z2840,Z3994⟩,⟨Z821,(R u101 Z1995 101),(R Z3260 u128 128),Z4072⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3707,(R Z4167 u62 62)⟩⟩,⟨⟨Z331,Z1545,Z2654,Z3936⟩,⟨Z718,Z1825,Z2884,Z4016⟩,⟨Z932,Z2043,Z3331,Z4092⟩,⟨Z1202,Z2375,Z3763,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),(R Z2430 u107 107),Z3875⟩,⟨(R u42 Z472 42),Z1595,Z2696,Z3960⟩,⟨Z777,(R u101 Z1891 101),(R u124 (R u121 Z3029 121) 124),(R (R Z4040 u26 26) u107 107)⟩,⟨(R Z1013 u28 28),Z2175,Z3514,(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u124 (R u92 Z1435 92) 124),(R Z2487 u128 128),Z3903⟩,⟨Z532,(R Z1656 u128 128),Z2798,Z3980⟩,⟨Z796,(R u101 Z1939 101),Z3204,Z4058⟩,⟨Z1076,(R u42 Z2238 42),Z3620,Z4149⟩⟩,⟨⟨Z160,(R (R Z1525 u26 26) u62 62),(R (R Z2620 u49 49) u59 59),(R Z3923 u26 26)⟩,⟨Z618,Z1770,Z2850,Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3272,(R Z4077 u62 62)⟩,⟨(R u85 Z1159 85),Z2329,Z3716,(R u85 Z1159 85)⟩⟩,⟨⟨Z346,Z1554,(R u124 Z2675 124),Z3941⟩,⟨Z723,Z1841,(R Z2907 u128 128),Z4020⟩,⟨Z956,Z2048,Z3339,(R Z4100 u62 62)⟩,⟨Z1218,Z2385,Z3787,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2457,Z3883⟩,⟨Z502,Z1599,(R u101 (R u85 Z2742 85) 101),(R Z3964 u26 26)⟩,⟨Z782,(R u101 Z1898 101),(R u124 (R u92 Z3087 92) 124),(R Z4044 u26 26)⟩,⟨(R u92 Z1020 92),(R (R Z2193 u41 41) u59 59),Z3525,Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u124 (R u92 Z1440 92) 124),Z2580,(R Z3908 u107 107)⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),Z2804,(R Z3984 u26 26)⟩,⟨Z808,(R u37 Z1960 37),(R (R Z3210 u122 122) u128 128),(R Z4063 u62 62)⟩,⟨(R u85 Z1103 85),(R u124 Z2269 124),Z3656,Z4154⟩⟩,⟨⟨Z186,Z1533,Z2641,Z3927⟩,⟨Z651,Z1785,Z2856,Z4004⟩,⟨Z883,Z2019,Z3317,(R Z4083 u107 107)⟩,⟨(R u85 Z1170 85),(R u42 Z2342 42),Z3722,(R u85 Z1170 85)⟩⟩,⟨⟨Z402,Z1560,Z2680,Z3945⟩,⟨Z753,Z1846,(R u121 Z2935 121),Z4025⟩,⟨Z971,Z2052,Z3432,Z4105⟩,⟨Z1224,Z2392,Z3816,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),Z2412,Z3829⟩,⟨(R u65 Z437 65),Z1583,Z2686,Z3952⟩,⟨Z770,Z1867,(R u121 Z2940 121),(R Z4032 u62 62)⟩,⟨Z983,Z2060,Z3439,Z4110⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1372 92),Z2466,Z3896⟩,⟨Z518,(R Z1629 u28 28),Z2790,Z3969⟩,⟨Z788,(R u37 Z1913 37),(R u121 Z3137 121),Z4050⟩,⟨(R u85 Z1061 85),(R u42 Z2225 42),Z3579,Z4140⟩⟩,⟨⟨Z141,(R u85 Z1484 85),(R Z2593 u122 122),Z3914⟩,⟨(R Z589 u28 28),(R u42 Z1723 42),Z2837,Z3991⟩,⟨Z817,(R u101 Z1985 101),(R Z3236 u59 59),(R Z4069 u107 107)⟩,⟨(R u85 Z1108 85),(R u101 Z2311 101),Z3668,Z4161⟩⟩,⟨⟨(R Z296 u69 69),Z1542,Z2646,Z3933⟩,⟨Z683,(R Z1813 u107 107),Z2880,(R Z4013 u62 62)⟩,⟨Z929,Z2030,Z3325,(R Z4088 u50 50)⟩,⟨Z1199,Z2369,Z3760,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1316 92),Z2424,Z3854⟩,⟨Z459,Z1589,(R u124 Z2690 124),Z3956⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u122 122),(R Z4036 u26 26)⟩,⟨Z999,(R u58 (R u42 Z2134 42) 58),Z3508,(R (R Z4125 u50 50) u107 107)⟩⟩,⟨⟨Z88,(R u124 (R u92 Z1429 92) 124),(R Z2484 u128 128),Z3900⟩,⟨Z522,(R u92 Z1637 92),Z2794,Z3974⟩,⟨Z793,(R u101 Z1936 101),(R u121 Z3150 121),(R Z4055 u107 107)⟩,⟨(R u85 Z1068 85),Z2232,Z3617,(R Z4144 u50 50)⟩⟩,⟨⟨Z157,Z1496,(R (R Z2616 u49 49) u59 59),Z3920⟩,⟨(R u92 Z610 92),(R Z1760 u106 106),Z2841,(R Z3997 u107 107)⟩,⟨Z830,(R u101 Z1996 101),(R Z3261 u128 128),Z4073⟩,⟨Z1129,(R u101 Z2320 101),Z3708,Z1129⟩⟩,⟨⟨Z334,Z1546,Z2657,(R Z3938 u62 62)⟩,⟨Z719,Z1831,Z2885,(R Z4017 u26 26)⟩,⟨Z936,Z2044,Z3333,Z4095⟩,⟨Z1214,(R Z2377 u106 106),Z3764,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,(R Z2434 u107 107),Z3880⟩,⟨(R u42 Z474 42),Z1596,(R u37 (R u21 Z2710 21) 37),Z3961⟩,⟨Z778,(R u101 Z1892 101),(R u121 Z3036 121),(R Z4041 u26 26)⟩,⟨(R Z1014 u28 28),Z2177,Z3515,(R (R Z4131 u62 62) u107 107)⟩⟩,⟨⟨(R u1 Z104 1),(R u124 (R u92 Z1436 92) 124),(R u121 Z2516 121),Z3904⟩,⟨Z533,Z1659,Z2799,Z3981⟩,⟨Z797,(R u101 Z1941 101),(R (R Z3205 u122 122) u128 128),Z4059⟩,⟨(R u21 Z1081 21),Z2241,Z3651,Z4150⟩⟩,⟨⟨Z161,Z1527,Z2630,Z3924⟩,⟨Z645,Z1773,Z2851,(R Z4001 u50 50)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2009,Z3273,Z4078⟩,⟨(R u85 Z1166 85),(R u42 Z2330 42),Z3718,(R u85 Z1166 85)⟩⟩,⟨⟨Z393,Z1557,Z2677,Z3942⟩,⟨Z724,Z1842,(R Z2909 u128 128),Z4021⟩,⟨Z959,Z2049,Z3341,Z4101⟩,⟨Z1221,Z2387,Z3789,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2458,Z3884⟩,⟨(R Z508 u106 106),Z1600,(R u101 (R u85 Z2745 85) 101),Z3965⟩,⟨Z783,(R u101 (R Z1904 u69 69) 101),(R u124 (R u92 Z3088 92) 124),(R Z4045 u26 26)⟩,⟨(R u92 Z1026 92),(R (R Z2194 u41 41) u59 59),Z3572,Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1441 92),(R Z2588 u122 122),Z3909⟩,⟨Z566,(R u101 (R u65 Z1698 65) 101),Z2806,Z3985⟩,⟨Z810,(R u37 Z1969 37),Z3211,Z4064⟩,⟨(R u85 Z1104 85),(R (R Z2271 u106 106) u107 107),Z3658,Z4155⟩⟩,⟨⟨Z191,Z1536,Z2642,Z3928⟩,⟨(R Z666 u69 69),Z1788,Z2858,Z4006⟩,⟨(R (R Z908 u26 26) u50 50),Z2023,Z3318,(R Z4084 u107 107)⟩,⟨(R u85 Z1171 85),(R u42 Z2347 42),Z3724,(R u85 Z1171 85)⟩⟩,⟨⟨Z403,Z1562,(R u124 Z2681 124),Z3946⟩,⟨Z754,Z1849,(R u121 Z2936 121),(R Z4026 u50 50)⟩,⟨Z972,Z2054,Z3433,(R Z4106 u50 50)⟩,⟨Z1228,Z2394,Z3823,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),Z2416,Z3830⟩,⟨(R u65 Z443 65),Z1586,(R u124 Z2687 124),(R Z3953 u50 50)⟩,⟨Z771,Z1868,(R u121 Z2941 121),Z4033⟩,⟨Z984,(R u121 Z2109 121),Z3467,(R Z4112 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1393,Z2472,Z3897⟩,⟨Z519,(R Z1631 u28 28),Z2791,(R Z3971 u107 107)⟩,⟨Z789,(R u101 Z1932 101),(R u121 Z3138 121),Z4051⟩,⟨(R u85 Z1062 85),(R u42 Z2227 42),Z3602,(R Z4141 u50 50)⟩⟩,⟨⟨Z149,(R u85 Z1487 85),Z2594,(R Z3916 u62 62)⟩,⟨(R Z590 u28 28),(R u42 Z1727 42),Z2838,Z3992⟩,⟨Z818,(R u101 Z1986 101),(R Z3258 u128 128),Z4070⟩,⟨(R u85 Z1109 85),(R u101 Z2313 101),Z3670,(R Z4163 u62 62)⟩⟩,⟨⟨(R Z298 u69 69),Z1543,Z2647,Z3934⟩,⟨Z687,Z1818,Z2881,(R Z4014 u62 62)⟩,⟨Z930,Z2031,Z3327,Z4089⟩,⟨Z1200,Z2370,Z3761,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1325 92),Z2428,Z3861⟩,⟨(R u42 Z463 42),Z1591,(R u124 Z2691 124),Z3957⟩,⟨Z775,(R u101 Z1889 101),(R u124 (R u121 Z3026 121) 124),(R Z4037 u26 26)⟩,⟨(R Z1010 u28 28),(R u42 Z2135 42),Z3510,(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u124 (R u92 Z1430 92) 124),(R Z2485 u128 128),(R Z3901 u26 26)⟩,⟨Z528,(R u92 Z1643 92),Z2796,Z3977⟩,⟨Z794,(R u101 Z1937 101),Z3155,Z4056⟩,⟨(R u85 Z1073 85),(R u42 Z2234 42),Z3618,(R (R Z4146 u50 50) u62 62)⟩⟩,⟨⟨Z158,Z1500,(R (R Z2618 u49 49) u59 59),Z3921⟩,⟨(R u92 Z611 92),(R Z1763 u106 106),Z2842,(R Z3998 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),(R Z3262 u128 128),Z4074⟩,⟨(R u85 Z1156 85),(R u101 Z2322 101),Z3712,(R u85 Z1156 85)⟩⟩,⟨⟨Z335,Z1547,Z2666,Z3939⟩,⟨Z721,Z1839,Z2897,Z4018⟩,⟨Z944,Z2045,Z3335,Z4096⟩,⟨Z1215,Z2382,Z3784,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,Z2435,Z3881⟩,⟨(R u42 Z477 42),Z1597,(R u37 (R u21 Z2716 21) 37),Z3962⟩,⟨Z780,(R u101 Z1894 101),(R u121 Z3038 121),(R (R Z4042 u26 26) u50 50)⟩,⟨(R Z1015 u28 28),(R (R Z2191 u41 41) u59 59),Z3522,(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u124 (R u92 Z1438 92) 124),Z2537,Z3905⟩,⟨Z543,(R u37 (R u1 Z1666 1) 37),Z2802,Z3982⟩,⟨Z805,Z1957,(R (R Z3206 u122 122) u128 128),Z4060⟩,⟨(R u21 Z1083 21),(R u124 Z2266 124),Z3652,(R Z4152 u62 62)⟩⟩,⟨⟨Z176,Z1530,Z2636,Z3925⟩,⟨Z647,Z1774,Z2852,(R Z4002 u50 50)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3274,Z4079⟩,⟨(R u85 Z1167 85),(R u42 Z2336 42),Z3719,(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1558,(R u124 Z2678 124),Z3943⟩,⟨Z747,Z1843,(R Z2910 u128 128),Z4022⟩,⟨Z962,Z2050,Z3412,Z4102⟩,⟨Z1222,Z2388,Z3791,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1366 u28 28) u59 59),Z2460,Z3885⟩,⟨Z512,Z1601,(R u101 (R u85 Z2746 85) 101),Z3966⟩,⟨Z784,Z1905,(R u124 (R u92 Z3098 92) 124),(R Z4046 u26 26)⟩,⟨(R u92 Z1033 92),(R (R Z2196 u41 41) u59 59),Z3575,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),(R Z2589 u122 122),(R Z3910 u50 50)⟩,⟨Z567,(R u101 (R u65 Z1703 65) 101),Z2811,Z3986⟩,⟨Z811,(R u37 Z1971 37),(R (R Z3232 u59 59) u61 61),Z4065⟩,⟨(R u85 Z1105 85),(R u37 Z2278 37),Z3660,(R Z4158 u62 62)⟩⟩,⟨⟨Z284,Z1537,Z2643,(R Z3930 u107 107)⟩,⟨(R Z669 u69 69),Z1797,Z2859,Z4008⟩,⟨Z924,Z2025,Z3319,Z4085⟩,⟨Z1182,(R Z2353 u62 62),Z3746,Z1182⟩⟩,⟨⟨Z404,Z1563,(R u124 Z2682 124),Z3947⟩,⟨Z760,Z1853,(R u121 Z2937 121),Z4027⟩,⟨Z980,Z2055,Z3434,Z4107⟩,⟨Z1229,Z2399,Z3825,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1277 121),Z2417,Z3831⟩,⟨(R u65 Z449 65),Z1587,(R u124 Z2688 124),Z3954⟩,⟨Z772,Z1869,(R u121 Z2942 121),(R Z4034 u26 26)⟩,⟨Z985,(R (R Z2112 u106 106) u107 107),Z3495,Z4113⟩⟩,⟨⟨(R u65 Z71 65),(R u124 (R u92 Z1424 92) 124),Z2474,Z3898⟩,⟨Z520,(R Z1632 u28 28),Z2792,Z3972⟩,⟨Z790,(R u101 Z1933 101),(R u121 Z3143 121),Z4052⟩,⟨(R u85 Z1064 85),Z2228,Z3614,(R Z4142 u50 50)⟩⟩,⟨⟨Z150,(R u85 Z1490 85),Z2604,Z3918⟩,⟨(R Z591 u28 28),Z1750,Z2839,Z3993⟩,⟨Z819,(R u101 Z1987 101),(R Z3259 u128 128),(R Z4071 u50 50)⟩,⟨(R u85 Z1111 85),(R u101 Z2316 101),Z3680,Z4164⟩⟩,⟨⟨Z300,Z1544,Z2653,Z3935⟩,⟨Z717,Z1822,Z2882,Z4015⟩,⟨Z931,Z2042,Z3328,Z4090⟩,⟨Z1201,Z2371,Z3762,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1328 92),(R Z2429 u107 107),Z3868⟩,⟨(R u42 Z466 42),Z1592,(R u124 Z2693 124),(R Z3959 u62 62)⟩,⟨Z776,(R u101 Z1890 101),(R u124 (R u121 Z3027 121) 124),(R Z4038 u26 26)⟩,⟨(R Z1011 u28 28),(R u42 (R Z2139 u41 41) 42),Z3512,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u124 (R u92 Z1433 92) 124),(R Z2486 u128 128),Z3902⟩,⟨Z531,(R u92 Z1644 92),Z2797,(R Z3979 u62 62)⟩,⟨Z795,(R u101 Z1938 101),Z3192,(R Z4057 u50 50)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u42 Z2236 42),Z3619,(R Z4147 u50 50)⟩⟩,⟨⟨Z159,Z1514,(R Z2619 u59 59),Z3922⟩,⟨Z613,Z1765,Z2849,Z3999⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),Z3263,Z4075⟩,⟨(R u85 Z1157 85),Z2325,Z3715,(R u85 Z1157 85)⟩⟩,⟨⟨Z343,Z1553,Z2674,Z3940⟩,⟨Z722,Z1840,(R Z2906 u128 128),Z4019⟩,⟨Z945,Z2046,Z3337,(R Z4099 u62 62)⟩,⟨Z1216,Z2383,Z3786,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2456,Z3882⟩,⟨(R Z480 u26 26),Z1598,(R u101 (R u85 Z2736 85) 101),Z3963⟩,⟨Z781,(R u101 Z1895 101),(R u121 Z3040 121),(R Z4043 u26 26)⟩,⟨(R u92 Z1017 92),(R Z2192 u41 41),Z3524,(R Z4133 u50 50)⟩⟩,⟨⟨(R u65 Z118 65),(R u124 (R u92 Z1439 92) 124),Z2568,Z3906⟩,⟨Z555,(R u37 (R u1 Z1672 1) 37),Z2803,(R Z3983 u26 26)⟩,⟨Z807,(R u37 Z1959 37),(R (R Z3207 u122 122) u128 128),Z4061⟩,⟨(R u21 Z1085 21),(R u124 Z2268 124),Z3654,Z4153⟩⟩,⟨⟨Z185,Z1532,Z2639,Z3926⟩,⟨Z648,Z1782,Z2855,Z4003⟩,⟨(R u85 (R u65 Z875 65) 85),Z2017,Z3284,Z4080⟩,⟨(R u85 Z1168 85),(R u42 Z2340 42),Z3721,(R u85 Z1168 85)⟩⟩,⟨⟨Z401,Z1559,Z2679,(R Z3944 u26 26)⟩,⟨Z749,Z1844,(R Z2911 u128 128),(R Z4024 u107 107)⟩,⟨Z969,Z2051,Z3424,(R Z4104 u107 107)⟩,⟨Z1223,Z2389,Z3792,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1367 u25 25) u59 59),Z2461,Z3886⟩,⟨Z515,Z1606,Z2753,Z3967⟩,⟨Z785,(R u37 Z1907 37),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R Z4048 u26 26) u62 62)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2223,Z3577,Z4137⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R Z2591 u122 122),Z3911⟩,⟨Z576,(R u101 (R u65 Z1704 65) 101),Z2814,Z3987⟩,⟨Z812,(R u37 Z1972 37),(R (R Z3233 u59 59) u61 61),Z4066⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3665,(R Z4159 u62 62)⟩⟩,⟨⟨Z287,Z1539,Z2644,Z3931⟩,⟨(R Z670 u69 69),Z1798,Z2869,Z4009⟩,⟨Z925,Z2028,Z3321,Z4086⟩,⟨Z1191,Z2358,Z3756,Z1191⟩⟩,⟨⟨Z405,Z1572,(R u124 Z2684 124),Z3949⟩,⟨Z764,Z1855,(R u121 Z2938 121),Z4029⟩,⟨Z981,Z2056,Z3436,Z4108⟩,⟨Z1230,Z2401,Z3826,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
