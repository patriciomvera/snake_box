import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2733471 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 1826911) (lf 117658213859356)) (node (lf 96216999387271) (lf 9224227824150620029082) (lf 57731139051561) (lf 15301640259)) (node (lf 1261021641035644936) (lf 125907571875973) (lf 16846119099) (lf 1261021641035644936)) (node (lf 106113677910169) (lf 16040714439) (lf 3506497) (lf 106113677910169))) (node (node (lf 13221798021) (lf 12953460911) (lf 140202699612375) (lf 12080021539)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 15906676941) (lf 14362280022)) (node (lf 981886983818403986) (lf 127007486173319) (lf 1148555359906676926) (lf 981886983818403986)) (node (lf 1351717) (lf 15101206733) (lf 3473751) (lf 1351717))) (node (node (lf 1122313) (lf 12685058213) (lf 123710025113761) (lf 139649252048936)) (node (lf 10268876933) (lf 106115691307167) (lf 140203773452495) (lf 983147)) (node (lf 88521357615247) (lf 8560226109437932765320) (lf 3326211) (lf 88521357615247)) (node (lf 127005338443943) (lf 118761350267028) (lf 3383707) (lf 127005338443943))) (node (node (lf 7379454317793767399556) (lf 12953510057) (lf 1892455) (lf 12885450816)) (node (lf 118208171548823) (lf 1597507) (lf 1859795) (lf 118208171548823)) (node (lf 35736342749209) (lf 14027432133) (lf 3178789) (lf 35736342749209)) (node (lf 1925293) (lf 14564384921) (lf 105563317338136) (lf 1925293)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 69825498701903) (lf 138548935098396)) (node (lf 113811198713999) (lf 106115557187765) (lf 15638257865) (lf 983107)) (node (lf 10805780629) (lf 8412634141899923931268) (lf 139105000063164) (lf 10805780629)) (node (lf 123708011454623) (lf 16040714383) (lf 3342661) (lf 123708011454623))) (node (node (lf 4764852231) (lf 12953460909) (lf 122609976598687) (lf 16912449571)) (node (lf 12013756563) (lf 9298010295745849426076) (lf 15906480301) (lf 126458870415456)) (node (lf 86322065875085) (lf 8486466154191170060422) (lf 8523817057) (lf 86322065875085)) (node (lf 125905692598437) (lf 123709085524113) (lf 3440993) (lf 125905692598437))) (node (node (lf 40133852274697) (lf 846776247694688404) (lf 1013431976446263456) (lf 117659824472116)) (node (lf 12147990677) (lf 140200551866551) (lf 16040960209) (lf 16912449656)) (node (lf 122606218076311) (lf 12175328519692063703106) (lf 3383707) (lf 122606218076311)) (node (lf 819750800968704134) (lf 188022797295686) (lf 92368640737296) (lf 819750800968704134))) (node (node (lf 95118293082253) (lf 12148088985) (lf 131407277777095) (lf 123158187999296)) (node (lf 118208171532435) (lf 1630403) (lf 1024121) (lf 118208171532435)) (node (lf 18143888220177) (lf 13758931085) (lf 3457321) (lf 18143888220177)) (node (lf 11879686309) (lf 15101272217) (lf 117657945423896) (lf 11879686309)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 140202833862875) (lf 10603749406)) (node (lf 927837191354310790) (lf 139100906021021) (lf 128108474212521) (lf 17046683715)) (node (lf 32437673631771) (lf 98531217821735768159698950) (lf 2089087) (lf 32437673631771)) (node (lf 123708011454621) (lf 12396644407632502292496) (lf 3457353) (lf 123708011454621))) (node (node (lf 13355786375) (lf 12953460881) (lf 9371954918371161129118) (lf 11274838056)) (node (lf 15944596496403) (lf 69823350956063) (lf 9298226494919463764140) (lf 139653010145376)) (node (lf 6936696433977169445004) (lf 12101424440460528091144) (lf 8389599297) (lf 6936696433977169445004)) (node (lf 125906229436549) (lf 1794259) (lf 3457383) (lf 125906229436549))) (node (node (lf 110511187370119) (lf 170427993604118) (lf 1876069) (lf 138550545711156)) (node (lf 30238247673875) (lf 140200551833759) (lf 130857723298000) (lf 30238247673875)) (node (lf 8191210140627843104910) (lf 1695939) (lf 3408153) (lf 8191210140627843104910)) (node (lf 10920940892388331929608) (lf 122609976533143) (lf 109960827043856) (lf 10920940892388331929608))) (node (node (lf 774704907479523460) (lf 105565331456152) (lf 1044962122311188646) (lf 12885884992)) (node (lf 118209782210711) (lf 55530505183301) (lf 1024053) (lf 118209782210711)) (node (lf 53330676293661) (lf 5436465223) (lf 3391797) (lf 53330676293661)) (node (lf 11611185293) (lf 14967070875) (lf 10201530392) (lf 11611185293)))) (node (node (node (lf 11074117765) (lf 35737416605737) (lf 123710025162911) (lf 125354929586206)) (node (lf 7674566190327676371080) (lf 106115557073053) (lf 1958123) (lf 138551887888456)) (node (lf 120409073885339) (lf 127008023060679) (lf 140204511707358) (lf 120409073885339)) (node (lf 7084274890716363292816) (lf 123709085573265) (lf 3244363) (lf 7084274890716363292816))) (node (node (lf 11208417415) (lf 12550856883) (lf 6510321745) (lf 123156577386536)) (node (lf 99516339626131) (lf 140200686117051) (lf 16040911023) (lf 139653278580836)) (node (lf 846764701413179532) (lf 114912455614661) (lf 3187075) (lf 846764701413179532)) (node (lf 30239321546759) (lf 14698569875) (lf 3252619) (lf 30239321546759))) (node (node (lf 110512261111941) (lf 855784546461073558) (lf 1062977070778040484) (lf 125356540198966)) (node (lf 47832447000599) (lf 11806208975238779502624) (lf 129757943038128) (lf 47832447000599)) (node (lf 18144022470681) (lf 1053962173398220994) (lf 3391773) (lf 18144022470681)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 85772107743256) (lf 8560081976655523119240))) (node (node (lf 1171471) (lf 16845873339) (lf 57731273498697) (lf 14362001475)) (node (lf 1253401) (lf 13758963909) (lf 16980599003) (lf 1253401)) (node (lf 53330676293649) (lf 14027448519) (lf 3506487) (lf 53330676293649)) (node (lf 15906218125) (lf 53332555816989) (lf 92369446043676) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 69825498701915) (lf 123155772080156)) (node (lf 113809185431687) (lf 1548349) (lf 66527500509225) (lf 15302418532)) (node (lf 1261025489527685128) (lf 15369609413) (lf 9372081034554964132026) (lf 1261025489527685128)) (node (lf 123705863954585) (lf 13893165199) (lf 3522881) (lf 123705863954585))) (node (node (lf 7231862348606289805445) (lf 11879702673) (lf 122610245099679) (lf 12885426211)) (node (lf 10134659219) (lf 139100905971869) (lf 15906676909) (lf 138552827412566)) (node (lf 981886983952621714) (lf 127008023044231) (lf 8523849849) (lf 981886983952621714)) (node (lf 55528894308389) (lf 123709085556881) (lf 3490135) (lf 55528894308389))) (node (node (lf 22541666164743) (lf 12685058197) (lf 123709958062288) (lf 105565196386356)) (node (lf 12147957909) (lf 140200686117039) (lf 140203773452463) (lf 1925240)) (node (lf 105014166282395) (lf 8560262138234951729288) (lf 3350935) (lf 105014166282395)) (node (lf 100617059360903) (lf 14094467220) (lf 83572547584016) (lf 100617059360903))) (node (node (lf 1155085) (lf 12953510041) (lf 1612349146718330950) (lf 13087801408)) (node (lf 118207768879239) (lf 565315) (lf 1859763) (lf 118207768879239)) (node (lf 53328528793625) (lf 15906513101) (lf 3309863) (lf 53328528793625)) (node (lf 1532079) (lf 123709622509769) (lf 10201096216) (lf 1532079)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 69825498701855) (lf 139648446742556)) (node (lf 96217938911367) (lf 139101174472891) (lf 15638257833) (lf 1597560)) (node (lf 14563877013) (lf 1630279) (lf 16980590780) (lf 14563877013)) (node (lf 123705863938201) (lf 8781650092566125265038) (lf 3342663) (lf 123705863938201))) (node (node (lf 79187223900077411688054791) (lf 11879686289) (lf 140202699579551) (lf 17046683683)) (node (lf 14161240211) (lf 1564735) (lf 139104127590605) (lf 15772418144)) (node (lf 103914386186381) (lf 8486466157489704943750) (lf 8523817025) (lf 103914386186381)) (node (lf 125906229469349) (lf 14027399313) (lf 3514795) (lf 125906229469349))) (node (node (lf 40134926016521) (lf 1499191) (lf 123709555343520) (lf 123157382692916)) (node (lf 12147925125) (lf 140200551866527) (lf 15906709713) (lf 17046683768)) (node (lf 105014032031887) (lf 1695949) (lf 3490055) (lf 105014032031887)) (node (lf 1035923583082487942) (lf 188022797295638) (lf 105562780467216) (lf 1035923583082487942))) (node (node (lf 112710479126669) (lf 12953395353) (lf 131407143297191) (lf 125357211287616)) (node (lf 118209782145171) (lf 1728707) (lf 991333) (lf 118209782145171)) (node (lf 35736342732825) (lf 15906480269) (lf 3506473) (lf 35736342732825)) (node (lf 12685025453) (lf 14564270233) (lf 123155503644696) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 123710025195679) (lf 13087522846)) (node (lf 1187857) (lf 106115557138605) (lf 15638012073) (lf 17047249022)) (node (lf 87421711769747) (lf 118211393167559) (lf 8523735135) (lf 87421711769747)) (node (lf 123705863905425) (lf 123709085573321) (lf 3490121) (lf 123705863905425))) (node (node (lf 10134610055) (lf 12282405043) (lf 9371950412022486253726) (lf 13087604776)) (node (lf 15944596496389) (lf 69823216672799) (lf 1957999) (lf 15772450916)) (node (lf 720662262378037388) (lf 12101532526851584983048) (lf 8389402689) (lf 720662262378037388)) (node (lf 810742502202318980) (lf 1728659) (lf 3506535) (lf 810742502202318980))) (node (node (lf 110512261111943) (lf 1396149973036613654) (lf 130307497681093) (lf 139650057355316)) (node (lf 30238650343447) (lf 140200551768223) (lf 130857723297968) (lf 30238650343447)) (node (lf 8191210140627843072142) (lf 1794255) (lf 3473689) (lf 8191210140627843072142)) (node (lf 10920940892388331913224) (lf 999917878962176198) (lf 123154966773776) (lf 10920940892388331913224))) (node (node (lf 918828891648401540) (lf 105565197238424) (lf 1071984270166769830) (lf 138551351017536)) (node (lf 118209782145159) (lf 55530236715013) (lf 827445) (lf 118209782145159)) (node (lf 35736342700049) (lf 6376005711) (lf 3506485) (lf 35736342700049)) (node (lf 15906218149) (lf 14698569883) (lf 138548666662936) (lf 15906218149)))) (node (node (node (lf 13221601413) (lf 35737416572945) (lf 140202833862863) (lf 10604183582)) (node (lf 7674638247921714299016) (lf 139101174472877) (lf 1925347) (lf 139651399532616)) (node (lf 120409073901723) (lf 118210990497927) (lf 140204511707326) (lf 120409073901723)) (node (lf 8265006124671624773784) (lf 14027448465) (lf 3342667) (lf 8265006124671624773784))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 12986944728738600452128) (lf 125355600674856)) (node (lf 10537312403) (lf 106115691372719) (lf 17114718415) (lf 15436021862)) (node (lf 1302559) (lf 119311039013061) (lf 3227907) (lf 1302559)) (node (lf 56628540153895) (lf 14564237461) (lf 3449251) (lf 56628540153895))) (node (node (lf 110512261177481) (lf 12953510069) (lf 1044961022799544484) (lf 12214796342)) (node (lf 47832447049751) (lf 12953575585) (lf 2056419) (lf 47832447049751)) (node (lf 35736342749213) (lf 1679437) (lf 3359007) (lf 35736342749213)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 86871619387416) (lf 10994736881380318609442))) (node (node (lf 17043571204103) (lf 16845889723) (lf 66527500754985) (lf 14362894422)) (node (lf 10330320810210796666888) (lf 125907840344261) (lf 16980598971) (lf 10330320810210796666888)) (node (lf 88521357631633) (lf 14966989007) (lf 3522871) (lf 88521357631633)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 98966515908636) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 69825498701911) (lf 125354795368476)) (node (lf 96217938927759) (lf 68723839311925) (lf 15638257893) (lf 15435874371)) (node (lf 1261025489527668744) (lf 13758931077) (lf 2072701) (lf 1261025489527668744)) (node (lf 106113677910161) (lf 16040845519) (lf 3547567) (lf 106113677910161))) (node (node (lf 1105927) (lf 11879686313) (lf 140202699612319) (lf 15301640227)) (node (lf 10403111059) (lf 139100905906333) (lf 16980484301) (lf 139652339056726)) (node (lf 1286173) (lf 7896134315035445444742) (lf 8523849825) (lf 1286173)) (node (lf 55528088969221) (lf 14027432081) (lf 3539287) (lf 55528088969221))) (node (node (lf 22541666164741) (lf 12148056213) (lf 123709958062240) (lf 12080144436)) (node (lf 99516339626117) (lf 140200686117023) (lf 140203773255855) (lf 16913358972)) (node (lf 122606352326807) (lf 8560262142083443769480) (lf 3482023) (lf 122606352326807)) (node (lf 127005875364007) (lf 14497120404) (lf 85771570872336) (lf 127005875364007))) (node (node (lf 86321394720901) (lf 12953493673) (lf 1612349146718330918) (lf 109964048269376)) (node (lf 118209782161559) (lf 581699) (lf 1728691) (lf 118209782161559)) (node (lf 35736342749201) (lf 14027432077) (lf 3375401) (lf 35736342749201)) (node (lf 128655344124076) (lf 123709622509721) (lf 13087473688) (lf 128655344124076)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 69825364418591) (lf 92369580261406)) (node (lf 113811198828687) (lf 103916399665309) (lf 15638241481) (lf 16912449603)) (node (lf 14563942553) (lf 56630687899719) (lf 139105000063164) (lf 14563942553)) (node (lf 106113677893777) (lf 1712209) (lf 3375433) (lf 106113677893777))) (node (node (lf 10134560903) (lf 12953460905) (lf 140202699514015) (lf 100066832859176)) (node (lf 7748434236364146507923) (lf 35738356211743) (lf 139104127590573) (lf 15033368672)) (node (lf 103914654638229) (lf 1646665) (lf 8523620417) (lf 103914654638229)) (node (lf 99517413499013) (lf 15101206673) (lf 3539297) (lf 99517413499013))) (node (node (lf 40134926082057) (lf 170428463505446) (lf 15504023779) (lf 125356405981236)) (node (lf 6641530511650192507012) (lf 105015642808479) (lf 15906709681) (lf 139654889193596)) (node (lf 7010483411371519295630) (lf 1679555) (lf 3293455) (lf 7010483411371519295630)) (node (lf 1384489) (lf 188022327394326) (lf 9664225296) (lf 1384489))) (node (node (lf 112711552868493) (lf 105565331554456) (lf 1071984270166999238) (lf 126456722931776)) (node (lf 100615985488007) (lf 1859779) (lf 991285) (lf 100615985488007)) (node (lf 53328528777241) (lf 1062963875027648652) (lf 3522857) (lf 53328528777241)) (node (lf 15906250925) (lf 123709622395033) (lf 125354526933016) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 123710025162959) (lf 117658348077086)) (node (lf 114910844559501) (lf 106115557138589) (lf 1049465172316979368) (lf 126457259802696)) (node (lf 102815008792731) (lf 127007486189767) (lf 8523604031) (lf 102815008792731)) (node (lf 123708011454617) (lf 14027448521) (lf 3539273) (lf 123708011454617))) (node (node (lf 11208351879) (lf 12550840499) (lf 1843297) (lf 109962437656616)) (node (lf 29139004497941) (lf 106115691405495) (lf 17114718439) (lf 15301804132)) (node (lf 846764701413228692) (lf 12101532530700077023240) (lf 8120967233) (lf 846764701413228692)) (node (lf 1026915284316102788) (lf 14698602707) (lf 3539303) (lf 1026915284316102788))) (node (node (lf 110510650499205) (lf 12819292311) (lf 128108474179749) (lf 12214362166)) (node (lf 47830836387863) (lf 7084410014100092207262) (lf 130857723101360) (lf 47830836387863)) (node (lf 8191210140077751713934) (lf 1925327) (lf 3490073) (lf 8191210140077751713934)) (node (lf 11879653541) (lf 999917878962176150) (lf 9664659472) (lf 11879653541))) (node (node (lf 918828892453732493) (lf 12819341499) (lf 1071983720075411622) (lf 139650862661696)) (node (lf 6715326495144419672198) (lf 11953832472922519257092) (lf 991337) (lf 6715326495144419672198)) (node (lf 53328528744465) (lf 7449747535) (lf 3359031) (lf 53328528744465)) (node (lf 12684992653) (lf 16846119067) (lf 139648178307096) (lf 12684992653)))) (node (node (node (lf 11074183301) (lf 11879702697) (lf 123710025097375) (lf 138549069316126)) (node (lf 7674638256168252850316) (lf 139101174472861) (lf 2056427) (lf 123159664394326)) (node (lf 120409073868947) (lf 127007083520135) (lf 140204511576254) (lf 120409073868947)) (node (lf 303139) (lf 123709085556937) (lf 3178833) (lf 303139))) (node (node (lf 13356032135) (lf 1482805) (lf 123710025179345) (lf 11275272232)) (node (lf 12147925139) (lf 106115691372703) (lf 17114718383) (lf 138553901154406)) (node (lf 86441664369572614550798358) (lf 8560262142083443769540) (lf 3252619) (lf 86441664369572614550798358)) (node (lf 88858040197222780681601030) (lf 14497235140) (lf 3187075) (lf 88858040197222780681601030))) (node (node (lf 110512261243017) (lf 12282405033) (lf 1062975421309026468) (lf 138550679928886)) (node (lf 100615582834835) (lf 12953559201) (lf 2056403) (lf 100615582834835)) (node (lf 53328528793629) (lf 5436448837) (lf 3490079) (lf 53328528793629)) (node (lf 1433773) (lf 15101272279) (lf 92369177608216) (lf 1433773))) (node (node (lf 9961593105863934074886) (lf 12550824091) (lf 57731273269289) (lf 15033172035)) (node (lf 10330320810210796666888) (lf 15369576645) (lf 17114816731) (lf 10330320810210796666888)) (node (lf 106113677910173) (lf 16040730831) (lf 3375425) (lf 106113677910173)) (node (lf 1433647) (lf 53332555702301) (lf 100066027552796) (lf 1433647))))) (node (node (node (node (lf 1597573) (lf 12819226791) (lf 53332690001951) (lf 10469965852)) (node (lf 113810124972175) (lf 68723839311901) (lf 128108608659657) (lf 1925187)) (node (lf 14563877015) (lf 15369543813) (lf 16980590828) (lf 14563877015)) (node (lf 123705863954577) (lf 14966972559) (lf 3227973) (lf 123705863954577))) (node (node (lf 2617368583) (lf 106114751766673) (lf 140202699579599) (lf 983075)) (node (lf 14161207443) (lf 7084401006900703232156) (lf 16980484269) (lf 125359358771296)) (node (lf 85837127663781805736230924) (lf 8486430125394151096454) (lf 8523849793) (lf 85837127663781805736230924)) (node (lf 88255274414894044026257412) (lf 15101206729) (lf 3318163) (lf 88255274414894044026257412))) (node (node (lf 22541666230281) (lf 103915996881045) (lf 123709957996704) (lf 13087703092)) (node (lf 10537312389) (lf 105015911309471) (lf 9372022478413690945710) (lf 17047576702)) (node (lf 87421577519247) (lf 8560262142083443753096) (lf 3547567) (lf 87421577519247)) (node (lf 127005875298439) (lf 1761367) (lf 86871082516496) (lf 127005875298439))) (node (node (lf 112709673787525) (lf 12953493657) (lf 1612345848116068390) (lf 117660629778496)) (node (lf 100615985488019) (lf 1614019) (lf 137454121795762) (lf 100615985488019)) (node (lf 53330676293663) (lf 15906480325) (lf 3424553) (lf 53330676293663)) (node (lf 3288703013) (lf 15101272265) (lf 109961363914776) (lf 3288703013)))) (node (node (node (lf 106662426886276) (lf 16040583343) (lf 123710025195735) (lf 105563719991326)) (node (lf 927837190414786694) (lf 139100906021045) (lf 15638241449) (lf 16913031292)) (node (lf 14563877001) (lf 56629748359175) (lf 16980476092) (lf 14563877001)) (node (lf 123705863938193) (lf 53331750363153) (lf 3424585) (lf 123705863938193))) (node (node (lf 11208302727) (lf 11879653521) (lf 9371954918371161194702) (lf 105564391079976)) (node (lf 1220629) (lf 69823350956087) (lf 130307497500845) (lf 138553498501216)) (node (lf 103914386137229) (lf 12101532530700077023300) (lf 8389599329) (lf 103914386137229)) (node (lf 125906229502117) (lf 1761491) (lf 3359079) (lf 125906229502117))) (node (node (lf 110510650499207) (lf 170428463505430) (lf 1053968771944571074) (lf 12080578612)) (node (lf 1237015) (lf 140200551833775) (lf 15906513073) (lf 1237015)) (node (lf 8191210140627843104918) (lf 1794253) (lf 3375385) (lf 8191210140627843104918)) (node (lf 10920940888539839889416) (lf 1540282755446259734) (lf 13087408144) (lf 10920940888539839889416))) (node (node (lf 112711552966797) (lf 100067639099544) (lf 1071984270166999206) (lf 15772155968)) (node (lf 118208171532423) (lf 1613893) (lf 1024101) (lf 118208171532423)) (node (lf 35736342732817) (lf 1695823) (lf 3309867) (lf 35736342732817)) (node (lf 12684992677) (lf 1008925627905540248) (lf 15771828248) (lf 12684992677)))) (node (node (node (lf 10000375941) (lf 35737416622121) (lf 140202833862871) (lf 123155906297886)) (node (lf 6493974569610265067656) (lf 139101174472885) (lf 1941739) (lf 13422755912)) (node (lf 120407194837147) (lf 113812943986823) (lf 140203773386943) (lf 120407194837147)) (node (lf 123708011454609) (lf 15101206735) (lf 3162443) (lf 123708011454609))) (node (node (lf 13355835527) (lf 12148170899) (lf 6510338129) (lf 117659019165736)) (node (lf 10268876947) (lf 106115691405471) (lf 16040911055) (lf 138553766936676)) (node (lf 846764701413228684) (lf 12101532530700077006856) (lf 3162371) (lf 846764701413228684)) (node (lf 1368103) (lf 14430134419) (lf 3482023) (lf 1368103))) (node (node (lf 110511187370117) (lf 12282290327) (lf 1062977070778040516) (lf 123157516910646)) (node (lf 30238247673863) (lf 1581121) (lf 130857454665904) (lf 30238247673863)) (node (lf 1318945) (lf 1794243) (lf 3522841) (lf 1318945)) (node (lf 15637749925) (lf 972895731106496662) (lf 138548129792016) (lf 15637749925))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 1908841) (lf 13422362691)) (node (lf 7895918115861830975622) (lf 11953940561512599404548) (lf 17114833147) (lf 7895918115861830975622)) (node (lf 53330676293657) (lf 5302181903) (lf 3473719) (lf 53330676293657)) (node (lf 15906349229) (lf 1126021967331868826) (lf 86871887822876) (lf 15906349229)))) (node (node (node (lf 13221666949) (lf 106114751783057) (lf 140202833862815) (lf 139648580960286)) (node (lf 7674638256168252850312) (lf 103915996946589) (lf 16980484325) (lf 125358687682646)) (node (lf 837756402579759250) (lf 127008023109831) (lf 140203706269886) (lf 837756402579759250)) (node (lf 319523) (lf 14027432137) (lf 3359063) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 123710025179297) (lf 138549740404776)) (node (lf 10537345173) (lf 140200686117047) (lf 16040714415) (lf 139653412798566)) (node (lf 86441664369572614550765582) (lf 7969930299079227113608) (lf 3293443) (lf 86441664369572614550765582)) (node (lf 100617059377319) (lf 14497235092) (lf 3416479) (lf 100617059377319))) (node (node (lf 7379454317793767399558) (lf 12282405017) (lf 1062977070777794724) (lf 139650191573046)) (node (lf 118207768879251) (lf 869299194305052832) (lf 2056371) (lf 118207768879251)) (node (lf 18144022437905) (lf 6241755205) (lf 3522847) (lf 18144022437905)) (node (lf 1532077) (lf 14564384969) (lf 98966247473176) (lf 1532077))) (node (node (lf 87420906365063) (lf 16845856923) (lf 66527500738601) (lf 15033983072)) (node (lf 1261025489527685140) (lf 13490495621) (lf 17114816699) (lf 1261025489527685140)) (node (lf 123705863954589) (lf 14966972615) (lf 3440961) (lf 123705863954589)) (node (lf 7449468967) (lf 68725987057693) (lf 105563585773596) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7921e4c30d0791 0xf3a15cc2b90586 0x40c2a785490b3e 0x167a367c4070587) (w 0x1b4e2c686d18b82 0x16842a285b108cd 0x11f40dd83cf0a8b 0x17042ba46d5861a)) (q (w 0x93c36cc54f0daf 0x1b76108808e8db7 0x26a36fc4e308dd 0x20e1ac80770106) (w 0xc22370c4dd0a31 0xef41df849f003e 0x1b8e1d884f90a0e 0x4cc09c82770245))) (q (q (w 0x1b9e368854e8dcb 0x1bae08186e98796 0x13741df46ed8092 0x36c12746ef8a0e) (w 0x1bce27b85068de3 0x1bd608980b90261 0xf6237bc0db0799 0xf0237cc4150626)) (q (w 0x187237dc0cb05fe 0x1bf635786730312 0xade15b82c103c9 0x17c4160c3eb0d2d) (w 0x15662df85588dff 0xefa380c4f70a15 0x62433847038186 0x1bca382c6ad0c36)))) (q (q (q (w 0x1c263358707893e 0x18ea385c6730cea 0x1c36320863f0e0e 0x18f2387c2970e01) (w 0xa84285471184d2 0xb4c0f2471389ee 0x1c5e162851c8e2b 0x16dc2d047198856)) (q (w 0x124422b471b8b62 0x1c7e18c83d68e3b 0x193a390c2f90779 0x13dc28447118e22) (w 0x1c9618d83d88e47 0x112a393c2f90789 0x1bc09b4729874e 0x1cb624f850e8e57))) (q (q (w 0xefa397c2970a15 0xa8c2854731875e 0x1cd627d81e48e67 0x15c239bc1e903c9) (w 0x1a2c00745718b7e 0x1a2e252850e8b7f 0x1ce617c80bb0789 0x79239dc4f70e65)) (q (w 0x654321473d8592 0x17042d7473f8c96 0x1d0627c83f68b5f 0x11220edc56f03b5) (w 0x13622b7c183083e 0xf2a3a1c4a7044a 0x3a2cfc5490b3e 0x16ec2bf46138c26))))) (q (q (q (q (w 0xbf422d45678ace 0x1d1628084e68aff 0x163a0b3c1670bb5 0x13dc28c458f8b76) (w 0x1d1e10084d68b77 0x14ea3a4c04b0b85 0xa840f2474b8b72 0x1d2c2cc474d851e)) (q (w 0xfda3a5c3490002 0xa940f2474f822e 0x150c2a042918522 0x150611b80ac854b) (w 0x168a2a1c23909cd 0x1d462bc85a38b56 0x115a3a9c4f909cd 0x12a41ac47558942))) (q (q (w 0xba426b84d306f2 0x135c0f684d08eaf 0x12c626884b10eb3 0x9423adc4ff03c9) (w 0xde426b47518ea2 0x1b3e06a86ce8ebb 0x155a2c9c5ab0b25 0x33c08145578a8e)) (q (w 0x14f429d80008ebf 0x14f624083328a77 0x40a3b0c115029d 0xed43a24763808e) (w 0x14f6026853c8ecb 0x15ea2b6c5470ad9 0x7040f245478a8e 0x16662cc83488af7)))) (q (q (q (w 0x792144c28903c9 0x1d3a146c29f051a 0x16423b3c4fd084a 0x1da62a985918b6e) (w 0x94a256c4ad08b1 0x1b64081476b81a6 0x14e429b80008edb 0x14e6159876a8a6f)) (q (w 0x154c2b4c5b70ad1 0x1b9e37383cc8edf 0x1d6a3b8c0cf079d 0x58c367475b893a) (w 0x1dce05780fe8d9f 0x146a3bac2ad04a5 0xc1c22d477789ee 0x1dee02681028ef3))) (q (q (w 0x73a3bec2d10a41 0x9423bfc1a30902 0x34c2a4c5490aea 0x1da63b481028aeb) (w 0xf123c0c22b0139 0x2bc1e14783860e 0x1e1e16585208f0b 0xf523c4c1170269)) (q (w 0x9f4273478b875e 0x13fc3c3427d84fe 0x23e104808e84ff 0xf02144c2930511) (w 0xd8c2694787875e 0x10341e7478d89ae 0xea419f478f861a 0x1400180f6867f)))))) (q (q (q (q (q (w 0x1e4e26181e48f23 0x1e1a3cac41507a5 0x103c1e9479787ba 0xedc1eb4799876a) (w 0x3ac2df479b81d6 0x13402385d08f3b 0xa5c36282888ba3 0x1e8620f851c8f3f)) (q (w 0xcca3d1c3a7068d 0x113423746d38da6 0x1e9e1ce844a8f4b 0x11222d8c5b70b61) (w 0x105422445b7872e 0x103430e47a9872e 0x84a3d5c6a30d9a 0x45414047ad810a))) (q (q (w 0x1ec61ee878a8f5f 0x1a56241847b0d29 0x1cda3d9c49f0a11 0x136c28d47378406) (w 0x12d428c47b588ea 0x12341d384d68f6f 0x1eee1b580768f73 0x1aea152c2a50001)) (q (w 0x103c1ec47bd8376 0x1efe025833687b3 0x27a3e0c08502a5 0xb3c39e47c380fe) (w 0x1f1620b83d48e7b 0x4e22c1c5850b05 0xc3423347c78032 0x1f2e3ad851a8f93)))) (q (q (q (w 0x1f361d384890689 0x1f3e25082fb08ad 0x1f4614d828b03c9 0xaa60ee81e30551) (w 0x157a3e9c44d08d9 0xc743e6455f8b0a 0x147425e875a8b0b 0x9fc38a87cd8a3e)) (q (w 0x136c22e4715896a 0x14723ebc5070fab 0x1f663ad81e50596 0x1f6e00c81f10369) (w 0x23a1c4c3890db9 0x1274281408f806a 0x131e24c84c68a07 0xc9a195c2e90655))) (q (q (w 0xbb4227432785d2 0xc961748324889f 0x1be2184c2e70611 0xba419446dd87c6) (w 0x67e0cf81bc8653 0xc420dec2e305ed 0xb8c17a42f785ca 0x6760ce81a685eb)) (q (w 0x1e3a0d3c4790f91 0x36c3ba431181aa 0x7860f087568df3 0x20a371c3570dc5) (w 0x14fc00040838016 0xae2a5802a8003 0xd2229fc5970691 0x17042ad43498b36))))) (q (q (q (q (w 0x15562d585548a97 0xaa2adc5ab0ab9 0x16f429f402b8b56 0x15762dc85868a7f) (w 0x22a6c5a70a99 0xd4400740018b4e 0xbae175800e86a3 0x3a173c2e7001d)) (q (w 0xba400742e185c2 0xbb6176800e85d3 0x3a1a6c34d001d 0x18cc007435786ae) (w 0x165e341800e8b0f 0x3a2cdc663001d 0x1a4c00745a78d1e 0x16e633d800e8b57))) (q (q (w 0x3a2dec5e5001d 0x191c00745c18cfe 0x3e2e7800e8bcb 0xd62006c00d06b1) (w 0x2c1ac4007800e 0xd661a786e28017 0xbaa041c0030105 0x12ec2e7c00b000e)) (q (w 0x173a319c3b30dc2 0x125c25286330836 0xefc37783b30762 0x123417e83468b9f) (w 0x16fa323c3a70c67 0x1b0c003800b001a 0x19ee15686f08cc7 0x134233fc547049d)))) (q (q (q (w 0x2a341c4a10742 0xd12347c4110836 0xb521a2c3a70926 0x13dc2dd851d041e) (w 0x14c429586cc85ab 0x1b8e27586b68d27 0xe5c221475789d2 0x19323c7c41b0eeb)) (q (w 0xf023e4c4eb09da 0x83404b47dd87be 0x7b439a47df8406 0x147239ac50f0a16) (w 0x87c0f247e189ee 0x13741eb4227844e 0x1f960dd84648fc7 0x2b23d7c2350f5d))) (q (q (w 0x44c11b83b701d2 0x35c15240ad8172 0x11402182a48fcf 0x116068824e8087) (w 0x7440d281b9054a 0x10e022804303a6 0x198a0d2c25b0cb5 0x13ec28541b98842)) (q (w 0x1fae1b480768fd3 0xc223f6c0d30205 0xf7c1b382490042 0x143c1df83c309be) (w 0x1fbe1d780c90a16 0x1fc606880b101fd 0xefa3f9c1bb08cd 0x32c1df47f58192))))))) (q (q (q (q (q (q (w 0x10a421186628fef 0x605880008847 0xc6c07487f705d1 0x1c8421183d307aa) (w 0x342cd4429875e 0x16aa3fbc0070016 0x1fe636380070016 0x1fee03280550141)) (q (w 0x1c923e1c04f0f85 0x2cc3f3472581de 0x1f9e08287f10206 0x1e12214c3df0851) (w 0x13419b810505de 0x10a61d784290d2e 0xda43f8c01b0611 0x1ff606481390786))) (q (q (w 0x1f0e3fd87c30b7d 0x1fee07480ef0b7d 0x9c23cec0f30f39 0xb7a3ffc2490466) (w 0x1672400c4a7056e 0xb343d6453f8a7e 0x1eb616887e08b3b 0x200e14b82950c11)) (q (w 0x2016366842b0c39 0xcd2403c4b509ad 0x143a17ac2f505ee 0x137c28542f79002) (w 0x202614b88018492 0xa942c4858b05e9 0x162e25a851e85eb 0x412405c02105cd)))) (q (q (q (w 0x71412c480d809a 0x340058596901f 0xe142108811800e 0x129c15c87770fc2) (w 0x1ae414b8723094a 0x1acc29785290d6e 0x205625a85209027 0x1c7e1d783df0e3d)) (q (w 0x1fda40bc0cb0b4d 0x14bc339466f8cde 0x201438b47f78a6a 0x94238bc6cd0c3a) (w 0x12ec2dd481981a6 0x21c1cd809c9037 0x207e00682e8903b 0x208627585350cd5))) (q (q (w 0x5f43e6822905bd 0x204c4104823858a 0x12f43a6481389d6 0x85c10c81da9043) (w 0x12e40e2846e83b7 0x86611487cc842f 0x204c412c4eb0d3d 0x246048809a9027)) (q (w 0x204c413c4ef0d69 0x1e763ce83d49053 0x20ae18d80f307ad 0x16fc416c0bd077d) (w 0x20be1d786fb1056 0x13dc389873d0a39 0x20ce1d783da9063 0x1c0241ac52d0d95))))) (q (q (q (q (w 0x1c4c39e87771042 0x196c41a86c90d86 0x208640988290ce2 0x3e4410824b04e1) (w 0xf7c4174821839a 0x20d627d850c905f 0x93a417c82f0cb5 0x11d43de48378dae)) (q (w 0x20e615c87cc8f7b 0x20ee2a98591066d 0x8a411082b90f95 0x20f6162851e8f97) (w 0x1b2c413870f0d91 0xcca41fc8211026 0xf6c29d830b05e6 0x94406780d101ae))) (q (q (w 0x153c2a986d70b22 0xff42cc83490fce 0x84c0be81b70c0e 0x88404684bf05be) (w 0x13e415b81e50cc6 0x129425384dd09f6 0x1b04313850f0a16 0x13424086890d86)) (q (w 0x198c27c850a87fb 0x16bc3f286bb063e 0xcd41a4858d06b6 0xf6c303830b0fce) (w 0x1b0431383af0fde 0x13435a84810d12 0xbc43a5453b8d2e 0x154c2c8833705e6)))) (q (q (q (w 0x33c06880d70a76 0x120434486c10c4e 0x34634b804d0d6a 0x34406bc6db0205) (w 0x69402685150a26 0x100441f84090806 0x1a5c41486c9052e 0x14ee40986a11042)) (q (w 0xbda3a5c4a70a1d 0xe3c2ea82f7830a 0x1a5c36182150a76 0x208441486c9052e) (w 0x204c41f840b0c36 0xcdc17883488a77 0x1b5c2b485910086 0x344081854f0aa6))) (q (q (w 0x1b0431385150a26 0x13435a84810d12 0x100c20484010d2e 0x1a840d2853b086e) (w 0x20a43648297107e 0xbd2021c8131042 0xa40dd835f05e6 0x14e40228337066a)) (q (w 0x152c36b8591027e 0x34c081854f0aa6 0x11602684810566 0xb7c1fc817d0c0d) (w 0xdbc21182b707fa 0x88427c84a50cc6 0x13ec28784a703ca 0x112068c6c30a16)))))) (q (q (q (q (q (w 0xdbc068861b0872 0x142c25284f90cc6 0x1a8434486270a1e 0x3460dd81ce808b) (w 0x40c06984290c35 0x16b42d485570b1e 0xbc602684810876 0x35e15980d301ad)) (q (w 0x8c406b82f70c35 0x114178838f0baa 0xa5c021825b0cb6 0x13441f88290d92) (w 0x1a8435a86c30d2e 0x1b22021c8211026 0x1db4129404589de 0xbc627c866281af))) (q (q (w 0xbce118818505bd 0x16fa17ac5750a9d 0x129c05e84f90106 0x1b0c28783bf0a16) (w 0xc4c1e942f78fea 0x1c8417b43378cc6 0x1bec27786c9052e 0x10435a83af07be)) (q (w 0x11c2ea83ab0462 0x10c40988210d42 0xcde27c833685ef 0xd2608186d90a71) (w 0xa5c39083370a15 0xebc1ef85250d92 0x11b410581e4866f 0x129c26d84fb08e2)))) (q (q (q (w 0x198a1afc50f0a16 0x34c1a443f9896e 0x204c19b86a08693 0xcde41f80431042) (w 0x186c2a782b3106d 0xf5c06787fb0206 0xc641d783df0df6 0xe541cf866287fb)) (q (w 0xebc1ef87208807 0xd2430d84230813 0xbdc1fe86bb0376 0x1a840218337105e) (w 0x1ff2021c83f1026 0x1f0a17bc295075e 0x2b411882f70756 0x181c338861b0baa))) (q (q (w 0x5b40bb816302ea 0x204c350804302ae 0x16ec10787d88087 0x11ca056c7130fc2) (w 0xec07a42f78972 0xcde41683d507a6 0xc221a4c00b1015 0x136c23643fd800e)) (q (w 0xb4c3e644298a32 0x7442b382d8886f 0x1b1c00687f88873 0x159e3b781028a77) (w 0x90c285457583a2 0x8a411081e48b1f 0x1b1e38982b88b53 0x207a3b6c32307ad))))) (q (q (q (q (w 0x4c23b7c3130636 0x2723e1c2490fb6 0x2f417447e58446 0x11b410581c88fcf) (w 0x126c22747ef88e2 0x126e05e83c0889f 0x12c23fcc5570b69 0x129437948138976)) (q (w 0x88c042809c903f 0x1d7e2ab875e9043 0x1f6e3ed84e50491 0x20a606982ad049d) (w 0x118a417c3670611 0x19da1b8c37506e2 0xdd617282e3065e 0x20fe04f80130139))) (q (q (w 0x11a62348381064d 0x1da420c0a50245 0x4e04e809f0026 0x1f2a421c49f0a0d) (w 0x1441754845896a 0x8422a81b4908f 0x21261d883c288ab 0x212e25181af08b1)) (q (w 0xf5a426c44d08b1 0x1c6c231484f875e 0xebc1de4851879e 0xf9c17e83bc90a7) (w 0x215e1ee873090ab 0x4ca42cc2010395 0xf320a2c1450292 0x1242e6414981b2)))) (q (q (q (w 0xe341d6833110b7 0x40a198c2e305ca 0x1134273485b90b6 0xef400f83be90bb) (w 0x217e05a80fe803f 0x147a33fc67f0b49 0xfa43814861897a 0x2196274868c90c7)) (q (w 0x1a02433c4ed0c89 0xeb4223486989d6 0x21b61d3867690d7 0x11b237bc2e50ded) (w 0x21c6260886f862a 0x12ec439c41b0a3d 0x3400382e090eb 0x120c19942e1872e))) (q (q (w 0x6ca43bc2e305ca 0xa74287487983e6 0x21f6260847490f7 0xb823f9c2e50fe5) (w 0x127c39142e18742 0xf0617e83c090ff 0x147a440c41f0a3d 0x1422441c4bb085a)) (q (w 0x9dc28548858536 0xcc6198886c910f 0xf5a436c3af003d 0x1fca444c3d506fe) (w 0x1a1c17047f388fa 0x222e2c8833285c3 0x22361e9803b07a9 0xc22447c3a10895)))))))) (q (q (q (q (q (q (q (w 0x40a448c49f094a 0x61c42d48938092 0xebc3ee485b82ae 0x2fc1df47dd85fa) (w 0xd1a05fc3af07c2 0x13742854895872a 0x221e443811e912f 0x4d2392c4190e49)) (q (w 0x111a44cc191052a 0xabc42d8691083e 0x364414824f0c22 0x5242d285570a8e) (w 0x16842c8833105ca 0xb941ee86790292 0xcc61f386550cee 0x1914348c2970e59))) (q (q (w 0x13ac276868d0d02 0xcc4322c66109d2 0xcc41f485e28663 0x120c02586d28663) (w 0xbf433c86770dee 0x30c43183c5075e 0x18442e682690c62 0xb8c17281830326)) (q (w 0x1bba308c3310caa 0x155c24f8105015e 0xccc27485950d1a 0xb8c1728483009a) (w 0xecc01882ea85c7 0x21542bf8015067a 0x19dc1d3864705fa 0x219200ac15705c6)))) (q (q (q (w 0x18c40d58459093e 0xcc430885e3002a 0x13e400582e0802b 0x13a4346849f0a0e) (w 0x1a1c22583a1072e 0xb8e17e83c485c3 0x5417042e58186 0x141c43240158662)) (q (w 0x136c27083bd08a6 0x112a00ac331002a 0xe342f185cd0326 0x21dc1ba804d0096) (w 0x1fcc2d985930cee 0x123c34286770c62 0x5423b8485091a 0xefa00ac3310caa))) (q (q (w 0x5443442e18766 0xcc624f8834802b 0x1d021bac3b30781 0x13f41fb4453881e) (w 0xdf428f45cd8822 0x54433437d86f6 0x178e44682e8802b 0x112a308c3150679)) (q (w 0x1374283463186c2 0xd8c330c3bd0cab 0x54344467786c2 0x19e61ca84d6802b) (w 0x1a22322c6450d11 0x5433e86450a6a 0x191625f84d2802b 0x135a33ec1cd0929))))) (q (q (q (q (w 0xc9c1e946818976 0xb961f582e48d0b 0x1a1e06183e10e61 0xf52346c2fd10a5) (w 0x21e422b46d3876a 0xdd237bc4e108b6 0x86c16c4375816e 0x1d0620d881a8e63)) (q (w 0x9623f9c4a308b1 0xe5c409481b85a2 0xb2c3d748138696 0x7943ad828d0f5f) (w 0x4ca41ac22b0446 0x840d9485380d6 0x219622b81ef10b7 0x118c23381ff033d))) (q (q (w 0x59e0bb816683ff 0x1c005800d0b79 0xed422944678bde 0xe4c1ce800a88a7) (w 0x219e39e87768bdf 0x1b5c434c0d9049d 0x7dc13a81e490ef 0x217a43cc50b0a0e)) (q (w 0x12bc22e485f82b2 0x226e20283ca895f 0x22762bc85a30795 0x1bc6378889f81b6) (w 0xc340d3871b079d 0x1c6e2748626834f 0x1e92450c4e90c51 0x127c45047a5838a)))) (q (q (q (w 0x412450c4eb0c4a 0x129439148a3808e 0x15dc2d884648e47 0x64c1d6844a88cb) (w 0x18ac45086f2914b 0x1cb4312462b8a56 0x18ac311829709d6 0x1d441e546238c4e)) (q (w 0x18ae0d784ac8c4b 0xbda3a8c4b50eed 0x5a408242f78382 0x188c38d86289143) (w 0x18a617e83c28c47 0x1ca233cc4bb0cf1 0x13741e1471b87da 0x229e25e87d08e53))) (q (q (w 0x225e1f48897077d 0x112a454c37b0895 0x189a455c3a707ce 0xe8426c462789da) (w 0xeb422448ad894a 0xa7434548af8326 0x22ce25e87769163 0x188631186270c41)) (q (w 0x1a32311c3e30e49 0xfac1ba462787be 0x191e1f3864686eb 0xbda346c18f10a5) (w 0xd5440942f78916 0x17c001806086ab 0x1861d9882c80bf 0x631080b30001)))))) (q (q (q (q (q (w 0x12fc1a4c00d0691 0x75c0ea833b09ae 0x841b381b50612 0x7cc1df83c303ca) (w 0x127426e84fb09f2 0xa8c39988010a1e 0x1d242f341d58192 0x8ac26c41d78ba2)) (q (w 0x1cb40ea45d1894e 0xd9c28741d58546 0x1c961d4844a8bcf 0x118a3a4c6e901fd) (w 0x1acc4084801861a 0x129c150850e9023 0x7dc43c87cc9027 0x204420885bb097a))) (q (q (w 0x1d043808507094a 0x110a359c4f70d66 0x112a3a0c3a707ce 0x20b61d383e70322) (w 0x1f9a429c4eb0d71 0x79c0ce47e78196 0x79e3ab86c8833b 0xf0a361c4e90d85)) (q (w 0xc241e148b585ce 0x102c20386a4916f 0x1854202861e8817 0x13ac353440b8816) (w 0x22ee20683ca9173 0x1aba45ec8b90d59 0xbac45a48bf89d2 0x230627486a2916b)))) (q (q (q (w 0x126623a84990f25 0x111a3c9c8a90889 0xf741de48a98742 0xacc06d82529187) (w 0x22ee06a88ba918b 0x40a463c4e10785 0x14da464c0d502c2 0x188415245378c42)) (q (w 0x76e31081da854b 0x18862f883e10d41 0x232e270848d0afd 0x34003800b0b81) (w 0x63416f46ab8d56 0xedc07583d4919b 0x229e4538776876f 0x11ca467c4df0a0d))) (q (q (w 0xfcc090457b8af6 0x7b416f40ab8156 0x3543a441ed83ee 0x78c15343f382c2) (w 0x1cf429048d183ba 0x1d60fc807491a7 0xbfc06083eb0789 0x235e06583c291ab)) (q (w 0x236626d84e30501 0x11ba46dc0310649 0x6ec12648dd890a 0x1dae0dd876a849b) (w 0x217a46fc15f0205 0x3642a4485f8aaa 0x964185877091c3 0x13ac408477188ea))))) (q (q (q (q (w 0x125c24e850691c7 0x116442d8456892f 0x230e1d788c2893b 0x1b12472c6d10791) (w 0xb443d04497892e 0x1e8606d86d48d8b 0xef2473c1a1047d 0xdc19348e98612)) (q (w 0x23b600e81b291d7 0x125a1c8c53f0721 0x31c3c144978d86 0x17602e8344818f) (w 0x72a1a2c41f0f59 0xb440a980350412 0x17da29fc17f1036 0x17f62fe860b1036))) (q (q (w 0x1a9c35b86b30d71 0x14fe20f853e8d67 0x147a361c41f10d5 0x1e0e25a841f05a2) (w 0x210c15184f70c15 0x6740e8460b8e5a 0xa643e6419d839e 0x1cec2f941d19046)) (q (w 0x1cee2ef85f50bb2 0x1932028c0510b4d 0x193632886530e0e 0x177c2f9870f0be9) (w 0x1eb60e384708bbf 0xcf2411c4b908e9 0x148c33948ef891a 0x12d43e948f18a56)))) (q (q (q (w 0x125c43348f3890a 0x1cf624b873c90cf 0x23d624f848d08bd 0x197a384c7090ce5) (w 0xd40e548f784b6 0xa0c47387d691f3 0x146a473c49f0e5a 0x12d446e48fb896a)) (q (w 0x136c22b48dd889a 0x23fe242845691fb 0x6dc0dd88dd0d79 0x23fe22688fe9203) (w 0x79215cc4970571 0x125c04141e5892e 0xade24b82b68107 0xa32148c4970521))) (q (q (w 0x125c144428d892e 0x12c624b84b08513 0x1cda38ac4970e29 0x125c3e84737892e) (w 0x1d3624b874c8fa3 0x1a3ecc4970fb1 0x125c39a4007892e 0x89e24b82268e6b)) (q (w 0x32005c4970015 0x125c347400d892e 0x20c624b88308d1f 0xd7a056c4970159) (w 0x125c3e5435f892e 0x20e624b88388f97 0x16a21fec49707f9 0x125c36345a9892e))))))) (q (q (q (q (q (q (w 0x211624b88448d8f 0x21e23b7c4970edd 0x125c41a4879892e 0x17be24b85ee906b) (w 0x234a1a4c4970691 0x125c2bd48d3892e 0x125e24b88a68af7 0x17923cfc4c30f3d)) (q (w 0x61c43548a7800e 0x241600685a69207 0xe741c985ef000e 0x3400588a68bdf) (w 0x1f3639e87cc914f 0x161e003800d0b0d 0x792430c2d310c1 0x8d416a490785a6))) (q (q (w 0x242e03280229213 0x2412258c4b50961 0x172482c0070016 0x12f43a6405d87da) (w 0x17160b985c487db 0x7920b2c1650b85 0x792486c21d044a 0x1bca163c2cd058e)) (q (w 0x10b433746f3894e 0x3142de490f884a 0x135a488c5d90172 0x2b2489c3a70926) (w 0x2c2c34915883e 0xaec15a81e48b0f 0x39c07685c0856b 0x245e1cb84468577)))) (q (q (q (w 0x1d86163876103c9 0x210c247849f11f9 0x24662d482de91fb 0x246e07680e70b7d) (w 0x11ba0d4c1a90959 0xe8c33144ad8972 0x1d6c3d7491d8732 0x1d643ad47af83ca)) (q (w 0x15162a28148923f 0x245a490c41d0cc5 0x12943314923883a 0x1352492c50f09f2) (w 0x10943314927897e 0x24ae155824e9253 0x79433184bf1225 0x13ec27c84a5121a))) (q (q (w 0xe9c3a1850b0a1e 0x11cc35d492d8926 0x20ee41d8102925f 0x21e2498c18f10d5) (w 0x24ce3f085bb041e 0x198a21bc4370fb1 0x17523ecc4110836 0x10b449446ed8dda)) (q (w 0x24d608985be9253 0x24de1c9839d0cc5 0x198a445c30d1115 0x11143c984130742) (w 0x96249dc44b1273 0x58407f493d859a 0x250608b8132927f 0x7924a1c087013d))))) (q (q (q (q (w 0x12b40f24945894e 0x24fe06a893e928f 0x1f821c7c38f0f7d 0x1efe27b851b070a) (w 0x228a3b1c1750ec5 0x5643a448a382ea 0x252e06a8949881a 0x18324a6c4b708e5)) (q (w 0x12dc26b460d8312 0x13ec33184030b52 0xbec42d888509f2 0x113424f845708b2) (w 0x804239485b890e 0xc040d8845a910b 0x253e01c84708603 0x13624a8c7d105bd))) (q (q (w 0x16a417d8349072a 0x136c22c845709f2 0xd2624f87b30662 0xd224a9c0d50c35) (w 0x11941284349891a 0x255615b891888cb 0x255e35c83490d35 0x19ba4acc3310b51)) (q (w 0x1ecc26984f9096e 0x115c0f781e90bce 0x127c2268459093a 0x11fc23d866b0cda) (w 0x25320f7c477039a 0xe5426845e7862a 0x13e40f2866f0972 0x253624f87b30662)))) (q (q (q (w 0x134426983391109 0xbec4a6874d0972 0x19b4226862b08ae 0x11dc241847b0cca) (w 0xc541af4339893e 0x7921afc4f90cc6 0x12dc29d48858972 0x122434b453b896a)) (q (w 0x21be25b886e929b 0xb1c12c820b0e8d 0x12f4433474783ca 0x103444f88c492b7) (w 0x23160b58602913f 0x7a624e81e908b1 0x11ca165c2cb120d 0x85c0f24907836e))) (q (q (w 0x21324aec4db09f6 0x1074221484d890a 0x12ac283495f8726 0x141c26d849c92c3) (w 0x24f60e2893c893b 0x48a4b1c8770a9d 0x6c3f5412387e2 0x1d61b580748fd7)) (q (w 0x179a1b5c3dd10d9 0x61c36145e78912 0x21be244886e8d87 0x1eba4b2c42b0159) (w 0x8cc48447af851a 0x74616281d09213 0x20020f7c33903dd 0x15242a7433988f2)))))) (q (q (q (q (q (w 0x24ae36b892a92cf 0x142c28784fb1289 0x135a4b4c291128b 0x4124b5c395097e) (w 0x9624b6c1730092 0x104c490496f89be 0x2036406863c9243 0x1d8616387c10ec1)) (q (w 0x1c4c38083ed10cd 0x1f0608b814e87db 0x25c60b881770bb1 0x25ce08180410681) (w 0x24ea1ccc399088d 0x6ec44f493b8306 0x25d62ab8892913f 0x219622688651099))) (q (q (w 0x1fa63a687e903c9 0xbb24bbc00d0c25 0xbb6005800d000e 0x9624bcc4db0a15) (w 0x13cc35a497b858e 0xf124bfc64f12fb 0x2ec1704981803a 0xb862a685628177)) (q (w 0x134c1ac830307f1 0x127c1f7845703d2 0x7a6226885b090a 0x1de21fcc3c712fa) (w 0x1c9242dc3071302 0x3541f385d50e0a 0x41407f8697008e 0x2606356863d101a)))) (q (q (q (w 0x54a392c3e70e49 0x261620e8983810e 0x261e22684870afd 0x21c0a9837b013d) (w 0x12ac181845c810f 0x262e10181e49313 0x263627b88790fc1 0x137427c87210cc5)) (q (w 0xd1c1d88936931f 0x24de17f8059003e 0xc224c8c2610cb5 0x1954390499386c2) (w 0x3642cf4655894a 0x26562a7859f880a 0x13240ec88db08e5 0x122c2238917099e))) (q (q (w 0xb8e1f382e283b3 0x74a267c4ed0d59 0x132c36f41d38436 0x3417346df919e) (w 0x233e18383030016 0xff400682eb0785 0x1d3a1fec00b000e 0x224a46dc4f90762)) (q (w 0x1fc04c499782e6 0xbac17383bc9333 0xe840058007001a 0x1c6c225879306b2) (w 0x129c4aa471b87d2 0x2556285850f09f6 0x1c1c4be499b8c36 0xd2414d849c933b))))) (q (q (q (q (w 0xef224ec48d093e 0x6ec2a4499f8762 0xfce05a83f29343 0x21e616784f710f1) (w 0x26724d1c37f0649 0x2274434499d89da 0xc34428489d81b6 0x269e24e86b4934b)) (q (w 0x26a636a84f30d2e 0x1aec135889f0c79 0x1014159889d0be2 0x26ae30d899d0d96) (w 0x5b44d6c0b50e91 0x8f44d449af81b2 0xfc409049a98c7a 0xb9c0458153029a))) (q (q (w 0xef400f83bf016e 0x5341c3842e8117 0x22c1d880ab029e 0x60413589a9019e) (w 0x181c15b89af0be2 0xa7414d828b0fa2 0x1b2c2028435078e 0x5f44d786068117)) (q (w 0x9ac2f88955080a 0x9be11e826e829b 0x25644be442f8496 0x12741e486969353) (w 0x15e427985a30d6a 0x26a416f82ab049a 0x53431e842f0302 0x101411e89ab0116)))) (q (q (q (w 0x22e35d899d0d96 0x8f40a6c4f3134d 0x414472854e849b 0x10be0b680b5009a) (w 0x17c4217824d0d2d 0x98431e829d0c0e 0x25f2217c263049b 0x22c32d842f0e5a)) (q (w 0x267436584050d76 0x10be15986f08117 0x98c32d449d880a 0x196a24ec49d0de3) (w 0x9ac13085f1135e 0x17542aa88a2934f 0x71411f859d0ae6 0x2d435a865b0346))) (q (q (w 0xf1c2f881e9135e 0x18f425c823d086a 0x121443241e9934e 0x269c432c97d093e) (w 0x101411e829d0c0e 0xacc44e48a38d96 0x186c2f88991080a 0xfe244ec6cb04d6)) (q (w 0x10bc3784991847a 0x10d430d889d1322 0x269a217c6cb080a 0x5f44aa46f1880a) (w 0x8f421a83f8913b 0xfe40c0895487f3 0x10bc44e86070de2 0x2674365808b1146))))))))) (q (q (q (q (q (q (q (q (w 0xfe606d89a08117 0x19c2045c4ed0115 0x19d2217c6cb0a5a 0x10be21785350a52) (w 0x15e2045c99d0116 0x14b606d886910be 0xb0413187a10cb5 0x1bc40a683ee8de3)) (q (w 0x8f421a83c70c7a 0x1bc6135814d880a 0x35414e89ad0c0d 0x1e8630d85f102c6) (w 0x25a4285896b05e1 0xacc29686071162 0x124c3d082610cb6 0x8b437885f107de))) (q (q (w 0x101421a83c7029a 0x127430d414d8c36 0x12941af42618d96 0x12243d0850f0a16) (w 0x53435d826107de 0x1b2c2028435078e 0xe3c04385d4829b 0x13e41e182ef119e)) (q (w 0x13cc35a884309ba 0x21e23e88e50b1a 0x42c04388650d75 0xadc2d48107021e) (w 0x1b2c202829b0516 0x9ac31e82c10302 0x6044aa814d047a 0x93432d4087829a)))) (q (q (q (w 0x16a40f489af0d76 0xa7414587d10c0e 0x25f2083c5f10506 0x21c1f781070692) (w 0x13b43658405029a 0x22c21a83c7133a 0x21c4ce842e810f 0x22e19d84d6810f)) (q (w 0x1c0414b87070f91 0x13ac36a8956820f 0x208c3f4410b81b6 0x53614b881312f2) (w 0xa5c08582650c81 0x134c31588848217 0x113424289590662 0x1afc27586b9093e))) (q (q (w 0x23dc32982970216 0x41c329840b0c3e 0x41e2948087078e 0x42e28284eb0e11) (w 0x10ba0c0c4eb0cd5 0x41e29a81070216 0x229c0f2842510c1 0x220c14b829b0516)) (q (w 0x42e40f8701058a 0x1ae20f4c0d90ec5 0x194c14b84eb0e5a 0x41c29480870216) (w 0x207c48780ac8217 0x41c0858643085e 0x76a083c0870a6a 0xddc014807d0a9a))))) (q (q (q (q (w 0x4f409f83cf0222 0xb642ad85a30436 0xfe437c857d0af2 0xa615680db0376) (w 0x1f7a085c6d70cf5 0xf0c086810f0fd6 0x1c0a087c3b106b2 0x126400984e1021a)) (q (w 0x1c0a086c37f06f6 0x198c1d8810f07d6 0x1c4c40f81d5021a 0x81c10184f70f6e) (w 0x4360618751041a 0x4c02683ab0d2d 0x4342f8819b0206 0x83416c821b0baa))) (q (q (w 0xa435d87510406 0xa0c147874d03fa 0x57420386c1086a 0x1c4c40f81d50c0e) (w 0x153c2be82ad01b6 0x196c338863d0216 0x193c380861b07da 0xfbc249808a8053)) (q (w 0x1d32045c3c3077e 0x1c42086c64f1166 0x12434b410f839a 0x4c24981118baa) (w 0x1b84331837b09ae 0x40c057808b0762 0x66c43b854f127e 0x5741e3810f0be2)))) (q (q (q (w 0x1c4c40f81d50c0e 0xfb432d82ad01b6 0x83425e828f121a 0x186c3388029021a) (w 0x1c04327874d086a 0x41c043864f0e1e 0x186c44f81a48053 0x12e43f4408b8c7a)) (q (w 0x25341d584d70ba2 0x175402682310d2e 0x21dc2a787630206 0x754303815d0566) (w 0x22c35d81a501aa 0x186c31e82670be2 0xa5c492872e8117 0x20e0188082821b))) (q (q (w 0x10bc36582650115 0x21c083864f0052 0x207c49480ac8053 0xa404381070c9e) (w 0x61411889428117 0x1d8c08185d50082 0x152434b854f0806 0xd4c06c81bb0daa)) (q (w 0x15240db814c815b 0xde40eb81030a9e 0x43e06c83950736 0x253415b82f30dd9) (w 0x5b426a84d7094e 0xc2c4838548827b 0x1424161854f099a 0x175427d80470ec6)))))) (q (q (q (q (q (w 0x43c09e82310b52 0x36405686bb096e 0x17c40b6825b0cb6 0x434202863d04ce) (w 0x10bc3658265052e 0x75430380290116 0xa604381070c9e 0x21e14d82b9092d)) (q (w 0x7ac26a408b8e02 0x3341e140ad894e 0x34003800b05d6 0xcd2083c4ab119e) (w 0x13e4467410f8ed2 0x192a09ec84311fa 0x34066414d899e 0x66e0ca871a82bb))) (q (q (w 0x25f20d2c0290299 0x1c0ae41d78f92 0x1e4c1ac83a107fa 0xa7416e88ab0896) (w 0x1f24327415d8336 0xe1426a41d783ae 0x117447683c283b7 0x1f442d48926849b)) (q (w 0x233c1cb82618516 0x136c26e84f9049a 0x53428785070536 0x53601481d7093e) (w 0x1c6c084c109077d 0x1eda126c27307d2 0xac4398426b8822 0x64c0ab861b0baa)))) (q (q (q (w 0x64e1f4871b1276 0x2322145c80d0d2d 0xb0634b828f809a 0x75c42184dd0499) (w 0x22f20a6c14d034a 0x1c1c35841a58052 0x69434886690a56 0x75e0a680290d5a)) (q (w 0x248a126c70f10a5 0x11541e142f18312 0xcee39784dd1012 0x2bc4a482f10c31) (w 0xe5c25f84d70676 0x20443f485a901b2 0x13ac30285ed0cb2 0x96c13381d5049a))) (q (q (w 0x1cbc27c84fb1026 0x53414b850f094a 0x258c4c0424d83ae 0x266a178c1590566) (w 0x1aea1a4c2d70e0a 0xd221afc6d70ed6 0x135c19d80af05e2 0x1fa42d48397097e)) (q (w 0x181c08685f10cb6 0x96c27d824d0d96 0xa5c133870f0e5e 0x204c0ea802905ae) (w 0x602086c14d03ae 0x10740aa424d8a56 0x13ac35942f1811a 0x25bc2c7433b8a0a))))) (q (q (q (q (w 0xa4126833a8693 0x6dc3de433b821a 0x196a06dc0db04a6 0x110c1bf80db04be) (w 0x15f41cb84bf0dae 0x1b2c15881930cc6 0x13841d88283094a 0x225c37785cf0c36)) (q (w 0x30c1f4893b10c6 0x36e40987e90c7a 0x26a0c9c3ed04e1 0x664111804f0102) (w 0xef43f587211242 0x36c1384377874e 0x1ba4160438f8ce2 0xf2a1e7c40d01aa))) (q (q (w 0x175410d82d90a2a 0x111c3688581030e 0x40c1c6854f0aaa 0xfb602684811076) (w 0x16bc19c85130791 0xc3429e858d0da2 0xfb4067893d0d76 0xa0c1e7861b1242)) (q (w 0x5ac18480210ffe 0x1ad417782330ce2 0x862f8863d0d2e 0x1d1a184c3cf0c79) (w 0x186c48d893d092a 0x841d083050612 0x181c1df83c307ce 0x204c3f481e303aa)))) (q (q (q (w 0x36c0c986cb0be2 0xcec1c782330ce2 0xc260a681d7021a 0x85402087eb0135) (w 0x23241e28199070e 0xf9c455874105b2 0x16941e785830aae 0x103415880d50796)) (q (w 0x19c42f8816b0c36 0x8a19cc3970c0e 0x246c03a805f0482 0x1d0417881870042) (w 0xce449082c71246 0x64c36586070c7a 0x4341c7867101b6 0xa0c0f181d50156))) (q (q (w 0x141c25286630a16 0x1fa418483b109ba 0x5340eb88130676 0x22ac1bb87408043) (w 0x246c1a4402387ce 0x252c30d4075858e 0x32c2df81c300ea 0xe3c01080af017a)) (q (w 0x36c2f881930d96 0xcec33886070fd2 0x75c40981d5021a 0x1d7c2ca4021829a) (w 0xc34138833312de 0x80c24286bf00eb 0x12fc26a84d10402 0xf0c17788cf072e))))))) (q (q (q (q (q (q (w 0x215434d88630bea 0xbbc44540ab89ba 0x21343eb85530d7e 0x2ac0578247020a) (w 0x1fa40b58483009a 0x1c2c38685f50d36 0x114440985050c16 0xa5c27c849f0e0e)) (q (w 0x137442a88630e5a 0x5a403a40ab9086 0x80c24285cb0cda 0x135426882010446) (w 0xbbc4678397097e 0x2154332804d0786 0x137443185e10c5e 0x1074111819881b7))) (q (q (w 0x12fc3c9844309aa 0x1f5c33783bb072e 0x1fa406d82471312 0x14ac31785ff03de) (w 0x127c40981d50156 0x1cb414b84f909b6 0x8442184dd10c6 0x1aea055c1d7029a)) (q (w 0x80c23b848500ea 0x12fc26a84d10402 0xf0c17788cf072e 0x18f442a8697009a) (w 0x1d626e88630be2 0x1aec17784771115 0x21343eb84590aa6 0x1d405782470516)))) (q (q (q (w 0x1a5c3f4816b009a 0x18f433886070be2 0xa5c43188550156 0x1cb426d84dd09f2) (w 0x204c010849f1086 0x860a681d503ae 0x220a03ac7d11289 0x19140f240ab858a)) (q (w 0x136c27d81a9121a 0x1f4206dc48f093e 0x2432086c22d0c8a 0x1344269837d04ea) (w 0x19a429586b10976 0x4f406d87b3021a 0x1ab40d2849f091e 0x224a014c0210052))) (q (q (w 0x13ac2f6410d82d2 0x8413287c8829b 0x64c132897e8327 0xe8422141938042) (w 0x1405e88b6834b 0xec42e6811f823e 0x207c48a88e30353 0x204c3f481e303aa)) (q (w 0x12f442941c390a6 0x1fa410e81c31226 0x4220e1c7c91026 0xf9c0c184330762) (w 0x70e12681c28213 0x20e1c580830651 0x147c48b8199041a 0xd4c1a5841b122a))))) (q (q (q (q (w 0x204c3f484bf072e 0x135c245885303af 0xf1c3f4821d097e 0x7541348813072e) (w 0xa440cc41ef8f92 0x87411787350407 0xe141bf891300ba 0xf9c455874112be)) (q (w 0x7c47441ef83de 0x70c12681ee841b 0x9b40ea81a88387 0xfa425e886110ce) (w 0x17341ac898d04ee 0x1bcc33183b10822 0x198a0d4c81f0e02 0x24ec1ac8433034a))) (q (q (w 0x1fc409941ef87d2 0x10fc3a480af0786 0xec41ac83f10c0e 0x58406a83f3069e) (w 0x7bc2f8861b0866 0x196a126c401078e 0x214406780d912de 0x131c186820f0416)) (q (w 0x12cc23b848b0d76 0x13ec48684d509b2 0x248425283a10a0e 0x17c434b8401049a) (w 0x1aea126c3c703de 0xb0c185830d05ee 0x25a449885d50092 0x103406a83f30c0e)))) (q (q (q (w 0x129c153426d82c2 0xfdc283850b04ee 0x131a141c4f90762 0x7943a180ad0916) (w 0x143c28388d109f6 0xa0c33184a50742 0x5fc4548662815b 0x9b430d80ad11b6)) (q (w 0x1a5c338864f049a 0x6a40f785f10d96 0x407e40ad878e 0x67c2ea85630092) (w 0x1e401388290026 0x151c2ab855f027e 0x1aec18881a70b4a 0x5ac34481cd0916))) (q (q (w 0x606a82b10c0e 0x12e435d84791349 0x10f400084d70966 0x3541a78359087e) (w 0x19c435a861b0866 0x7bc2f886cb0d2e 0x7f40ea83c70352 0x2b440987e9043a)) (q (w 0x8401481930386 0x97432d40fd8802 0x1aec186885101b2 0x135423b848b0966) (w 0x248425283a1115a 0x17c434b840101fa 0x8741e381a903de 0x70c05688130fd2)))))) (q (q (q (q (q (w 0x3f601080290326 0x13e41d8811f07ed 0x269435d411f8cc6 0x135423b848b0966) (w 0x47c25283a1115a 0x1a5c30d840d01aa 0x1fa410e81e303aa 0x364087411f9026)) (q (w 0x175412e80490cb6 0x35a087c38d075a 0x6fc32d80d9055e 0x17541098049036e) (w 0x5060c381410286 0xc2c186857b0d75 0x1aec12081d88287 0x43c06b8479036e))) (q (q (w 0x196c0a180d9055e 0x132c2ea825d0092 0xf1c0a0844710d6 0x1fa410e81e30d2e) (w 0x25d42da410f9026 0x11e440085d501b2 0x97435d81870cb6 0x12cc26484b9088e)) (q (w 0xfdc283850b021e 0x1fa434b84f90762 0x754303816b1026 0xdb446b8070821f) (w 0x16cc2c9833305de 0x175418688010092 0x137425981870d76 0x135422384770916)))) (q (q (q (w 0x12941d088ad0a0e 0x3f408f810f0cc6 0x75440987e9043a 0x1b2c0f785f1015a) (w 0x1ad41e386970352 0x8401481c30ce2 0x16c04840ad8326 0x3340cc8009045e)) (q (w 0x4b41d3810911a2 0x2f401185be80b7 0x1dc02d87e910c6 0xec420883bf025a) (w 0x141c25286631242 0x1d044c789370e86 0xe9c455892d0926 0x70c1e380ad07ce))) (q (q (w 0x8e01080290326 0xa40c981c312fd 0xb840ff405b8042 0x20a409f802700fa) (w 0x151c2af85b10126 0x69c2d285a10332 0xac406a83110002 0x734200841d0c36)) (q (w 0x5ac1cb836f0696 0x11dc2f886710c0e 0x624586bb061a 0xd4c1a580890105) (w 0x1de3738102804f 0xbc4163865b01b2 0x5041c583290076 0x17540cc8049011a))))) (q (q (q (q (w 0x1b2c0008917004e 0x122c35d81d7061a 0x87425f816b09ae 0x1fa430385f103fa) (w 0x16c0ea881304d2 0x19c435a83c70d2e 0xe5c0c980210386 0x80a000c0290046)) (q (w 0x244c02e821d045e 0x1d044af838506fe 0x41f388ab125a 0x840c981c30046) (w 0x36c09e40018052 0x601080011086 0x861f481950895 0x1512011c2eb0779))) (q (q (w 0x110a013c1bb061a 0x28c06640298726 0xf9c1ce844280b7 0x21dc2a788c880bb) (w 0xc3403b407d809a 0x20e185814880ef 0x142c25284dd0419 0x2360ae80898a1e)) (q (w 0x24646781070cc1 0x2584056c00b05d5 0xef405d80c709ba 0x20a048c8cf0122) (w 0x6dc2a784730da2 0x20e06c80d70206 0x9a06bc8130fd1 0x12c0e9402788fa)))) (q (q (q (w 0xbfc46b40db8342 0x2740fa801281fb 0x41e11181e48027 0x42617e83eb0779) (w 0x43e3fe87db0271 0xcd419780110379 0x2b600380ac8023 0x47e1b1836108ad)) (q (w 0x195209ec60d0c5d 0x30437b414187ce 0x5761d887668287 0x64e1a380310679) (w 0x40a0cfc0ed04b1 0x165a0d3c0d502b2 0x71c0cf41a989d6 0x11b40f081e4833f))) (q (q (w 0x136c27e84ff042e 0xafc25a88450a36 0xebc1ee83d2837f 0x74e25b87d28387) (w 0xef20ebc8cf1185 0x1a620a1c3c50286 0x76635786b70c8e 0x78e22183a706b1)) (q (w 0xf740f7c4ed0c91 0x78c27c87330002 0x5cc0b085c683eb 0x183c0af85ca83fb) (w 0xf412c41ff83fa 0x84e27c88868407 0x93615a880f03c9 0xc9c126829b0e95)))))))) (q (q (q (q (q (q (q (w 0x29408e80a907b6 0x644054c2130012 0xed422983530312 0x47620781e307c6) (w 0x114c1da83530151 0x2a620781e307c6 0x84e042822712a1 0x23c1c486df04b1)) (q (w 0xf6c01b83270426 0x46c15e80f102a6 0xb7a08dc3b506a6 0x4642d484a7056a) (w 0x46c054829d10f6 0x111c0f183e308a6 0x1a82054c11d081e 0x46e324811989da))) (q (q (w 0xb74285411d8e5e 0x2a427c811c8427 0x1e6c17340a98002 0x234204882b0ede) (w 0xebc1ee88c306d6 0x412d811b0152 0xa620a8028811b 0xdac3ce84150121)) (q (w 0x46e35083af07ba 0x10540e183b70bc5 0xebc1ee836b0122 0x2440f7811a8123) (w 0x412d808d0152 0x2461c084d4811b 0x232054c04711bd 0xe84453408d84c6)))) (q (q (q (w 0x47617388c28237 0x141a0f1c40f03c5 0x149436441ef8fc6 0xc7c23642278002) (w 0x3ac173424d8982 0x8ac050426d81e6 0xf446e40a18756 0x233c1de403d91e6)) (q (w 0xa2e06488568507 0xa4617482eb07a5 0x229a14dc0a301ed 0x1922153c4270842) (w 0xde419342b18002 0xb8620b87b0857b 0x2232177c40f0889 0x103c44642f1882a))) (q (q (w 0x427485f285ef 0xc4606987628613 0x3420e9c31f03a5 0x14bc36640d1809a) (w 0xca64a787ee864f 0xcbe02685670efd 0x126a18fc31f0f29 0x13c1a043398766)) (q (w 0x6f219dc3ab063a 0x103c36941bd86ba 0xefc00f805b0693 0x193a1a9c3b507ba) (w 0xc4c003435d89d2 0xc0c1e243138ede 0x38c06f85e486df 0xdde10781e481bf))))) (q (q (q (q (w 0x3321bec31307ad 0xe5c08d437f8006 0x1114225840f0237 0xe1e0ac87ec870b) (w 0x136426b81f706ed 0xf741c2437784ea 0xe262748650870b 0xe220e8c42b03a1)) (q (w 0x1f444ac42b18562 0x1cfc1c243898442 0x128447f43858c96 0xf521c7c8cf0717) (w 0xf419242a7854e 0x128c47f439391e6 0x6140428012873b 0x15c4234013843e))) (q (q (w 0xede11888cc843f 0x12ec1ddc4270b75 0x74e24281d2879f 0x21b208dc11b0885) (w 0x194a06fc0df07c2 0x192c1c287c50a56 0xe161d783e101be 0x1944329881f054d)) (q (w 0xebc1c2852f0a52 0x37e32780df07c2 0xebc1de83030f91 0x241bf42a78c9e) (w 0xe16294864e86ff 0xf4e2078415114d 0xa9c1c2864b0236 0x192c06f812506a6)))) (q (q (q (w 0x7d432840df870a 0x37c2fd85230236 0xa9c1c2864b07a6 0xe9404e40df8c9e) (w 0x193c294864a8237 0x24ca06fc0df07ba 0x7ac4c541f589ee 0x19c1b641eb84ea)) (q (w 0x63c3924067860a 0xa9e18e87ac831f 0xd4e243844d1095 0x24140f283b90e89) (w 0x15021c2c86f042e 0x12841c243b984ae 0xa9c18085a70466 0xd4e1a98487089a))) (q (q (w 0x7143d2820f04b1 0x343e78324841f 0x11bc12c838101d6 0x9ec280800908e2) (w 0x113411983b309ce 0xe1405e83b8870b 0xe1622683b304fa 0x11340e2884b03c9)) (q (w 0x9143f943b9870a 0x8cc051820f03ca 0x922107c44d070a 0x251c0d7845903ee) (w 0x11341c283b9041e 0x13a42df420f8466 0x2a1dcc5a7070b 0x139c1d888cf0eaa)))))) (q (q (q (q (q (w 0xc9401d825904f6 0x212c0f2823308d6 0x9ee25b844d042e 0xee60e381b10771) (w 0xf4e22d877905cd 0x71c1e9849f0771 0x1134107827b08e2 0x71c1e9880b08ae)) (q (w 0x83c226827b08e2 0xba40d883d284f7 0x1134237846d038e 0xe141a943b9841e) (w 0xc0417e8457093e 0x11341dc827b054e 0x148c2df427b841e 0x2574236853b0b4e))) (q (q (w 0x6bc174834d06ae 0x139c10783d30362 0x1134119827b075e 0x83c19187ac841f) (w 0x1172107c44d04f6 0xed43a9427b835e 0x83e242820e854f 0x12ba174c4ff0931)) (q (w 0x5842fb4323835e 0xee6467845686a7 0x21f21e9c4f10d91 0xd420e3c1c70642) (w 0x18fa190c0b70182 0xbf41ce43d589d2 0xf5e05a88a0873b 0x26121f0c4171261)))) (q (q (q (w 0xf9c3904187830e 0xa61f1802887db 0xcea17bc3b505ed 0x7ac1bb433b8912) (w 0xba626d82e886ef 0x3421f9c17b0ec1 0x32408740d188fa 0xfde1d38806821f)) (q (w 0x9aa1c5c2fb0715 0x11fc31f426b89fa 0x1a4c33a43f98d6e 0x100e422880687fb) (w 0x102634c84830c7d 0x1112205c4171119 0xeb43f244338832 0x114e20a8774887b))) (q (q (w 0xcca22ac0010c7d 0x24120dec335037a 0x1f2199c4fd0716 0xc1c3cb407d855a) (w 0x1bec0d888ca88b3 0x11ae17e83390b4e 0x1942236c3b110a9 0xc4235846f89da)) (q (w 0x1d5c36483e70c8e 0x17bc477446b8d92 0x11ac0f382fd08da 0x20f43fb41e787ce) (w 0x101420386cd0c3a 0x119431284b30802 0x18fc13287f6880f 0x13b432884070376))))) (q (q (q (q (w 0xa3409c44078d5e 0x28603480a088d7 0x1472028c05700a1 0x1b8a02bc4fd084a) (w 0x2f43144471807a 0x1542d381b30766 0xbf419d839d130e 0x11ec35e840907f2)) (q (w 0x1f9c42444738c7e 0x74314447985fa 0xec423c81b308ff 0x11cc1a08315120a) (w 0xbf41ce838b0676 0x1af41fc8477130e 0x18fc20483ab08f6 0xec400e83c08677))) (q (q (w 0xe5418e89050b4e 0xdd402883470686 0xe2c17e898707d6 0xec423f8986803b) (w 0x1461c58395120a 0x167c36683330a35 0x7a4041854f0556 0x1440d9820f0cba)) (q (w 0xe5426486af02ea 0x23fc1ce8987074e 0xcec2eb804705fa 0x11ec35e801d0be6) (w 0x11dc1fc84090c7e 0x9fc3be823a80a3 0x217430e8005084a 0x11e41d886cf0366)))) (q (q (q (w 0x12d419989050616 0x1134438803d11e6 0x11c1c5839d130e 0x742f9833b0bae) (w 0x102431f847b0d7a 0x7a2002c47707f2 0xec442e423b932a 0x79448282390a02)) (q (w 0xe74226821710de 0x8ec36642178716 0x17cc19d85d7000a 0x1af410b865d003a) (w 0xfe4204863f08f6 0x1844482400588ee 0x14357846d07ce 0x11dc17e838b00a2))) (q (q (w 0x11ec35e840907f2 0x85c19440058c7e 0x14618c844d0e3e 0xfe400286a308ee) (w 0x102431f847b0d7a 0x15242b281ce800b 0xe540db83410082 0x14a435742398bce)) (q (w 0x36411c890508da 0x741c581a10be6 0x144351898705fa 0x23cc36682170cba) (w 0x11ba00ec0050c7e 0xc741c5890508f2 0x218a00ec01d062a 0xdbc3ab40518762))))))) (q (q (q (q (q (q (w 0x85e36483e90186 0x24141f4878f0d25 0x99c3398051042e 0x62c3c942178d92) (w 0x85e10b86ae8473 0x99c33985350d91 0xc0c1914217842e 0x15c26d8839120a)) (q (w 0x187438b88050156 0xbd43bd423b8d9a 0x1a6411d82f581a6 0x18fc1e380431202) (w 0xc141e243158d9a 0x41e11581068633 0x8ae06a86e71191 0x193a18ec0690f01))) (q (q (w 0x12140df42b18562 0x7943ad8542837f 0xcce275864c8653 0x27206fc0df0561) (w 0x7e43dd409d80d6 0x37c1ae833283f3 0xe0c47540df8c9e 0xa0628082808563)) (q (w 0x37a199c41b0b6d 0x1c1c412433b89da 0xd7620d8916868f 0xf42c587b91345) (w 0xe0e25a884511e6 0xcea144c28901bd 0x1cb4412438b84b6 0xe7627680df052e)))) (q (q (q (w 0xf061d384890805 0x37a1fcc39d1181 0xd1c351426584ca 0x199c29585310d4a) (w 0xa5c06f434787f2 0x1d5a1fcc4ed052f 0x2f440b44038002 0x11b612d865c8813)) (q (w 0x1a6435786230c39 0x3fc026816d02b2 0x10643d8446f8202 0x76243801c88e7) (w 0xbc617b82f10015 0x1b3423cc90104a1 0x153c29486d708f7 0x8ea237c46f08ff))) (q (q (w 0x11bc069823b8a52 0x10c05780c90c12 0x85c2f983c70d5e 0x121e11d86ae88df) (w 0x226c0db88dd0d99 0x1d5c36b86d104a2 0x9c3bd86bd0a9e 0x364203449581b2)) (q (w 0x125e00e8756880f 0x1d5c36b82b308f5 0x34c054854f0db6 0x5f40c6861d0bae) (w 0x11fe23f87628933 0x36406984870d45 0x17cc23f82170be6 0x175c3ab86af042e))))) (q (q (q (q (w 0x11fc11882de88ff 0x11b430484991006 0x11fe31f82170be6 0x121e22684851095) (w 0x10434c80a10bad 0x1b6c081877b0622 0xb1430e80d302c6 0x126429486cd0572)) (q (w 0xaac10b85f30c12 0x18fc23686af08fe 0x187405485d68143 0xc4615c82c500d2) (w 0x1eac35e8487056d 0x168c18880270796 0x93c17185790d32 0x4e415586db0eae))) (q (q (w 0x1a8c06c81910192 0x93e10b85f30516 0x175a08ac1150b51 0x45430e80a90462) (w 0xb8e0c8813505be 0x1a8c06c80c90db6 0x93c10b85f30516 0x11b440186090142)) (q (w 0x11ec3ab43118c7e 0x45436b861d0566 0xc4417182df0a9e 0x1a8c09a80d9049e) (w 0x324050828b0322 0x17cc31f88030c12 0x1192050c46d042e 0x1c942eb41158376)))) (q (q (q (w 0x93e02680470d32 0x100420b86a30dd6 0x564069821905c7 0x10402681d88433) (w 0x103429486eb09d6 0xbba0ecc6cd01a6 0x18c41de42ef87ba 0xc443d489048623)) (q (w 0x11961d783dd05de 0x11ee1e387dd0085 0xcde1d78217066d 0xbbc188831f1209) (w 0xc52188c3af07ba 0x1a643bd86db0566 0xc443578043003a 0x18740ac80d3078e))) (q (q (w 0x11b405082170be6 0x125c34c43118c7e 0x126631f847f892a 0xb8c16f879f0a3d) (w 0x76424c86af0432 0x56406983110d46 0x28410b85f30c3a 0x101a10cc63f08da)) (q (w 0x1a8c013869903ce 0x11ec237840883cf 0x1abc17a83118d32 0x1af40dd81e708ca) (w 0x17cc30e81590432 0x11b400280a1042e 0x2bc23d42198c7e 0x1b6c3bd80ff0d32)))))) (q (q (q (q (q (w 0x1aba17ac2170be6 0x187406982f508ca 0x1122203c2170be6 0xb8c34c83a907ce) (w 0x2a4357804d0bae 0x1af436d8499034e 0x101c35181e703b2 0x34c0ac82190556)) (q (w 0x85c2f9863f0c3a 0x2a6050846d000a 0xaac36d824f0205 0x7b413d415981b2) (w 0x15c26082e9119e 0x1454366851f0a3a 0x52422681b70616 0x1d5c36b86d104a2))) (q (q (w 0x40c200854f0db6 0x125c34c804d0dd6 0x1a8c06c80a902b2 0x11b400281e70d7a) (w 0x52631f82170be6 0x1af4482838f0dc5 0x56610b85f303ce 0x175c054841d0731)) (q (w 0x17cc050814902d2 0x104c43541ed842e 0x1405481ed02b2 0x5a42eb863f08da) (w 0x85c2f980a10292 0x1abc0b6847e8293 0x1a8c0f386bd0292 0x1410b85f30c7e)))) (q (q (q (w 0x10a0a4c0a108da 0x17cc1e386af0c4e 0x1b5c23c4159842e 0xac20f6c77b0a9e) (w 0x33c0a983db0b16 0x1b34162880503da 0x10c0ac86990a52 0x85c2f986af02da)) (q (w 0x8661d783c70276 0x3bc2d3840908b1 0x8643ab847301d2 0x11b431f80a90292) (w 0x105c19b40a98142 0x43436d82b30d9a 0x62437e86270d32 0x92c16b843507ba))) (q (q (w 0xc52074c2170be6 0x3a435781590a52 0xb6c0ab82170be6 0x11b405080a90eae) (w 0x7b418840a18c7e 0x187417a82b30d9a 0x175c0cb81850d5e 0x55c10b85f30142)) (q (w 0x11b4054875705b6 0x8ec37e40a18c7e 0x17cc16b80a101a6 0x2a43ab82db042e) (w 0xe0c0ec40a188da 0x1a6424a86af0dfa 0x1a8c0f386bd003a 0x55c16d87570142))))) (q (q (q (q (w 0x11b416b80050152 0x1b2410b85f30c7e 0x5440958820800b 0x27a00ec08502f6) (w 0x109c0dc40a1875a 0x3a6071876c8153 0x36412886d903d1 0x5260af80fa8257)) (q (w 0xcf20acc4130e9d 0x96c06f415f862e 0x616236833a82f7 0x3ac3cd83490625) (w 0xf9c39341b987c6 0x79e274869883b3 0xe720f6c2170be5 0x434e42198002))) (q (q (w 0x93e000869e8477 0x37a128c4250f81 0x58c3bd425b8086 0x92213dc6990c3a) (w 0x1a11bc237017a 0x130443942b18632 0x214169815085c7 0x4c403487ae82a3)) (q (w 0x10c31d413182a2 0x13041dd40438d4e 0x9f613e828085a7 0x162a140c0d304f5) (w 0x5ac2e242e9858a 0xc46207858685eb 0x37a189c107107d 0x9e42814295852a)))) (q (q (w 0x190404583d484f3 0x10b44c143158c7a 0x18dc2918454866f 0xf5219dc63d062a) (w 0x1d020a0c63d0282 0xa419d81410622 0xa6403940298676 0xd3c0be87891282)) (w 0x283 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(2,1135013221117526140),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(8,812186592599971416576866459718),(9,515044718680813029445344657553),(10,1491011),(14,549708248595942827329437540497),(15,14497235077),(16,123709018349721),(17,972885281450541188),(19,3800421132487614603289),(20,1013420430030340136),(21,129659876868988179732037639),(30,140203236565127),(33,68917036674622783079759897),(34,16912416869),(40,123709756448921),(43,140202430939295),(45,6641530511650326749316),(46,123709957972169),(47,900812294652559497),(48,14496997523),(51,1062963875027230853),(58,16980123822),(59,31133049917325893372657672),(62,26296830094017161244958745),(65,4827787959666002072814074915397640),(67,140204712665277),(68,1139536064547455164),(69,17114833089),(70,139103321989303),(71,113260906021007),(72,1062963875161890992),(78,62871706577752443885592718),(80,8301827554674377605256),(84,1148540514956050552),(85,140201625657503),(86,981900731069595794),(93,14496800915),(95,14429692057),(99,125908578181253),(104,89464311009554755215458329),(107,16980025518),(109,89466598545441380863647761),(111,1474612),(116,8523368657784918974599),(126,115462211281029),(131,12483698833),(132,125908175888537),(133,1860034479222349855),(134,10330505459994743455761),(135,68916151262439593802465437),(136,900799098364567561),(138,4058752127205888040982),(140,14362001461),(141,7563957791725995540620),(142,1013428123457339524),(143,1044961022799651021),(145,1004404982089474194),(149,29319661106844104992694289),(152,42373645526096368687957773918254825617),(158,8301791526421677801502),(160,66195809783272061550067844),(161,70126147119319534840119449),(162,8227964015537009361036),(164,84625951183758698876117000),(166,125354527105048),(168,77077212143019243320066193),(172,9224385467181551575197),(174,140202430685341),(175,70125667467950870096281735),(178,5608458752490387791896),(179,711652310518341665),(189,12953509940),(192,125357211459648),(194,1135013217291935798),(195,8301967182756440096913),(199,123708548292753),(201,8560262142083443753095),(205,139103321989273),(206,6004316231099598000573751083728900),(207,8523251546600273862791),(210,123709958062285),(211,10330568511489306730504),(212,1026900988382969977),(220,8302003219252859297939),(222,812186592599971412728172576772),(223,1148544913941995703),(225,123709958054086),(227,9408879933364500881543),(232,1148536115432775837),(233,127008962699471),(234,16980025501),(235,1031448024357462222),(236,123708817088660),(237,1062972121566273712),(240,8781695134059420057773),(241,1139534415481471191),(242,12483674284),(243,138551887863880),(244,84628386433217748785111057),(245,12819341489),(246,138550612819992),(247,9335115469570778382486),(250,17114833118),(252,130302598029444),(254,711647910324084761),(255,864777999537676313),(257,7342659925882862485639),(262,1026939476390805704),(263,127008962437301),(265,139104999710881),(267,138550613057660),(268,139102583791737),(271,950370032562618505),(275,69827042222167),(277,3210048756535586398216),(283,103366241058963),(284,1013428677306982553),(285,139103255052384),(294,9408884439714182652111),(295,139103523487844),(296,77077101530108795473338518),(301,8412152194057900466201),(304,9335115465172194959549),(306,12953395252),(309,140203236532443),(310,968382234062151812),(311,100066833662005),(316,1144052860663316669),(317,5679698671254388260722213331869718),(318,68312389427991221124948146),(319,1148548761762881695),(320,46528091514915948631836379312331939865),(321,1031444175932506318),(324,106115557081140),(325,123709488013469),(326,103915996954781),(327,84628017435291377369079833),(328,8191327264453851922564),(330,106115556941876),(331,139101174472756),(333,7895918115861831000198),(338,1842008532686258180),(339,1139534965237276850),(340,1135011022027219100),(344,981903479848206469),(346,106115691372716),(347,106115691282591),(348,140200686117036),(349,8264965591174996852832),(350,1035942826683719814),(352,693306872718404111996998115353),(353,28412966809682178847457288),(355,105015642783903),(357,140200551743647),(361,1148557008704299215),(362,77078356052838589796892830),(368,140202833797270),(369,1148544913673674942),(370,125907571744921),(371,108311694327940),(372,1148544913472233631),(373,116008275722372),(374,124809201172684),(375,123709756727456),(376,8302007728900404772999),(377,869299194304913553),(378,702640711069343769),(379,1013430327178879111),(384,8560320698774204096645),(388,83571004596248),(393,7674683292164526555269),(394,106114147401768),(396,118761014329477),(398,7674624745370176069774),(399,8523409190731657134287),(400,113809722351750),(401,8449626711987857039533),(402,963883583378350214),(403,1144052852273913953),(404,9408857406568660320428),(405,1035945575865442438),(407,250085952787394322802864758806),(408,139103590383803),(409,1148541614534811808),(411,77076658808251026444042385),(412,118760410620051),(415,68010047252095123510665352),(418,1148557008301383839),(419,14362288214),(420,1013430327178879126),(422,112709740839044),(424,113809252466820),(425,5829873724570430832665),(426,9408974512256620175567),(427,120406322233476),(428,139102919524552),(430,140202833731744),(431,1022607990111849779350733053977),(437,15101255813),(439,125908578574484),(440,1612345848116158543),(442,125907571515539),(443,127557309030589),(446,65894427130826514845212822),(447,810733705035423879),(450,80273342496893),(451,10330424396301230874632),(452,139103590424753),(453,12953510009),(455,1040457422635385037),(456,262472305868950137102397882384),(457,9408879935014238273736),(460,1013431975841890449),(475,869299194304897169),(476,8707908163813708087502),(480,1148544913673625793),(484,1540287703718486089),(487,140204712845519),(489,16912416821),(491,10330415388002196004872),(492,8302021240249378193558),(496,1148541614467293329),(502,123709152665801),(505,67102135271649454511538321),(507,9408884439714115428528),(508,139101174472825),(510,1144052856703139961),(513,15301812311),(516,1135006621899997308),(517,9408852906269715611783),(529,1004420928095117432),(532,9408911461862038290630),(535,17047224417),(537,1013428677843878047),(539,140202632118431),(540,2109531549725444853037173026586632),(542,8301823051074750234764),(551,15436906723),(553,123709555400911),(563,981897982155882520),(564,1076488417469587590),(565,6678505068989487677580),(568,9408974511700622409849),(579,127008962420909),(598,1044962122311000230),(600,77078319204407881947021516),(611,1144045712428351662),(667,1751936540138848260),(668,11437553313091718209561),(671,5172583969358076896419974768468118),(673,1126024165750956215),(675,3547447),(677,3383583),(682,3514649),(683,3547417),(684,3416349),(686,3252549),(692,3481897),(694,3547433),(695,9408852906269245431961),(696,3416373),(698,257506036793998641153001570312),(703,1044961022799585444),(706,8523409190730717003911),(707,981897982156013608),(709,140203236507838),(712,3481929),(716,14610298737421724516418),(717,864771401797632064),(718,71937838568131166416920721),(723,1134987379439861884),(724,12953534641),(725,1143994578694602878),(727,3383655),(732,963850593599782998),(734,684627416702812184),(735,80273342496888),(736,1008886589873487968),(742,1148541614736162970),(751,7121127828872801714200),(766,440756830163169145189180882972),(777,711649014467035166),(784,119305065381912),(788,125908175888532),(793,1031443075883933832),(817,119860593524856),(823,981897982156210240),(827,139102718140621),(828,1148545462221480112),(829,1396163717603188767),(830,1049465172316979241),(831,188570405363734),(832,1148545462288638128),(833,1071984270032773325),(834,569519521424225367597751271558),(835,14429888665),(837,16980222140),(838,8301958157414907936913),(839,1148541615004549255),(841,139654889152577),(842,1035937873579024425),(853,1008926177124515936),(865,140202833338513),(866,1148555359033942175),(867,1148557006153965749),(872,3383639),(875,3383607),(876,2547993),(877,154485544902678),(878,1013428127551529110),(881,138553766936697),(882,65892360838755939798630540),(883,154487222747158),(884,154487692648470),(885,3468379716618840883208),(887,139104060375188),(889,17114833069),(890,56826191963905616159858828),(891,70126147096801536703266948),(893,972892981723308165),(894,9297884160865784561694),(895,119305065267224),(898,725145517147291678),(899,17114833125),(905,140204712566957),(906,1148544913472061599),(907,76171550976138523995766814),(908,1148555358362935455),(910,8707894651363880632489),(913,140204712763580),(916,16845930644),(917,7564011842069356322970),(918,16980418748),(923,105015844151461),(924,972890232944042131),(925,5608377720133963186200),(926,140200551833772),(928,15101313225),(934,139100905971886),(936,140204712976574),(939,16913301625),(940,130857454665901),(941,140204578291884),(942,1071984268556165296),(945,10330613552982870114321),(946,1017933926738911410),(952,56829324605287432133439569433671221335),(953,1261089811427696662),(955,140204713033918),(956,1044961022799282309),(961,1148544913673478303),(962,14094467093),(963,118761685811348),(965,122060287959190),(966,130857454641328),(967,140202833805519),(968,963857191877664901),(969,123709555335328),(972,1013430327178879174),(977,8560302678878136598664),(979,1013428677173125280),(980,1013428677844263072),(983,9408654724793481027741),(986,9408911461310067622054),(987,140204511650014),(991,140204712779966),(993,4624854909797813294788254985568404),(995,6936718953624775065733),(997,140203706032305),(998,140202632208556),(1002,1130533264211607716),(1004,1148541615004549240),(1008,140204712902846),(1011,109413554888838),(1018,118761350144157),(1019,138551350992993),(1020,2941209),(1021,968361341193584760),(1022,68916520251368112685056157),(1026,9298163434072474353694),(1027,1148545463832150192),(1031,8523251546600273993878),(1034,1148555359436914878),(1036,1396146123605008409),(1037,9408663734191356371094),(1038,7637744768021773295756),(1039,17114833101),(1040,7674633752569565028492),(1042,125358687854678),(1043,15301845112),(1045,7969961829224622252167),(1046,123708548587677),(1047,1067478469435760772),(1048,1148557008100057269),(1049,122060220711062),(1050,9408654726441876037777),(1051,227053312335894),(1052,140202632290476),(1056,981886983952621719),(1057,16980590821),(1058,140203236270257),(1060,14698446996),(1063,118761685827734),(1065,139653278580857),(1067,15101255828),(1068,1035925232349929606),(1069,1044961022799708293),(1077,123709957603473),(1082,140202833731774),(1084,140204712648887),(1087,140204712960188),(1088,1148548761964232863),(1089,140201625632927),(1092,972895731106570390),(1094,999917878962176135),(1095,123709555318944),(1096,1139541011276013700),(1098,8560262141533687939208),(1100,8301904127413720400020),(1106,123709554892945),(1108,123709957972128),(1110,1139538264174731440),(1111,1013431976445812881),(1114,81373659447428),(1116,125359358943328),(1117,1540300897387798553),(1118,15302656096),(1119,138553498476640),(1121,15101255876),(1122,8264843959344669401113),(1123,15235317908),(1124,10330568530181138620424),(1127,125908712800453),(1128,864795044384989340),(1129,9408965508355497320620),(1130,13490135173),(1132,1022421581635739802),(1134,140203236565158),(1136,1860034478551121945),(1139,11364333886018043682836),(1144,138551351042169),(1145,140203236565190),(1146,1139536613296603300),(1148,1035923583082487951),(1149,140204511649982),(1152,77078319190838247581622311),(1153,123709957595281),(1154,1135026966690889852),(1156,77078356052838589461323934),(1157,59243416400319521383055493),(1160,6678405983748827086872),(1164,869299194305134752),(1165,824246153117728888),(1166,1013429776952729720),(1167,9408970011955795984558),(1168,1013432525396369528),(1173,227061969379350),(1175,8781695123062088728678),(1176,123709957578897),(1178,5866771765802279403640),(1180,8302007725598514077816),(1182,8523220018653901873302),(1183,10330568530181138620436),(1184,8080394567646874599564),(1193,711634717660880919),(1197,1148557005482746028),(1201,1265559328208117785),(1202,1148557007630278815),(1203,154485075001366),(1206,10330505479785952739345),(1207,1130507972356915350),(1208,702645111263600673),(1209,5679649156072255238051612384763926),(1211,65894058146376852752597022),(1213,6752310066280509202582),(1214,15301804085),(1219,127008962584740),(1225,1026935627428962436),(1227,10330505479785952755729),(1228,62870046294216368882516103),(1231,14698610884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733471,get4 s2733471 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733471 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e1f582fd0285 0x37a0bec48907ed 0x32406f428b8516 0x1ea444785868533) (w 0x66c291863e8623 0x161a19dc63d062a 0x78c20b83cf034a 0x14c4295863f0c82)) (q (w 0x1b6c086433d8c7a 0x17241c1c0d30566 0x6440cb813d0bf2 0xa431683110c6a) (w 0x177431f808d03c6 0x18bc18a833b0a46 0xa61ee863d067a 0x148c09ec3150c5d))) (q (q (w 0xa431b43118a62 0x18f4188863f0002 0x14d4294813c8053 0xa631e80290c72) (w 0x11aa09ec42b086d 0x30418c40c98192 0xb4402b40c187d2 0x99e13380de8623)) (q (w 0x37a14fc29f01bd 0xa4c06f41ad835a 0x30e06180de8527 0x37a124c24901bd) (w 0x8f406643158dea 0x31606280de819b 0x37a05cc0b901bd 0x90c06f40bd817a)))) (q (q (q (w 0x32e06580de8487 0x37a122c24501bd 0x97406f426984d2 0x97e12f80de84bb) (w 0x37a119c23301bd 0x6ac06f4235846a 0x6be0d780de8357 0x9ca0d8c1b101bd)) (q (w 0x8f40d94273847a 0x90612080de8367 0x37a123c24701bd 0xa8406f42a38546) (w 0xa3614680de8543 0xaa218cc74d01bd 0x1fd406f42a9847a 0xcf641880de8677))) (q (q (w 0x37a1cec71301bd 0x1ff406f43a992ca 0x18603080de8777 0x37a1eac6fb01bd) (w 0x1b1c06f43f78f86 0xb9617280de880f 0x37a212c89901bd 0x8f437b442b8d0e)) (q (w 0x10de41a80de885b 0x37a0eac1d501bd 0x8f446844558fce 0x119648480de88b3) (w 0x37a235c91101bd 0xc0406f446d8f5e 0x43e08780de8603 0x16a06bc0d701bd))))) (q (q (q (q (w 0xce406f405b847a 0x83e10780de8673 0xdfa191c32301bd 0x14406f437f847a) (w 0x85e10b80de80a3 0x37a0f6c1ed01bd 0x3f406f4237846e 0x102620480de81fb)) (q (w 0x37a002c00501bd 0x4c406f446f890e 0x10e02180de8263 0x37a0a1c23d0285) (w 0x1241eb40c98192 0x13641b0845e81bf 0x1c4bb423d8942 0x4c14443d78016))) (q (q (w 0x28c44682908027 0x105c1d7836b077e 0x11ce1ee829185c2 0x4c609881510519) (w 0x6e40a8c3af07d9 0xebc1f1801e8373 0xf8c1d7882b023a 0xd241be401f8372)) (q (w 0x4761f182f101ea 0xf8c36e83d90015 0xebc08e41b98636 0x3200fc151003e) (w 0xf8c05186dd0692 0x10643a0411d82a2 0x6e200fc11d003e 0x2dc1de82e701c6)))) (q (q (q (w 0x5441d783e311aa 0xebc1f183bf003e 0x38e0bf88a8803f 0x47627e84210a31) (w 0x143c1b588911185 0xd244674151803e 0xebc1ee88c31112 0xbc6107825a8373)) (q (w 0xbec250848d08ad 0x1ddc0f584d285f7 0xd2627682668637 0x1a821bec4ed04c9) (w 0x209435043d9868e 0x87c1f5863287c7 0x12340a143ed86ea 0xd8c1bc80ac8287))) (q (q (w 0xbf4248871d0686 0x87c1d884e107d6 0xb940a183ed06ea 0x23c41fe41098212) (w 0xecc42d80cc8287 0xbf41de83c509c2 0x2a066c48d0212 0xbac17d8053112a)) (q (w 0x2ec27083b1085a 0x123417e83bd018e 0xe540af40bb819a 0xce401140c78016) (w 0x64a011c2fd0176 0xf52063c0c7073e 0x8a066c30109c2 0x2ec06682fd018e)))))) (q (q (q (q (q (w 0x13a432e4023891a 0x1abc29186b08177 0x31c2948326818f 0xbf44cf8022818f) (w 0x14bc00287f68047 0x13a42eb400589da 0x57e0008346819b 0x1601183df000a)) (q (w 0x14d4000837d0ce5 0xf7c2748005068e 0xec405640058046 0x8ec45f41938766) (w 0xf9c00283df043f 0xb412c40058046 0x80a172c341005e 0x6bc22f42038076))) (q (q (w 0x13a435e43018946 0x3fc05788c6864f 0x13a433940ff82c6 0xb9610182e48673) (w 0x1b2c1a1c5270ce1 0xc04172873d056a 0x15fc271800505fa 0x153c07f42e5891a)) (q (w 0x1b2c165861b0216 0x1b2a07fc0d90a4e 0x19c415c810b844e 0xc041f386ad01fe) (w 0x1a8432d82fd091a 0x8c00286ff07be 0x6340fc40ff865a 0xd0401b809b013e)))) (q (q (q (w 0x4ac2ea8231009e 0x1bfc132863d0376 0x1a841f386ad065a 0x123417e845f07be) (w 0x196c00189870d76 0x19c2001c0050046 0xb94001809f8a66 0x8c00283e70d5a)) (q (w 0x16fc05e88c68007 0xbf4002800301fa 0xe246857f09c2 0x1a8407f851b0215) (w 0x117c26484db07be 0xc1f380050d5a 0x8c17e848d0afe 0x42c39e851a81fb))) (q (q (w 0x136c00184c901fa 0xf9c356857f08be 0x8c1ef80050d42 0xe17e848d0602) (w 0x1407ec5330d59 0x19c207fc02307ce 0x1407f810b82f6 0x1b2c15c809e8257)) (q (w 0x20e4365418d8a4a 0x12341808401080a 0x1ab41ef86a105fa 0xb2e011800507ce) (w 0x26a172c55712e5 0x19e4195803703f2 0x8c41a0880709b2 0x7a408185d50082))))) (q (q (q (q (w 0x1aea020c6a101b2 0x23840db81bb11ba 0x89c36580410a9e 0x1a84246812502da) (w 0x169418b82e48083 0xbec1e585bf015a 0x18a446388490766 0x104303829901b2)) (q (w 0x3fc33882cb0362 0x4ac32d82fd091a 0x1a8400181ab0c7a 0x1bfc1f386ad07be) (w 0x2b60118005065a 0x7a60db81bb125d 0x2b40ba83b70ba9 0x19c40208607052a))) (q (q (w 0x63437f81b101fe 0x196c00181ab0c7a 0xbf424683010256 0x141f386ad07be) (w 0x27a020c32d0046 0x5d41c6843b0596 0x17543b185570b5a 0x6ac31e80410756)) (q (w 0x4ac32d80d90006 0xf9c35683df0d42 0x8c19680050dfe 0x18a414c86068007) (w 0xe540c9800307fe 0x143568041073e 0x1432001c02307ce 0x136c2708629048e)))) (q (q (q (w 0x1b2424f88f508ae 0x1424682fd0006 0x4364400389e2 0x1435080030083) (w 0x922001c02307be 0x19440e4005835a 0xa5c3964023886e 0x1940628138815b)) (q (w 0x4ae00083d881ff 0x43504175803e 0x4660008118831b 0x6b63c982dd0e59) (w 0x6b410684dd0425 0x6b63c9834b02ea 0x4660d683dd0231 0x7ba0d6c40f0cc5))) (q (q (w 0x129445684d508d2 0x198c1bf805b0cee 0x78c1df829d0442 0xebc1ee815100ea) (w 0x66c08c817506d6 0x4aa08cc4ed031a 0x46608c829702a2 0x16641c8855d0021)) (q (w 0x178429585f48023 0x66e1bd81da82eb 0x213a0edc4e90be1 0x8b401440318062) (w 0x6ae0d5802883df 0x12d41c988450eb9 0x1eda0fcc48511e6 0x84e213824d09b6))))))) (q (q (q (q (q (q (w 0x54c0a7807f1269 0x214100811a80ff 0x119c08dc06b0192 0x8cc12c8251066e) (w 0xfbc158414f85a2 0x167404b84c500aa 0x25e042815d00ca 0xc1402a82411215)) (q (w 0xac423383ef0272 0x16f40ae802300ca 0x3c407680e708d6 0x59c2e18971029e) (w 0x10d40b8817904be 0x76c0f6405582ae 0x15602a85eb068a 0x234a04ec3a30139))) (q (q (w 0x1a3c0ee820507ea 0xe8c06481330dca 0x25614c8009012a 0x264035868f1261) (w 0xb404ac0a1012a 0x76c39d40338066 0x176c0ad85110133 0x1a409c405580aa)) (q (w 0x97c02a40a1853e 0x97404288f880ab 0x17f420f82d102a6 0x8cc12582f50bee) (w 0x5ac0b0851102ae 0x2741eb413380aa 0x82c28f84110836 0x72c42c82cf0412)))) (q (q (q (w 0x32204ec2330a7e 0x1cf403482cf02ae 0x27412c80c983fa 0x4cc29f81fd02ae) (w 0x27602a81610466 0x1a409b81231261 0x14fc39e82c9053e 0x252091c0090466)) (q (w 0x48c12c802f006a 0x8cc29f81fd013a 0x974099805502ae 0xcdc08d86aa806b) (w 0x185c168881b04a2 0x8cc01a86030ba6 0x5840bb817302ae 0x25a01ac05502d6))) (q (q (w 0x1204ac0c5086e 0x95c04a846d051a 0x3c415d80c50466 0x25630185d30c2e) (w 0x1a007c6c3001d 0x107c43a80e300ae 0xb4407680e7001e 0x5840b58035012a)) (q (w 0x15407c817302ee 0x106c1cc400f82ae 0x29c34685cd07ae 0x1e44309829b014a) (w 0x3c0fe83e10066 0x5840b58035012a 0x15407c817302ee 0x1b0c2fb400f82ae))))) (q (q (q (q (w 0xd404a800f05ea 0x5cc0bb816102d6 0x3e0ab805501f2 0x1cac34740338f06) (w 0xb2428c829f1082 0x11d43da84db0e7a 0x97c07b80390076 0x3c0ab84b504d6)) (q (w 0x5942ed40358066 0x106c006868d03fe 0xa34261851f0822 0x29412e825507ee) (w 0x8cc01a80a301ba 0x3c107815705ae 0x56c2ed40358066 0xd4c2ec403982d6))) (q (q (w 0xd412f803b8072 0x130c28f40358066 0x26202ac0ff051a 0x39401c851102c2) (w 0x15201cc033006a 0x7f406280a10e7a 0xec01c85db0c26 0x39420b80eb01e6)) (q (w 0x3c0ab8033006a 0x185c0b085ea8067 0xe94355403582ce 0x13fc0a380230626) (w 0x5740a288150262 0x174c15d8065018a 0xb440ab817302ee 0x8e0078033006a)))) (q (q (q (w 0x83c011814d0be1 0x17aa011c25f001e 0x97c01cc971118a 0xe2011c0330046) (w 0xce007803b0f06 0x43c064880f0519 0x83c11981fd031e 0x3c011878304ba)) (q (w 0x494288809902ae 0x142de40558066 0x5e42e18069062a 0x55c09285eb08d6) (w 0x256146803508da 0xc542e080c50009 0x5cc0bb85d300d2 0x24f4236828d012a))) (q (q (w 0x15401a82d1033e 0x8c0ab82330066 0x17a2002c25f001e 0xbc4cc400f8612) (w 0x214032843c8047 0x186c0b085f0805f 0x181c0b585f08067 0x196000860080ab)) (q (w 0x25612f84e900a9 0x19404bc4191205 0x5ac17a80950c12 0x3a032c25f0072) (w 0x170c01c8055012e 0x19412f85d902de 0xb5c0028174801f 0x3a01cc25f0be2)))))) (q (q (q (q (q (w 0xa7c07f406583aa 0x16fa03fc07f07e6 0x208414680ff0046 0x96403f892100d6) (w 0x4da011c3ad0466 0xa34034831d0296 0x1fe1d682cd058e 0x1fc07f891b0045)) (q (w 0x10f403589208047 0xeb4146801d010a 0x44c05c8134812b 0x1fc04a8023012f) (w 0xa6409a40238baa 0x3b40c3800a80ff 0xa6409c806b116a 0x25c07f807f022e))) (q (q (w 0x1a414c813880ff 0x139a034c07f058e 0xbb413c800d05d6 0x1074209806b0016) (w 0x74042843d005e 0x8cc14f828d058e 0x3c0328069075a 0x8c066800502ae)) (q (w 0xe40b9800f02ae 0x14ac358400f80ca 0x5dc00786ad000a 0x13a401940058072) (w 0xf5a007c25f000a 0x24c420784150d16 0x187415180010c2a 0xe40b081fd001e)))) (q (q (q (w 0x97c00280350076 0x1ac41218856800b 0x3e0af852b0a6a 0xa84007895b0631) (w 0x1cb42758042801f 0x9740af800f078e 0x21c43f81a8801f 0x170200ec5a70b7e)) (q (w 0x16ac2d381190a52 0xd5c1a88663003a 0x42d3401d869a 0x170429a85be8047) (w 0xb9c00e859b1186 0xa200ec0230b72 0x99c2ef40238926 0xd62948226805f))) (q (q (w 0x1e9a01cc34b071d 0xa54009403b87ce 0x10e11280288027 0xa2032c48f0051) (w 0x99401440698916 0x216117802880ff 0xa204ac21d0051 0x974014405380a6)) (q (w 0x2660e08028812f 0xa202cc0590051 0x7340e4402984d2 0x2860e681ca813b) (w 0x6ca051c1cd0369 0x73402f40a5839a 0x29e0e6827080bf 0x9ba05cc1cd04e5))))) (q (q (q (q (w 0x13a400e40c9839a 0x3760d5845a819b 0x37204ec2070139 0xe1400e40dd80ca) (w 0x22ec159867e803b 0x8643ab40e781b2 0x3b60ab844681d7 0x5044a0801b0e51)) (q (w 0x40430480af02b2 0x24142eb8049021a 0xe5c1d083ad0326 0x187433986af01da) (w 0xf9c19f401b82ae 0x3c6001875681db 0xc37140f38d32 0x3fe28a86da81ef))) (q (q (w 0x40606c86eb0206 0x100420680ff0035 0x241207fc6a301b2 0x6c20e84130072) (w 0x1a4c06385290c3a 0x1af4288875701ce 0x1a8c37486a3004e 0x39e276807e8037)) (q (w 0x50a00dc01b11e2 0x2540f2410f8622 0x10540d640958086 0x1284181845e8227) (w 0x1a5427681aa822f 0xf9c1a781170072 0x7bc26c411b88ee 0x4961a780388247)))) (q (q (q (w 0x25b42ea808509b1 0xa1411f85730aaa 0x2bc1d085f10ce2 0x141c36481230263) (w 0x6ac1dc84db118e 0xe8408b84a10342 0x1a5c09286bb08fa 0xd3c1a584770236)) (q (w 0x46e1f383e90606 0x12840f7806509b1 0x2940bd41238742 0x246209ac0190267) (w 0x644097812911b2 0x1174463801700e2 0x118a00bc2b5026a 0x5ec25980df0ff2))) (q (q (w 0x8a403784d50c0e 0x17541d0836d002e 0x9c32d830d0236 0x1a5c1f485f10246) (w 0x230c35086bb07ce 0x28200bc4a10606 0xb7c1bf82590552 0x231c118817b00b6)) (q (w 0x2341f4845d09c6 0x1b415a8133032e 0xe8c033836d00d6 0x9c32d84a1002e) (w 0xc0c46186a10246 0xf9c34b83e90be2 0xdc400840178d76 0xa1c093833507f6)))))))) (q (q (q (q (q (q (q (w 0x1b242ac85af0b22 0x1a2c2a8854f0aa6 0xd6c0578247020a 0xc3434486c1086a) (w 0xdcc008405b809a 0x49c1e4833507f6 0x154c2ac86d10b22 0xc3408285510a9e)) (q (w 0x33c0db897a8023 0xb0408181cf0c36 0x6f42ca85570ada 0x2cc05882a50b12) (w 0x1b2401282870022 0xf0c28383b305d6 0x294119805b0e52 0x114421a835b0342))) (q (q (w 0xc3434486c10236 0x196c02680170ce2 0x1a5c1f485f1004e 0x230c35086bb07ce) (w 0xa1c00840258606 0x231c28380af0d92 0x181c012845d0faa 0x18c035806d00aa)) (q (w 0x10d41ad806706da 0x1a24360811b08a2 0xc0c46186a10d76 0x1a5c02680170ce2) (w 0x24c1f485f107ce 0xb0a008c4a10746 0x96200841f12a6 0x7c40cc87d50d89)))) (q (q (q (w 0x9422387cd00de 0x436485270d96 0x5cc1d084a106da 0x9c32d80110baa) (w 0xc341f485f1009a 0xc0c46186a10d76 0x5c33883e70d2e 0x141c09886c88023)) (q (w 0x136c46381a10356 0x128403283b908be 0xc0c1f4834f0696 0x4400b83e70d2e) (w 0x640524011824a 0x128422e836d03e2 0x42f940178742 0x16e18387868033))) (q (q (w 0x10c2031c3af1119 0x127c1c480630336 0xb6016803080c7 0xc635683c7043d) (w 0x1aac252831b0a1d 0x13dc3db84b50842 0x1cb4353406785a6 0x242035c29709d6)) (q (w 0x13b4035406d86f2 0x207c355406b917e 0x195a037c23b079e 0x4743e684b3022a) (w 0xe7411d806f0842 0x12d408e806e811b 0x1be11d808d0d52 0x1bc069800f0cad))))) (q (q (q (q (w 0x1abc11d83a90c2e 0x9d4198844e801f 0x119416a82a70fc2 0x207c35584210f6e) (w 0xea400785eb04be 0x8ec1e784f70cd2 0x19a007c4ed0d5e 0x21fc227406780d2)) (q (w 0x119416a84e704ea 0xed421087e1067a 0x13b41d4881f0d56 0x13dc1e7800f00ce) (w 0x14ac35786b10476 0x13d403586690a62 0x19bc25e811c801f 0x21c1e7881f0632))) (q (q (w 0x604033c87f09da 0x1be043872280d7 0x13b4203408d80d6 0x34048c4210fc2) (w 0xf3c00e806b011a 0xa9c41c8464811b 0xe7440f80070842 0xf3c22784ed0752)) (q (w 0x41a3808d00ce 0x143a049c00f0a6a 0x1c2528181010e 0x23404984b5023a) (w 0x41a38067079e 0x2a033c00f0a6a 0x19c1e7806f0122 0xd1c0358001068e)))) (q (q (q (w 0x19e00785350002 0x1fda017c4ed005d 0xdc0aa406b81ce 0x3bc27f88330242) (w 0x201416281d100ae 0xde004861d0e2e 0xe2c32e8027005d 0x13ac35b80030d32)) (q (w 0x1fdc294803707b2 0x9ea01bc06b0a5e 0x19740dd80d312ce 0xbc09d84ed02f6) (w 0x11c435e86b70006 0x11c435e803709d6 0x1fdc297852900d6 0x3aa01bc00f00ce))) (q (q (w 0x612035c32d03f2 0xbc03586bd004e 0x19c29487f707b2 0x19c079800f0a5e) (w 0xa02035c00f0a5e 0xa4c124406f8276 0x4f438b81af09be 0x1b6403740878276)) (q (w 0x1024043861d1032 0xcb40dd84ed0eae 0x21e0c2802f0d7a 0x135408283610f09) (w 0x1d6c2b584a90aaa 0x7140268163039e 0x25bc0d185f3036e 0x2114241817b04c6)))))) (q (q (q (q (q (w 0xafc28d81bf0d6e 0x6dc197408d896a 0x17cc3da82f102c6 0x23406780e507a2) (w 0x1adc2138805120a 0xf1c15f81bf0b16 0x23625a811d075e 0x1b5c3ab89011031)) (q (w 0xba2037c06f0a9e 0x1ba048c61d100a 0x1974048802f065a 0x1ac0798087011a) (w 0x19c3fb852f0a52 0x1fdc0738037001e 0x1352017c00f00ce 0xde25481fb06ca))) (q (q (w 0x14d401783490ce9 0x96a033c00f0a52 0x19d427682970e5a 0x17d406380010a6a) (w 0x3c294802f00ce 0x1ae1bd83da80cf 0x14d433a806701cd 0x3e0078529005e)) (q (w 0xbe03480990959 0x19e26a8069098d 0x134426a867d0129 0x74016809a80df) (w 0x81421580610332 0x1bc263821108b2 0x141c20c812d09f6 0x207c0d2888f06d2)))) (q (q (q (w 0x233c106882f1326 0x215c1d7815108a6 0x78c461836b003e 0x3c000834707ba) (w 0x3a405b80cc80c3 0x35a043c3dd075e 0x41c26a84b909da 0x141c27d80870332)) (q (w 0x224225812d105e 0x264c221841910ae 0xebc030831f119e 0x230c1b5801f03c6) (w 0x3c000834707ba 0x1841fc815080c3 0x1860078001068e 0x194251804309b1))) (q (q (w 0x105c20586848087 0x14c42768216810f 0x7c3c780868113 0x50c00783af07ba) (w 0x184044408d80c2 0x1c400b80428113 0xef41b680c309c2 0x2294467836f0942)) (q (w 0x223c0c583a10182 0x22419c401787d2 0x1b0c2eb407180c2 0x155c33d89970c3a) (w 0x3641e685a50a8e 0xd1c1868143001e 0x18429886bd011a 0x1f5444188ce8113))))) (q (q (q (q (w 0x3c08782d10d8a 0x175a048c0610286 0x1340248043075a 0x128c048861d0456) (w 0x50c00787cd035e 0x1af40468347061a 0x1d5c27680610a62 0x14c403080890cba)) (q (w 0x13427680968093 0x12420f861d0456 0x6418680890cba 0x3c29886bd0d32) (w 0xd1c03880610286 0x3c40308339011a 0x1a0c482401980c2 0x247a024c48503a6))) (q (q (w 0x1241928379040e 0x121401e88f311ba 0x12d428f87b704d6 0x50c00c85310eae) (w 0x1d5a024c061001e 0x12420b841b0726 0x18400781430032 0xce4030853101ee)) (q (w 0xe04043401980c2 0xebc1ee81c30a3e 0xb6c2224049882e 0x3c20b83dd0092) (w 0x39c00c40498032 0x22603080ba80e3 0xc9c030802703cd 0x1c403080890612)))) (q (q (q (w 0xd1c00c84ed04ce 0x104422340498092 0x2c003801c8113 0x2e1cb8007801a) (w 0x1a40f788070f1a 0x1352006c4b504d6 0x90a046c3a10952 0xef421f82df0192)) (q (w 0x8426a83670786 0x13fc00385a90742 0x162c47d82e309ba 0x3600684b504d6) (w 0x23400382db06b9 0x12d400682b90452 0x64007804904d6 0x1a62010c0190716))) (q (q (w 0x84030869b0a46 0x17cc29185f48093 0x223c003409180c2 0xf740c484328127) (w 0x1974291865e8133 0xbbc04940a580c2 0x6a049c3dd0f52 0xd1c06c810101fe)) (q (w 0x13400782d7086a 0x99c048804900e2 0x184366801909da 0x5ec05280930042) (w 0x8400c84ed001e 0x1c61c580188037 0x175c03883830149 0x6440cb86fd0c12))))))) (q (q (q (q (q (q (w 0x18421a86cd0036 0x13b4133809105ae 0x12400780210032 0x106c003401989d2) (w 0xec1d380890892 0x3c400c401b87ce 0xc434e401980c2 0x21d402b80068043)) (q (w 0x1c1cb86808063 0xee03281ab047a 0x1a024c421000d 0x18625a811d0426) (w 0xf3c40f811d000d 0x1863c6806080e3 0x1c54214809503c1 0x1a425a841f04fe))) (q (q (w 0x1f1c124409184d6 0x8d43b24095818a 0xf3c40f8048814b 0xf404e40498fc2) (w 0x13f4003403d91ba 0x27620b88750a3a 0xc6205dc2670bd9 0x30643f8071097a)) (q (w 0x48205dc0bb0cd5 0x1a004c1550012 0x134c26d84bf023e 0x207c05440c589b2) (w 0xc4be40a983ea 0xb5c054842e818f 0x2dc07485be819b 0x3341e940b7875e)))) (q (q (q (w 0x74c01c8662819b 0x24c09681508073 0x1ab41e980d790ae 0x38c00340df819a) (w 0x44a072c17f06ba 0x39e22584450742 0x22b205cc2d70171 0x24c0cc808500ce)) (q (w 0x129434584590172 0x106408983d30742 0x19e16b8415082e 0x2e606683dd0d59) (w 0x6940f18453000d 0x19c05c83d301d3 0x19e06686ad01be 0x2dc27d84c700dd))) (q (q (w 0x215c1b580170a0e 0x11042078415003e 0x3a408984a501ce 0x44c345845907ca) (w 0x5e1f282d701d2 0x1ab403380df0a22 0x1b2a037c3d3019a 0x19c1f2806f0522)) (q (w 0x312033c0cd0d5a 0x1cb2037c843093e 0x19c4be8671053a 0x1b40358260816f) (w 0x13e418388cf04da 0x127c1c4884311ce 0x15442b883af0e5a 0xc34b804d020a))))) (q (q (q (q (w 0x2d44be80670ce2 0x1ab405b860702da 0x1ba035c0c90be2 0x7bc421806509f2) (w 0x25f4033867100ea 0x75a035c3d300d6 0xf4a036c40f082a 0x1ac03386710232)) (q (w 0x1ae0ca809280cf 0x1be36580a907a5 0xf74177891d0895 0xaac36d4075832e) (w 0x11e02381488153 0x1b61ee806d01d1 0xf1c07c86210f15 0x1ad205ac06701c2))) (q (q (w 0x2de27983bd0606 0x1bba05ac4230169 0x1ad4031849f0642 0x2dc33180b509e6) (w 0xebc288867106b2 0xf1c03380f90c42 0x19c035806f07a6 0x1ae06680638ce2)) (q (w 0x19c1f28291002d 0x1ac356806307a6 0x2fc0334017818e 0x12d40304017802e) (w 0x443314061908a 0x441b740638506 0x1a8400083d280cf 0x14cc0204017802e)))) (q (q (q (w 0x1ae0ae80e48083 0x1be16880e30061 0x1bcc227854303c9 0x1ddc0c984bd0e0e) (w 0x207c27b87510f7e 0x24e42b740b590f2 0x1ba05bc18307d2 0x14c00e406f883e)) (q (w 0xe94003405380b2 0x354373828e80b3 0x12ec3ac873c8173 0x13b400b40bf90ea) (w 0x3161628880802f 0x230c1b5826d0371 0x3261ee80e8818f 0x1aba005c3a10015))) (q (q (w 0x2fc01e40cd8002 0xe4c242839705c6 0x1ae20f806a817f 0xb4402e8875000d) (w 0x7202ec41f0622 0x14c3d1858505fe 0x662029c3e70046 0x1c00d80850e72)) (q (w 0x5f41f3805306aa 0x8c13580910782 0x22400340238006 0xa2029c333111e) (w 0x5c2154029802e 0x37e12f865a8113 0x5c10b80890255 0x79400b80a481c3)))))) (q (q (q (q (q (w 0x74c01780dd119e 0xbe00b844d08de 0x25a052c01700fd 0xb5c05340dd802e) (w 0x5c05640e38496 0x39600c86c8815b 0x38600c80e10be1 0x30600b80c1085d)) (q (w 0x39202dc0cb00b5 0x1b435640c18182 0x1b607280190182 0x63403680ad01c9) (w 0x13a4036c0190d92 0x1b2060c5f1015b 0x149c03640e58a4a 0x3a61f4823881cf))) (q (q (w 0x3ae07380ad0ce1 0x5c07582670181 0x5c21586a081d7 0xf1c299802081df) (w 0x6ec23e843881e3 0x1aec143804b0436 0x2fc30385d502ae 0x1f6407488af0666)) (q (w 0xfa402880670cc6 0x30c03682ad01e2 0x99c33881090d2e 0x12e00b83c70d96) (w 0x14600b8267013d 0x27e00b81b10ef1 0xf1c010805100d9 0x3bc025861b016e)))) (q (q (q (w 0x3ac01480ad0d96 0x5c02d40218182 0x14603f86708097 0x14402dc53300d9) (w 0x14600b80ad0d5a 0x2b403680a50685 0xaf41bb823680ff 0x27420581c30b7e)) (q (w 0xbc089807f0d96 0xc0d58065022e 0x1441ee804b075e 0xbe00b80ad0d42) (w 0x186a03fc0a50ce1 0xabc15686cb0062 0x1dcc124409d8556 0x173411a827702ae))) (q (q (w 0xec0f2819310d6 0x1b2c25e84bb0fb2 0xeb4293804309ae 0x153c4cb85d5010a) (w 0x36434b806d106e 0x2740108003005e 0x14403281ab022e 0x2b403f8017015a)) (q (w 0x8407c80e3005f 0xa2c29286ac8077 0x259a021c0170c0e 0x34c0b181030376) (w 0x10c36581d10c36 0x181c14586ad009a 0x14943654043802e 0x10c35d848500c2))))) (q (q (q (q (w 0xbc036803b0ce2 0x181c14586ad0d2e 0x5c05680030042 0x233c26d83228087) (w 0x1c6409e8057000e 0x14600b82c50156 0x186c0698967070d 0x19c429286cb00a2)) (q (w 0x10c026806d0a66 0xc34b81bb0042 0x1482028c02f015a 0x12d401e84fd0842) (w 0x1aec07286cb0072 0x1a84017824b00a2 0xc3c0154039815a 0x6742b0853700f6))) (q (q (w 0x155407d80b10166 0x14e42bb85790ad2 0x186c2ea815701a6 0x5404c80750126) (w 0x11f40dd804d0496 0x1a5c2938671002e 0x8dc16e80a6802b 0x15dc2b480d10342)) (q (w 0x14c43a82ab04a6 0x5c0dd80f90496 0x33c3fd80f5057a 0xb8420580870386) (w 0x118400a86cb082e 0x3e4125806d08a2 0xc34b802f0042 0xf740258043075e)))) (q (q (q (w 0x2b435080390d5a 0xbdc22a8798802b 0x1aec18f8063077e 0xe435683dd002a) (w 0x5c05686a1075e 0x1b2c0fc80a6802b 0x92c03685250057 0x1a5c01780270d76)) (q (w 0x8407c8015078e 0x1a01cc0ad0006 0x24c426b83f1096e 0x4e40398231075a) (w 0x19c414a8191084a 0x11bc242809f0076 0x5401386bb089a 0xc34b802f0042))) (q (q (w 0x2b401c86ad00ce 0xbca01cc0170532 0x4e2ea83ad0026 0xe1a008c011111d) (w 0x7a201dc2b312c6 0x145416188e10616 0x9f201ec0d90106 0x7940c98663046a)) (q (w 0x113425c84b70512 0x10e00b846f056e 0x5a4086803d0a9d 0x9c35d80d9009a) (w 0x149435680430026 0x11bc01d861b056e 0x181c24285270ce2 0x5401386bb0072))))))))) (q (q (q (q (q (q (w 0xbc0018697009a 0x5c056806d0042 0x1ab401d87050022 0x13403685270a4a) (w 0x8400a80390c0e 0x2b40018697005e 0xf1c07c824b0056 0x8400a80270d76)) (q (w 0x2b40018697005e 0x2b42f880df0023 0x25c32d4013802e 0x5600b80ad0022) (w 0x196c35080c701f9 0x42c03680ad0022 0x5c00880ad0cb6 0xae18680b88043))) (q (q (w 0xb443ea83030061 0x128c015861b0d8a 0x1b2c01287cd035e 0x4c00a804d01ce) (w 0xc34b8021061a 0x196c002820f0d76 0x2b402d86ad0022 0x4432d810b002e)) (q (w 0xcea001c017015a 0x5c14f4011802e 0x5600b817a8027 0xa62010c0170491) (w 0x5c05e402b802e 0xc600b8242805f 0x91201cc0170195 0x5c119403b802e)))) (q (q (q (w 0x10e00b8318807b 0xeea025c0170751 0x5c12d4051802e 0x15e00b846480a7) (w 0x99a02dc0170529 0x5c0024061802e 0x18e00b80ba800b 0x1a5a00bc0170129)) (q (w 0x162032c6a1004e 0x209a02cc09b0736 0x10ba033c00309d2 0x1b600188bd0a22) (w 0x72039c003104d 0x18a00ec02f0072 0x294036402f89d6 0xb5c029802e8073))) (q (q (w 0x22e4001803900da 0x14c01c402f8006 0x18401786ad0be2 0xd4017c00300da) (w 0xe60018402806b 0x186001824f0d6d 0x13bc01a80cd005d 0xbe00180350d4e)) (q (w 0x1a7c42b803102a1 0xc35b8003005e 0xd41e38060806b 0xd600186b509d2) (w 0x2242f8406189d6 0x322031c0610d42 0x88c02c406d8832 0x740cc802d0102))))) (q (q (q (q (w 0x24c106804306d2 0xebc0a888c310ae 0x35c1ee800303c6 0x3e416b801f0d92) (w 0xbc364806d005e 0xb408c8670805b 0xbc03086c900c6 0xd427780610d42)) (q (w 0xa601485f0805b 0x4ac36484ef0069 0xb6030802d078e 0x5c01081f10145) (w 0x1394001802b0272 0x64402d882d00a2 0x6435a40178006 0x15c153402f8006))) (q (q (w 0xf3c40f8517000e 0x113c16b80710092 0x1a8436486cb08c2 0x1b2c0258003005a) (w 0xb400c86a10d92 0xd600c86c90002 0x440ec878f0325 0xd2008c3e70056)) (q (w 0x12c2017c02f09de 0x12d4135800b0f1a 0x11201ac00300d2 0x1aec35a84b500e2) (w 0x6435086cb005e 0xa2021c003005a 0x6402040298032 0xab404140458086)))) (q (q (q (w 0x21430d80330222 0xd403484b50122 0xa407c80010046 0xbc35d865b0d96) (w 0x6402286ad0086 0x1b2a000c0dd005a 0x8e001802d10a6 0x6000801900fd)) (q (w 0x29a014c06701c1 0x14a016c001105a 0xa402080010006 0x19c404586c8805f) (w 0x3c017802300e6 0x19c2007c00f0d5a 0x7c1f14015802a 0xc201802f8006))) (q (q (w 0xd620f87408067 0x764020c7d90e81 0x153c2c2835e8087 0x2bc00e893f009e) (w 0x186c0cc82ad0086 0xbc019865b006a 0xa407c801b005a 0xb5c00783e70046)) (q (w 0x259c023402d8002 0x17540dd8043015e 0x3641e081970d76 0xe432d87050ce2) (w 0xa401683d90036 0x3c00f84350046 0x2d43ab401f8002 0xc011801f005b)))))) (q (q (q (q (q (w 0xce17c8040805f 0x1f6428b8107006d 0xb2439e80310076 0xcc07682030e82) (w 0xbc021801d009e 0x6c008805d0332 0x7c01e802901f2 0x4616b800f0046)) (q (w 0x7c008802d0029 0x1a5a008c0030046 0x52008c0110032 0x24ac28f40158032) (w 0x11cc350401b896a 0x403e861a803f 0x40c0548880805f 0x3e435d8055096a))) (q (q (w 0x9c017806b01b2 0x7c32d8001009a 0x8c01480110032 0x8540464019801e) (w 0x640168022803f 0x2405040278006 0xb44188881b011e 0x1b0c0ee81df00de)) (q (w 0x33c06a87cd0c36 0xc3403b8355004a 0x13419686bb0cfa 0xc00080b5007a) (w 0x15d400f83288013 0x13743b881b7038a 0x23ec003840109b6 0x12d401e88750a3e)))) (q (q (q (w 0x175200fc00104d6 0x4c498802101b6 0x435a84810056 0x7401040138006) (w 0x1c0f981f7038e 0xb6410a808d09aa 0x136c0098607050e 0x1b24002803d0f6e)) (q (w 0x9ac00584b5016a 0x95401f801c800f 0x15d402f8021036e 0x854083873703d6) (w 0x4fc046830b00f2 0x1c20087d9004a 0x7c15582c90e7a 0x152c36885690b02))) (q (q (w 0x23242a785530aaa 0x12d43c1861b01aa 0x120423986a10012 0x3e419680270d6a) (w 0x8c0088029009a 0x64002803d001e 0x1aea001c0030002 0x4196865b00ca)) (q (w 0x1f6400d854e800b 0x181c15c84a9034e 0x5c006861b09aa 0x3143e5800b01b2) (w 0x12d4135865b0ce2 0x11cc1ec8039000a 0x440118001009a 0x540018029001e))))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h64 h81 h92 h106 h110 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733471 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),Z2382,Z3951⟩,⟨Z332,Z1496,Z2663,Z4087⟩,⟨(R (R Z589 u28 28) u44 44),Z1754,(R u121 Z3150 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z809,(R u101 Z1996 101),Z3618,Z809⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1217 120),Z2420,Z3983⟩,⟨Z405,Z1544,(R u120 Z2791 120),(R Z4130 u124 124)⟩,⟨(R Z669 u69 69),Z1810,(R Z3263 u123 123),(R Z669 u69 69)⟩,⟨Z883,(R u120 Z2051 120),Z3721,Z883⟩⟩,⟨⟨Z141,(R u92 Z1325 92),Z2470,Z4033⟩,⟨(R u106 Z500 106),Z1587,Z2849,(R Z4156 u124 124)⟩,⟨Z752,Z1867,Z3327,Z752⟩,⟨Z969,(R (R u106 Z2167 106) u122 122),Z3881,Z969⟩⟩,⟨⟨Z193,(R u92 Z1425 92),Z2594,Z4065⟩,⟨Z545,Z1659,(R u121 Z2942 121),Z545⟩,⟨Z783,(R u101 Z1932 101),Z3488,Z783⟩,⟨(R u85 Z1064 85),(R u106 Z2253 106),Z3925,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),Z2390,Z3959⟩,⟨Z336,Z1527,(R u120 Z2679 120),(R Z4097 u124 124)⟩,⟨(R u92 Z603 92),Z1761,(R (R Z3206 u122 122) u128 128),(R u92 Z603 92)⟩,⟨Z813,(R u101 Z2000 101),Z3641,Z813⟩⟩,⟨⟨(R u1 Z101 1),(R u120 Z1223 120),Z2426,Z4013⟩,⟨(R u65 Z449 65),Z1551,(R u120 Z2795 120),Z4134⟩,⟨Z702,Z1815,(R u64 Z3270 64),Z702⟩,⟨Z922,Z2055,Z3760,Z922⟩⟩,⟨⟨Z159,(R Z1339 u122 122),(R Z2486 u128 128),Z4040⟩,⟨(R u106 Z504 106),Z1592,(R u120 Z2888 120),(R Z4165 u124 124)⟩,⟨Z763,(R u37 (R Z1888 u5 5) 37),Z3341,Z763⟩,⟨(R Z983 u81 81),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3900,(R Z983 u81 81)⟩⟩,⟨⟨Z287,(R u92 Z1434 92),Z2626,Z4070⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),(R u58 (R u57 Z2947 57) 58),Z551⟩,⟨Z788,(R u101 Z1938 101),Z3512,Z788⟩,⟨(R u85 Z1103 85),(R u106 Z2262 106),Z3930,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2411,Z3967⟩,⟨(R Z352 u69 69),Z1536,Z2689,Z4101⟩,⟨Z621,Z1791,Z3211,Z621⟩,⟨Z819,(R Z2035 u56 56),Z3656,Z819⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1228 120),Z2432,Z4020⟩,⟨Z460,Z1563,Z2804,Z4140⟩,⟨Z718,(R Z1840 u44 44),(R u64 Z3277 64),Z718⟩,⟨Z929,(R u121 (R u106 Z2096 106) 121),Z3789,Z929⟩⟩,⟨⟨Z176,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2541,Z4048⟩,⟨Z515,Z1598,(R (R u120 Z2906 120) u128 128),Z515⟩,⟨Z774,(R u101 Z1894 101),Z3433,Z774⟩,⟨(R Z1014 u28 28),Z2214,Z3906,(R Z1014 u28 28)⟩⟩,⟨⟨(R Z294 u69 69),(R (R u92 Z1445 92) u124 124),(R Z2644 u123 123),(R Z4076 u124 124)⟩,⟨Z557,Z1724,(R u58 (R u57 Z2953 57) 58),Z557⟩,⟨Z793,(R u37 Z1959 37),Z3564,Z793⟩,⟨(R u85 Z1108 85),(R u101 Z2317 101),(R Z3937 u124 124),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1193,Z2415,Z3973⟩,⟨Z401,Z1540,(R u101 (R u85 Z2742 85) 101),Z4112⟩,⟨Z654,Z1799,(R (R Z3258 u123 123) u128 128),Z654⟩,⟨Z824,Z2046,Z3665,Z824⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R u64 Z2449 64),Z4025⟩,⟨Z491,Z1583,(R u120 Z2839 120),Z4147⟩,⟨(R Z723 u110 110),Z1845,Z3318,(R Z723 u110 110)⟩,⟨Z944,(R u121 Z2109 121),Z3854,Z944⟩⟩,⟨⟨Z183,(R Z1393 u123 123),(R Z2589 u122 122),Z4057⟩,⟨Z522,(R Z1627 u28 28),(R (R u120 Z2911 120) u128 128),Z522⟩,⟨Z778,(R u101 (R Z1904 u69 69) 101),Z3452,Z778⟩,⟨Z1038,(R Z2221 u123 123),Z3918,Z1038⟩⟩,⟨⟨Z300,(R u85 Z1482 85),Z2650,Z4083⟩,⟨Z565,(R u106 Z1749 106),(R u121 Z3137 121),Z565⟩,⟨Z797,(R u101 Z1985 101),Z3578,Z797⟩,⟨(R u85 Z1112 85),Z2333,Z3943,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2385,Z3952⟩,⟨Z333,Z1500,Z2667,Z4088⟩,⟨(R (R Z590 u28 28) u44 44),(R u106 Z1755 106),Z3155,(R (R Z590 u28 28) u44 44)⟩,⟨Z810,(R u101 Z1997 101),Z3619,Z810⟩⟩,⟨⟨Z87,(R u120 Z1218 120),Z2421,Z3987⟩,⟨(R u65 Z434 65),Z1545,(R u120 Z2792 120),Z4131⟩,⟨(R Z670 u69 69),Z1811,(R u64 Z3265 64),(R Z670 u69 69)⟩,⟨Z898,Z2052,Z3722,Z898⟩⟩,⟨⟨Z149,(R u92 Z1326 92),(R (R Z2482 u110 110) u128 128),Z4035⟩,⟨(R u106 Z501 106),Z1588,Z2850,(R Z4157 u124 124)⟩,⟨Z753,Z1868,Z3328,Z753⟩,⟨Z979,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3895,Z979⟩⟩,⟨⟨Z247,(R u92 Z1426 92),(R (R Z2615 u49 49) u59 59),Z4066⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z547⟩,⟨Z784,(R u101 Z1934 101),Z3505,Z784⟩,⟨(R u85 Z1066 85),Z2254,Z3926,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2392,Z3960⟩,⟨Z343,Z1530,(R u120 Z2680 120),(R Z4098 u124 124)⟩,⟨(R u92 Z607 92),Z1765,(R (R (R Z3207 u110 110) u122 122) u128 128),(R u92 Z607 92)⟩,⟨Z816,Z2009,Z3651,Z816⟩⟩,⟨⟨Z113,(R u120 Z1224 120),Z2427,Z4015⟩,⟨(R u65 Z450 65),Z1553,Z2796,Z4136⟩,⟨Z705,Z1817,(R u64 Z3271 64),Z705⟩,⟨Z924,(R u120 Z2056 120),Z3763,Z924⟩⟩,⟨⟨Z160,Z1341,(R (R Z2487 u110 110) u128 128),Z4041⟩,⟨(R u106 Z505 106),Z1595,(R u120 Z2897 120),(R Z4166 u124 124)⟩,⟨Z764,(R u101 Z1889 101),Z3347,Z764⟩,⟨(R Z985 u81 81),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3903,(R Z985 u81 81)⟩⟩,⟨⟨Z288,(R u92 Z1437 92),Z2639,Z4071⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2948 57) 58),Z554⟩,⟨Z789,(R u101 Z1941 101),Z3514,Z789⟩,⟨(R u85 Z1104 85),(R u106 Z2264 106),Z3931,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,Z2412,Z3968⟩,⟨Z353,Z1537,(R u120 Z2692 120),Z4102⟩,⟨Z645,Z1796,(R u64 Z3219 64),Z645⟩,⟨Z821,Z2042,Z3658,Z821⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1265 121),Z2434,Z4021⟩,⟨Z470,Z1572,Z2806,Z4143⟩,⟨(R Z719 u110 110),(R Z1842 u44 44),(R u64 Z3280 64),(R Z719 u110 110)⟩,⟨(R Z930 u81 81),(R u121 (R u106 Z2100 106) 121),Z3791,(R Z930 u81 81)⟩⟩,⟨⟨Z177,(R (R Z1366 u28 28) u59 59),Z2573,Z4049⟩,⟨Z518,Z1599,(R (R u120 Z2907 120) u128 128),Z518⟩,⟨Z775,(R u101 Z1895 101),Z3436,Z775⟩,⟨(R Z1015 u28 28),(R Z2217 u123 123),Z3909,(R Z1015 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u92 Z1446 92) u124 124),(R Z2645 u123 123),Z4077⟩,⟨Z558,Z1728,(R u58 (R u57 Z2955 57) 58),Z558⟩,⟨Z794,(R u37 Z1960 37),Z3569,Z794⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3938,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1199,Z2416,(R Z3978 u124 124)⟩,⟨Z402,Z1541,(R u101 (R u85 Z2745 85) 101),Z4113⟩,⟨Z660,Z1800,(R (R Z3259 u123 123) u128 128),Z660⟩,⟨Z826,(R u120 Z2047 120),Z3670,Z826⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),(R Z2457 u44 44),Z4026⟩,⟨(R u106 Z492 106),Z1584,(R u120 Z2840 120),(R Z4151 u124 124)⟩,⟨Z724,Z1855,Z3321,Z724⟩,⟨Z945,(R u106 Z2158 106),Z3861,Z945⟩⟩,⟨⟨Z186,(R u92 Z1421 92),(R Z2591 u122 122),(R Z4062 u124 124)⟩,⟨Z531,(R u92 Z1638 92),(R u121 Z2939 121),Z531⟩,⟨Z780,Z1905,Z3460,Z780⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2222 u123 123),Z3919,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z305,(R u85 Z1488 85),Z2656,Z4084⟩,⟨(R Z586 u28 28),Z1750,(R u121 Z3138 121),(R Z586 u28 28)⟩,⟨Z805,(R u101 Z1986 101),Z3579,Z805⟩,⟨Z1128,Z2339,Z3944,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2388,Z3953⟩,⟨Z334,Z1513,(R u120 Z2674 120),Z4089⟩,⟨(R (R Z591 u28 28) u44 44),(R u106 Z1756 106),Z3158,(R (R Z591 u28 28) u44 44)⟩,⟨Z811,(R u101 Z1998 101),Z3620,Z811⟩⟩,⟨⟨Z88,(R u120 Z1221 120),Z2424,Z4001⟩,⟨(R u65 Z443 65),Z1546,(R u120 Z2793 120),Z4132⟩,⟨Z671,Z1813,(R u64 Z3267 64),Z671⟩,⟨Z899,(R u120 Z2053 120),Z3724,Z899⟩⟩,⟨⟨Z155,(R u92 Z1328 92),(R (R Z2484 u110 110) u128 128),Z4036⟩,⟨Z502,Z1589,Z2852,Z4159⟩,⟨Z757,Z1869,Z3335,Z757⟩,⟨Z980,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3896,Z980⟩⟩,⟨⟨Z284,(R u92 Z1431 92),(R (R Z2616 u49 49) u59 59),Z4067⟩,⟨Z548,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z548⟩,⟨Z785,(R u101 Z1935 101),Z3508,Z785⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2256,Z3927,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),Z2401,Z3963⟩,⟨Z346,Z1532,(R u120 Z2685 120),Z4099⟩,⟨(R u92 Z610 92),Z1773,(R (R Z3209 u110 110) u122 122),(R u92 Z610 92)⟩,⟨Z817,Z2011,Z3652,Z817⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1226 120),Z2428,Z4018⟩,⟨Z455,Z1559,Z2797,(R Z4138 u124 124)⟩,⟨Z709,Z1818,(R u64 Z3274 64),Z709⟩,⟨Z926,(R u120 Z2057 120),Z3764,Z926⟩⟩,⟨⟨Z161,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2516 121),Z4042⟩,⟨Z506,Z1596,(R u120 Z2898 120),Z4167⟩,⟨Z771,(R u101 Z1890 101),Z3388,Z771⟩,⟨Z989,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3904,Z989⟩⟩,⟨⟨Z289,(R (R u92 Z1443 92) u124 124),(R Z2641 u123 123),Z4072⟩,⟨Z555,(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2950 57) 58),Z555⟩,⟨Z790,(R Z1957 u110 110),Z3515,Z790⟩,⟨(R u85 Z1106 85),Z2267,Z3932,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,Z2413,Z3971⟩,⟨Z395,Z1538,(R Z2697 u124 124),Z4107⟩,⟨Z647,Z1797,(R u64 Z3221 64),Z647⟩,⟨Z822,(R u120 Z2043 120),Z3660,Z822⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),Z2435,Z4022⟩,⟨Z471,Z1580,(R u120 Z2837 120),(R Z4145 u124 124)⟩,⟨(R Z720 u110 110),(R Z1843 u44 44),(R u64 Z3283 64),(R Z720 u110 110)⟩,⟨(R Z932 u81 81),(R u121 Z2102 121),Z3792,(R Z932 u81 81)⟩⟩,⟨⟨Z180,(R u92 Z1373 92),Z2583,Z4051⟩,⟨Z519,Z1600,(R (R u120 Z2909 120) u128 128),Z519⟩,⟨Z776,(R u101 Z1896 101),Z3437,Z776⟩,⟨(R u92 Z1026 92),(R Z2219 u123 123),(R Z3915 u124 124),(R u92 Z1026 92)⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1475 85),(R Z2646 u123 123),Z4078⟩,⟨Z559,(R Z1734 u42 42),(R u64 (R u58 Z3063 58) 64),Z559⟩,⟨Z795,(R u37 Z1961 37),Z3572,Z795⟩,⟨(R u85 Z1110 85),(R u101 Z2322 101),Z3939,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1215 120),Z2417,Z3979⟩,⟨Z403,Z1542,(R u101 (R u85 Z2746 85) 101),Z4124⟩,⟨Z663,Z1801,(R (R Z3260 u123 123) u128 128),Z663⟩,⟨(R u21 (R u1 Z836 1) 21),Z2048,Z3689,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2466,(R Z4031 u124 124)⟩,⟨(R u106 Z495 106),Z1585,(R u120 Z2841 120),Z4152⟩,⟨Z747,Z1865,Z3322,Z747⟩,⟨Z957,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3866,Z957⟩⟩,⟨⟨Z187,(R u92 Z1422 92),(R Z2592 u122 122),Z4063⟩,⟨Z541,(R u92 Z1644 92),(R u121 Z2940 121),Z541⟩,⟨Z781,(R u37 Z1906 37),Z3465,Z781⟩,⟨(R u85 Z1060 85),(R u106 Z2250 106),Z3922,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1490 85),Z2657,Z4085⟩,⟨(R Z587 u44 44),(R u106 Z1752 106),(R u121 Z3143 121),(R Z587 u44 44)⟩,⟨Z806,(R u101 Z1987 101),Z3614,Z806⟩,⟨Z1129,Z2344,Z3945,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),Z2389,(R Z3958 u124 124)⟩,⟨Z335,Z1516,Z2676,Z4092⟩,⟨(R u92 Z601 92),(R u106 Z1758 106),(R (R (R Z3205 u110 110) u122 122) u128 128),(R u92 Z601 92)⟩,⟨Z812,(R u101 Z1999 101),Z3635,Z812⟩⟩,⟨⟨(R u1 Z100 1),Z1222,Z2425,(R Z4011 u124 124)⟩,⟨(R u65 Z447 65),Z1547,(R u120 Z2794 120),Z4133⟩,⟨Z697,Z1814,(R u64 Z3268 64),Z697⟩,⟨Z908,(R u120 Z2054 120),Z3756,Z908⟩⟩,⟨⟨Z158,Z1331,(R (R Z2485 u110 110) u128 128),Z4037⟩,⟨(R u106 Z503 106),Z1591,Z2858,Z4161⟩,⟨Z761,Z1870,Z3339,Z761⟩,⟨Z982,Z2170,Z3897,Z982⟩⟩,⟨⟨Z286,(R u92 Z1432 92),(R (R Z2618 u49 49) u59 59),Z4069⟩,⟨Z550,(R u101 (R u65 Z1692 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z550⟩,⟨Z787,(R u101 Z1937 101),Z3510,Z787⟩,⟨(R u21 Z1077 21),(R u106 Z2260 106),Z3928,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1170 85),Z2409,Z3966⟩,⟨(R Z349 u69 69),Z1533,(R u120 Z2686 120),Z4100⟩,⟨(R u92 Z611 92),Z1775,(R (R (R Z3210 u110 110) u122 122) u128 128),(R u92 Z611 92)⟩,⟨Z818,Z2029,Z3654,Z818⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1227 120),Z2429,Z4019⟩,⟨Z459,Z1560,Z2798,Z4139⟩,⟨Z714,(R Z1839 u44 44),(R u64 Z3276 64),Z714⟩,⟨Z927,(R u121 (R u106 Z2093 106) 121),Z3784,Z927⟩⟩,⟨⟨Z174,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2537 u81 81),(R Z4047 u124 124)⟩,⟨Z512,Z1597,(R u120 Z2901 120),Z512⟩,⟨Z773,(R u101 Z1891 101),Z3432,Z773⟩,⟨(R Z1013 u28 28),(R (R Z2195 u44 44) u59 59),Z3905,(R Z1013 u28 28)⟩⟩,⟨⟨Z293,(R (R u92 Z1444 92) u124 124),(R Z2642 u123 123),Z4074⟩,⟨Z556,Z1712,(R u58 (R u57 Z2951 57) 58),Z556⟩,⟨Z791,Z1958,Z3524,Z791⟩,⟨(R u85 Z1107 85),(R Z2274 u124 124),Z3935,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1187,Z2414,Z3972⟩,⟨Z400,Z1539,(R u101 (R u85 Z2736 85) 101),(R Z4111 u124 124)⟩,⟨Z648,Z1798,Z3257,Z648⟩,⟨Z823,(R u120 Z2045 120),Z3661,Z823⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R u64 Z2443 64),Z4024⟩,⟨(R u106 Z489 106),Z1582,(R u120 Z2838 120),Z4146⟩,⟨(R Z721 u110 110),(R Z1844 u44 44),Z3317,(R Z721 u110 110)⟩,⟨Z936,(R u121 Z2106 121),Z3830,Z936⟩⟩,⟨⟨Z182,(R u92 Z1375 92),(R Z2588 u122 122),Z4056⟩,⟨Z520,Z1606,(R (R u120 Z2910 120) u128 128),Z520⟩,⟨Z777,(R u101 Z1898 101),Z3439,Z777⟩,⟨(R u92 Z1030 92),(R Z2220 u123 123),Z3916,(R u92 Z1030 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2647,Z4079⟩,⟨Z560,(R Z1737 u42 42),(R u121 Z3132 121),Z560⟩,⟨Z796,(R u37 Z1971 37),Z3577,Z796⟩,⟨(R u85 Z1111 85),(R Z2325 u110 110),Z3940,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1216,Z2418,Z3980⟩,⟨Z404,Z1543,(R u120 Z2790 120),Z4125⟩,⟨(R Z665 u69 69),Z1808,(R (R Z3262 u123 123) u128 128),(R Z665 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2049 120),Z3716,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z139,(R (R Z1309 u25 25) u28 28),Z2468,Z4032⟩,⟨(R u106 Z498 106),Z1586,(R u120 Z2842 120),Z4153⟩,⟨Z749,Z1866,Z3325,Z749⟩,⟨Z967,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3875,Z967⟩⟩,⟨⟨Z192,(R u92 Z1423 92),(R Z2593 u122 122),Z4064⟩,⟨Z542,(R Z1656 u128 128),(R u121 Z2941 121),Z542⟩,⟨Z782,(R u37 Z1910 37),Z3467,Z782⟩,⟨(R u85 Z1062 85),(R u106 Z2251 106),Z3923,(R u85 Z1062 85)⟩⟩,⟨⟨Z331,(R u85 Z1493 85),Z2662,Z4086⟩,⟨(R (R Z588 u28 28) u44 44),(R u106 Z1753 106),(R u121 Z3144 121),(R (R Z588 u28 28) u44 44)⟩,⟨Z807,(R u101 Z1995 101),Z3616,Z807⟩,⟨(R u21 Z1142 21),Z2345,Z3946,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
