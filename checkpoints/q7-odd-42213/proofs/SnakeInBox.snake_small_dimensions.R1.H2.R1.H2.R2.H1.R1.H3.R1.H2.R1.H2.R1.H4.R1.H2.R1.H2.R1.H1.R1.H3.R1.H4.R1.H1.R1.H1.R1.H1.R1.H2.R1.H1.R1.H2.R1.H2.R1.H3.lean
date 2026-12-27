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
private def s2733470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551351017536) (lf 57349) (lf 57349)) (lf 10920940892388331929608) (lf 1062963875027648652) (lf 69826438225983)) (node (lf 6493974569610265067656) (lf 12953460881) (lf 123709622509769) (lf 3359031)) (node (lf 1261025489527685140) (lf 95509714816837451367415836) (lf 12986944728738600452128) (lf 3416479)) (node (lf 53328528744465) (lf 55530505183301) (lf 1958123) (lf 15771877406))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 1712209) (lf 3187075)) (node (lf 1220629) (lf 1499191) (lf 14967070931) (lf 3211591)) (node (lf 981886983952629915) (lf 1564735) (lf 125909316706469) (lf 125353990062096)) (node (lf 123708011454621) (lf 56630687948871) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (node (lf 13355901063) (lf 139652339056726) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 15101206673) (lf 3408153)) (node (lf 12147990677) (lf 1581239) (lf 69825498701911) (lf 3424599)) (node (lf 103914654638229) (lf 105015911309471) (lf 128108608413863) (lf 125354526933016)) (node (lf 125905692598437) (lf 57729259986953) (lf 130857723298000) (lf 12080144436))) (node (node (node (lf 110511187370117) (lf 16912449643) (lf 110511187370117) (lf 110511187370117)) (lf 35737416622097) (lf 52232641372183) (lf 3375401)) (node (lf 118207768879251) (lf 12819325083) (lf 140202699612375) (lf 3424615)) (node (lf 8191210140627843104918) (lf 11806492703664705601568) (lf 15638257865) (lf 123155772080156)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 1900760) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 11879653541) (lf 7449731143) (lf 14093889002892771967038)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 15101272265) (lf 3522871)) (node (lf 10805780631) (lf 139100906021045) (lf 123710025179345) (lf 3506559)) (node (lf 88521357631633) (lf 13758963909) (lf 16980484325) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 53331750363153) (lf 3260675)) (node (lf 29139004497941) (lf 170428463505430) (lf 16846119067) (lf 3424585)) (node (lf 33537051025429) (lf 35738356211743) (lf 1062977070778040516) (lf 85772107743256)) (node (lf 7084274890716363292816) (lf 127007486189767) (lf 16040911023) (lf 13087604776))) (node (node (node (lf 40133852209159) (lf 15772418144) (lf 40133852209159) (lf 40133852209159)) (lf 4228243495) (lf 1728659) (lf 3522841)) (node (lf 17044108140563) (lf 1581237) (lf 69825364451415) (lf 3178845)) (node (lf 846764701413228692) (lf 140200551833775) (lf 1071984270166999206) (lf 138548666662936)) (node (lf 810742502202318980) (lf 12101532526851584983048) (lf 129757943038128) (lf 123157382692916))) (node (node (node (lf 86321394720901) (lf 139654889193596) (lf 86321394720901) (lf 86321394720901)) (lf 11215841098488869093392) (lf 1540282755446259734) (lf 3522857)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 122609976598687) (lf 3309933)) (node (lf 1318945) (lf 12953575585) (lf 1908965) (lf 138548935098396)) (node (lf 100617059360903) (lf 1053962173398220994) (lf 17114816731) (lf 15772074038)))) (node (node (node (node (lf 106662426886276) (lf 15301640259) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 16040730831) (lf 140204511576254)) (node (lf 10134659219) (lf 33538661720085) (lf 14564270233) (lf 3408193)) (node (lf 1269787) (lf 139101174472877) (lf 123709958062240) (lf 92368640737296)) (node (lf 123705863954585) (lf 125907571875973) (lf 16980484269) (lf 13422362659))) (node (node (node (lf 2617319431) (lf 138551887888456) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 123709085573265) (lf 3449251)) (node (lf 10268876947) (lf 12819292339) (lf 68725987057741) (lf 3162443)) (node (lf 51131384569877) (lf 69823216672799) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 29140078370853) (lf 127007486173319) (lf 140203773452495) (lf 125355600674856))) (node (node (node (lf 40133852274697) (lf 15301697636) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 14564352197) (lf 3359007)) (node (lf 30238650343447) (lf 1581209) (lf 140202833862875) (lf 3375457)) (node (lf 86441664369572614550798358) (lf 9371810785588751548590) (lf 57731273498697) (lf 92369446043676)) (node (lf 1368103) (lf 119311039013061) (lf 1859795) (lf 15772057652))) (node (node (lf 918828892453707908) (lf 12953460911) (lf 999917878962176150) (lf 3309867)) (node (lf 118208171532423) (lf 68723839311931) (lf 8265145767599913156766) (lf 3309935)) (node (lf 53328528793625) (lf 1597507) (lf 15638241449) (lf 100066161770526)) (node (lf 1035927981128999046) (lf 5436448781) (lf 14020102025498287898684) (lf 13087801408)))) (node (node (node (node (lf 4630814725) (lf 876611) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 13893165199) (lf 70927023841345)) (node (lf 10403111059) (lf 12685058213) (lf 15101272217) (lf 3522881)) (node (lf 120407194837147) (lf 139100905971869) (lf 15504023779) (lf 9664225296)) (node (lf 88521223381137) (lf 1630279) (lf 9298226494919463764140) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 123709085556881) (lf 3383707)) (node (lf 10537345173) (lf 855784546461073558) (lf 1826911) (lf 3293515)) (node (lf 88521223397525) (lf 140200686117047) (lf 1612349146718330918) (lf 13087473688)) (node (lf 55528894308389) (lf 8486466154191170060422) (lf 16040960233) (lf 138549740404776))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 118761350267028) (lf 3211559)) (node (lf 47832447000599) (lf 12819341499) (lf 123710025162911) (lf 3539297)) (node (lf 87421577519247) (lf 1581121) (lf 15638257893) (lf 10469531676)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 1024101) (lf 12214362166))) (node (node (lf 96217938927759) (lf 12953460909) (lf 15101272279) (lf 3375413)) (node (lf 1253401) (lf 35738221912093) (lf 53332690051153) (lf 3449251)) (node (lf 53328528777241) (lf 1630403) (lf 15638012073) (lf 117658348077086)) (node (lf 26940786647049) (lf 15906513101) (lf 139105000063164) (lf 125357211287616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 5436465223) (lf 1720445434923434078)) (node (lf 7674566190327676371080) (lf 7084346957107568115856) (lf 15101272279) (lf 3424567)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 12987084341976450695200) (lf 3359103)) (node (lf 53330676293657) (lf 55530236715013) (lf 1925347) (lf 138549069316126))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 53331750412361) (lf 3195139)) (node (lf 15944596496403) (lf 34638307581975) (lf 16846151899) (lf 3227975)) (node (lf 981886983818403986) (lf 35738356244535) (lf 130307766132933) (lf 126453501706256)) (node (lf 123705863905425) (lf 56630687883271) (lf 13503584176538449985582) (lf 100066832859176))) (node (node (node (lf 13356032135) (lf 125359358771296) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 8265082710607389065360) (lf 3424537)) (node (lf 12147925125) (lf 1499305) (lf 53332690001951) (lf 3473751)) (node (lf 103914386137229) (lf 140200551866551) (lf 127008828350631) (lf 126454038577176)) (node (lf 125906229469349) (lf 57729796874249) (lf 130857723297968) (lf 13087703092))) (node (node (node (lf 92919001391241) (lf 16913358972) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 188022797295686) (lf 3424553)) (node (lf 87421443301511) (lf 16845889723) (lf 122610245099679) (lf 3457383)) (node (lf 8191210140627843104910) (lf 11806492703664705503264) (lf 15638257833) (lf 125354795368476)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 17114833147) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 15637749925) (lf 7449862223) (lf 140203773386943)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 1843417) (lf 3277117)) (node (lf 10805780629) (lf 139100906021021) (lf 123710025179297) (lf 3539327)) (node (lf 106113677910173) (lf 125907840344261) (lf 15906676941) (lf 12214255651))) (node (node (node (lf 7231862348606289805445) (lf 126457259802696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 12396576851988690042896) (lf 3293443)) (node (lf 29138736029701) (lf 170427993604118) (lf 1126021967331868826) (lf 3457353)) (node (lf 51131384569883) (lf 69823350956087) (lf 1062977070778040484) (lf 86871619387416)) (node (lf 303139) (lf 113812943986823) (lf 17114718415) (lf 109962437656616))) (node (node (node (lf 22541666164741) (lf 138553498501216) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14698602707) (lf 3375389)) (node (lf 30238247673875) (lf 1482921) (lf 69825364418639) (lf 3277149)) (node (lf 846764701413228684) (lf 140200551833759) (lf 1044962122311188646) (lf 139648178307096)) (node (lf 1026919682631073957) (lf 12101532530700077023240) (lf 2056419) (lf 125356405981236))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 1540282755446259734) (lf 3162411)) (node (lf 100615985488019) (lf 1548349) (lf 140202699579551) (lf 3211631)) (node (lf 35736342749213) (lf 12953559217) (lf 15638241481) (lf 139648446742556)) (node (lf 127005875364007) (lf 1679437) (lf 17114816699) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 14027448463) (lf 140203706269886)) (node (lf 10403094675) (lf 1387141674136010772) (lf 1777817) (lf 3440961)) (node (lf 32437673631771) (lf 139101174472861) (lf 123709957996704) (lf 98965710602256)) (node (lf 106113677910161) (lf 15369609413) (lf 15906480301) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 139651399532616) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14027448465) (lf 3482023)) (node (lf 10537312403) (lf 12819292327) (lf 53332555702301) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 1892455) (lf 100065759117336)) (node (lf 24741763391493) (lf 127008023044231) (lf 140203773452463) (lf 126455112319016))) (node (node (node (lf 40134926016521) (lf 15772450916) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 14564237461) (lf 3490079)) (node (lf 47830836387863) (lf 1384601) (lf 123710025195679) (lf 3440993)) (node (lf 86441664369572614550765582) (lf 9371810785588751548574) (lf 57731273498665) (lf 98966515908636)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 1859763) (lf 138550545711156))) (node (node (lf 9961593105863934074886) (lf 11879702673) (lf 972895731106496662) (lf 3326251)) (node (lf 118209782210711) (lf 35738221977645) (lf 9371954918371161129118) (lf 3342703)) (node (lf 35736342749201) (lf 565315) (lf 128108474212521) (lf 105563719991326)) (node (lf 1384489) (lf 6241755205) (lf 16980590828) (lf 109964048269376)))) (node (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 16040845519) (lf 70927023611969)) (node (lf 12013756563) (lf 12685058197) (lf 14564270233) (lf 3547567)) (node (lf 120407060603027) (lf 139100905906333) (lf 1053968771944571074) (lf 109960827043856)) (node (lf 123705863938201) (lf 47834058006599) (lf 1957999) (lf 1925155))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14027432081) (lf 3211535)) (node (lf 10268876933) (lf 12953510069) (lf 53332690034775) (lf 3342667)) (node (lf 86322065875085) (lf 106115691307167) (lf 1612345848116068390) (lf 109961363914776)) (node (lf 55528088969221) (lf 1646665) (lf 16040927409) (lf 139649252048936))) (node (node (node (lf 110511187370119) (lf 15772467302) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 14094467220) (lf 3227943)) (node (lf 47832446984211) (lf 12685107379) (lf 140202833862863) (lf 3391845)) (node (lf 122608365592731) (lf 70922862583857) (lf 15638257893) (lf 13087506460)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 1024053) (lf 13087719478))) (node (node (lf 113810124972175) (lf 11879686289) (lf 14564384969) (lf 3391797)) (node (lf 13745439023113) (lf 68723839311917) (lf 70925010329681) (lf 3187075)) (node (lf 35736342732817) (lf 1728707) (lf 893035) (lf 123155906297886)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 16980476092) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 7449747535) (lf 1720445434923434046)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 14564384969) (lf 3473719)) (node (lf 1261025489527685128) (lf 139101174472891) (lf 12987084341976450596896) (lf 3383707)) (node (lf 53330676293649) (lf 11953832472922519257092) (lf 2056427) (lf 139648580960286))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 53331750395977) (lf 3227907)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 14967070875) (lf 3375433)) (node (lf 981886983952621714) (lf 69823350956091) (lf 128108474179749) (lf 138548129792016)) (node (lf 123708011454617) (lf 98530627489893313900199942) (lf 17114718439) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 1761491) (lf 3473689)) (node (lf 6641530511650192507012) (lf 1499289) (lf 69825498701903) (lf 3490135)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 131407143297191) (lf 10201423896)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 130857723101360) (lf 109963242962996))) (node (node (node (lf 7379454317793297612932) (lf 17046683755) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416605713) (lf 188022797295638) (lf 3457321)) (node (lf 100615985504407) (lf 12550824091) (lf 140202699612319) (lf 3506535)) (node (lf 8191210140627843072142) (lf 11806492703664571285536) (lf 15638257865) (lf 126454307012636)) (node (lf 127005338443943) (lf 1925327) (lf 16980599003) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 14027448519) (lf 140204511707358)) (node (lf 1543675923) (lf 837769598330101906) (lf 15101272217) (lf 3350935)) (node (lf 10805780617) (lf 139101174472885) (lf 123710025113761) (lf 83572547584016)) (node (lf 123705863954589) (lf 15369576645) (lf 15906676909) (lf 12885426211))) (node (node (node (lf 1105927) (lf 13422649416) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14027448521) (lf 3326211)) (node (lf 10182836931262867980292) (lf 1396149973036613654) (lf 68725987057755) (lf 3490121)) (node (lf 33537319477269) (lf 69823350956079) (lf 1044961022799544484) (lf 10200834072)) (node (lf 319523) (lf 118210990497927) (lf 17114718383) (lf 117659019165736))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 14430134419) (lf 3391773)) (node (lf 47830433718291) (lf 1482905) (lf 69825364418591) (lf 3293533)) (node (lf 846763051944411276) (lf 140200551768223) (lf 1071984270166769830) (lf 86871887822876)) (node (lf 1026915284316102788) (lf 12101532530700077006856) (lf 2056403) (lf 126455917625396))) (node (node (lf 112710479126669) (lf 11879702697) (lf 122610110881991) (lf 3244331)) (node (lf 118209782145171) (lf 35738222026805) (lf 140202699514015) (lf 3244399)) (node (lf 18144022437905) (lf 12953559201) (lf 15638241449) (lf 92369580261406)) (node (lf 127005875298439) (lf 5436448837) (lf 16846119099) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 14966972615) (lf 1148555359906676926)) (node (lf 12013707411) (lf 12685058227) (lf 15101272265) (lf 3473729)) (node (lf 87421711769747) (lf 103915996946589) (lf 1013431976446263456) (lf 100065222246416)) (node (lf 123705863954577) (lf 15369543813) (lf 139104127590605) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14027432137) (lf 3514795)) (node (lf 12147925139) (lf 12819292311) (lf 68725987057693) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 140200686117051) (lf 61029808136231) (lf 105563317338136)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 131407143362735) (lf 11275165736))) (node (node (node (lf 40134926082057) (lf 138553766936676) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14497235140) (lf 3522847)) (node (lf 30238247673863) (lf 864791196094234776) (lf 123710025162959) (lf 3490145)) (node (lf 105014166282395) (lf 9371810785588751483038) (lf 57731273269289) (lf 100066027552796)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 1728691) (lf 139650057355316))) (node (node (lf 87420906365063) (lf 11879686313) (lf 999917878962077846) (lf 3178801)) (node (lf 118209782145159) (lf 35738221977629) (lf 9371950412022486253726) (lf 3482023)) (node (lf 53330676293663) (lf 581699) (lf 1908937) (lf 10603749406)) (node (lf 26940786663461) (lf 7315628109) (lf 139105000063164) (lf 117660629778496)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 128655344124076) (lf 14966972559) (lf 70926889394241)) (node (lf 14161240211) (lf 12148056213) (lf 1794139) (lf 3178821)) (node (lf 837756402579759250) (lf 7084401006900703232156) (lf 1876069) (lf 117657408552976)) (node (lf 106113677893777) (lf 56630687899719) (lf 69826438291535) (lf 16912449571))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 15101206729) (lf 3277077)) (node (lf 12147957909) (lf 12282405017) (lf 69825498701915) (lf 3178833)) (node (lf 103914386186389) (lf 140200686117039) (lf 128108608643271) (lf 117657945423896)) (node (lf 55528894275589) (lf 57729796874311) (lf 15906709713) (lf 100067638165556))) (node (node (node (lf 110512261111943) (lf 138553901154406) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 14497120404) (lf 3309863)) (node (lf 47832447049751) (lf 12685107355) (lf 123710025097375) (lf 3539301)) (node (lf 7010483411371519295630) (lf 11806208975238779502624) (lf 128108608659625) (lf 109961632350236)) (node (lf 56628540203047) (lf 1695949) (lf 827445) (lf 109963377180726))) (node (node (lf 927837191354310790) (lf 12953460905) (lf 1777879) (lf 3506485)) (node (lf 10330320810210796666888) (lf 68723839311901) (lf 53332689952801) (lf 3219847)) (node (lf 53330676293661) (lf 1859779) (lf 909419) (lf 125354929586206)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 2089087) (lf 12885778496))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 11342766217) (lf 6375989319) (lf 1720445434923302974)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 14564384921) (lf 3506487)) (node (lf 1261025489527668744) (lf 103916399665309) (lf 12987084341976316379168) (lf 3441023)) (node (lf 88521357631641) (lf 11953940561512599404548) (lf 13429788191944845393964) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 53331750395921) (lf 3252619)) (node (lf 15944596496389) (lf 170428463505446) (lf 14698569883) (lf 3408201)) (node (lf 1286173) (lf 35738356211759) (lf 130307497435301) (lf 139647641436176)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 16040911055) (lf 11274838056))) (node (node (node (lf 22541666164743) (lf 15033262176) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 1794259) (lf 3490073)) (node (lf 1237015) (lf 12953493673) (lf 69825498701855) (lf 3539287)) (node (lf 720662262378037388) (lf 105015642808479) (lf 1071984270166999238) (lf 15771828248)) (node (lf 125906229436549) (lf 12101424440460528091144) (lf 130857454665904) (lf 117659824472116))) (node (node (node (lf 1155085) (lf 17047576702) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 188022327394326) (lf 3506473)) (node (lf 118208171548823) (lf 16845856923) (lf 140202699579599) (lf 3539303)) (node (lf 8191210140077751713934) (lf 12953575601) (lf 15638257833) (lf 10469859356)) (node (lf 127005875314855) (lf 1794243) (lf 16980598971) (lf 12214689846)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 14966989007) (lf 140204511707326)) (node (lf 1812111379) (lf 1482805) (lf 1777865) (lf 3375425)) (node (lf 7969714099905612644488) (lf 106115557073053) (lf 123709958062288) (lf 86871082516496)) (node (lf 88521357598865) (lf 13490495621) (lf 16980484301) (lf 548899))) (node (node (node (lf 1006706695) (lf 15772221512) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 15101206735) (lf 3350935)) (node (lf 86321931657363) (lf 1396149973036613654) (lf 53332555816989) (lf 3539273)) (node (lf 51129505521685) (lf 69823350956063) (lf 1062975421309026468) (lf 92369177608216)) (node (lf 1351717) (lf 127008023109831) (lf 16040714415) (lf 123156577386536))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 14698569875) (lf 3522845)) (node (lf 17044108140551) (lf 1581225) (lf 123710025195735) (lf 3318163)) (node (lf 846764701413179532) (lf 7084410014100092207262) (lf 1908841) (lf 10469269532)) (node (lf 1026919682362613892) (lf 119311039013063) (lf 2056371) (lf 12080472116))) (node (node (lf 112711552966797) (lf 106114751783057) (lf 999917878962176198) (lf 3260715)) (node (lf 100615985488007) (lf 35738222026781) (lf 9371954918371161194702) (lf 3285391)) (node (lf 35736342749209) (lf 869299194305052832) (lf 15638241481) (lf 98966650126366)) (node (lf 819750800968704134) (lf 6241787981) (lf 2072701) (lf 12885450816)))) (node (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 16040714439) (lf 70927023841377)) (node (lf 14161191059) (lf 12148170901) (lf 123709622395033) (lf 3506497)) (node (lf 102815008792731) (lf 139100905971885) (lf 123709555343520) (lf 105562780467216)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 139104127590573) (lf 15301640227))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 15101206733) (lf 3547567)) (node (lf 86321931657349) (lf 12282290327) (lf 12839492372788972978204) (lf 3260747)) (node (lf 85837127663781805736230924) (lf 106115691372703) (lf 1612349146718330950) (lf 10201096216)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 15771959336))) (node (node (node (lf 84122371432583) (lf 139653278580836) (lf 84122371432583) (lf 84122371432583)) (lf 12819226767) (lf 14497235092) (lf 3178789)) (node (lf 47830433718279) (lf 1531963) (lf 140202833862871) (lf 3514795)) (node (lf 105014166282391) (lf 9371810785588483047582) (lf 57731139051561) (lf 105563585773596)) (node (lf 30239321546759) (lf 8560262142083443769480) (lf 137454121795762) (lf 105565330604086))) (node (node (lf 96216999387271) (lf 106114751766673) (lf 999917328870719638) (lf 3244337)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 1843297) (lf 3252619)) (node (lf 35736342732825) (lf 1614019) (lf 1908905) (lf 109961766567966)) (node (lf 57727649128487) (lf 14027432133) (lf 16980590780) (lf 123158187999296)))) (node (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 8781650092566125265038) (lf 3162371)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 6241869851) (lf 3342661)) (node (lf 981871590655615122) (lf 9298023808194401697964) (lf 13134568226422339960868) (lf 123154966773776)) (node (lf 123705863938193) (lf 47833655336967) (lf 69826438291503) (lf 17046683683))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 14027399313) (lf 3375385)) (node (lf 10537312389) (lf 1499317) (lf 53332690001999) (lf 3359063)) (node (lf 103914386186381) (lf 140200686117023) (lf 131407277777095) (lf 123155503644696)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 15906709681) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 1761367) (lf 3326247)) (node (lf 87421443301523) (lf 12819325107) (lf 140202833862815) (lf 3359079)) (node (lf 8191075032088930599054) (lf 11806492703664705601584) (lf 1908967) (lf 117658213859356)) (node (lf 56628540137479) (lf 1679555) (lf 1908953) (lf 117659958689846))) (node (node (lf 44533509398537) (lf 11879653521) (lf 14564384921) (lf 3522869)) (node (lf 10330320810210796666888) (lf 68723570810909) (lf 70925010313297) (lf 3391869)) (node (lf 35736342700049) (lf 1613893) (lf 1941739) (lf 126454441230366)) (node (lf 10920940888539839889416) (lf 15906480269) (lf 70927023726687) (lf 15772155968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4a435c39d08c5 0x21be321886d8df2 0x8cc0a248718a06 0xcf410e48738462) (w 0x1c0436d4335866a 0x18e435f8468867b 0x130c36dc1050c7e 0x21de261846890eb)) (q (w 0x1a9443cc7050d7d 0x18cc371853a90f7 0x76423486338d86 0x1a0243ec39d0aaa) (w 0x220631f887f8e0a 0x221608088838552 0x53237fc7010dfd 0x12c001488787fa))) (q (q (w 0x3640804889808e 0x22362e6860c9117 0x115c2c48027072d 0x111c2f285f308aa) (w 0x224643c863e911f 0x2256082889388ca 0x1b0431887070c0d 0x17cc2e684568c63)) (q (w 0x226606e82a8912f 0x11c244dc5e30be5 0x1c14381489d81ce 0x228606e8466913f) (w 0x1334451c63108c9 0xe3c22c48a581ba 0x34c43b48a78186 0x22a616987a490ef)))) (q (q (q (w 0x22ae3e9889b0fa9 0x212c40081970f05 0xccc19d821c915b 0x22c624787c4915f) (w 0x1cea459c48f0fe5 0x193245ac493091e 0x178c2fb464d8e02 0x1a463808690916f)) (q (w 0x226a454c2d11151 0x1bf435948b98b12 0x1b4231dc3db0c76 0x22f638188bb8e0a) (w 0xc5c2fb48bf8a0a 0xd3410e48c18bc6 0x111427584709187 0x23163e3876f0faa))) (q (q (w 0x1b0a463c33f0c21 0x14a2464c6e30dea 0x15cc29448cb8b12 0x22ee45d86be919b) (w 0x1b5c36a48cf88c6 0x1414468c6970dab 0xd74348867a91a7 0xb3c39a46918526)) (q (w 0x11c2454c8a90e5e 0x18d438448d589b2 0x23661c4845491af 0x236e16682d30f41) (w 0x181a46ec5e30be9 0x1c1434748df8656 0x238e43f868e91c3 0x126c3e248e5854e))))) (q (q (q (q (w 0x23a61c4845c91cf 0x145a475c18702bd 0x2f43d048ed887a 0x23c62c485fa91df) (w 0xf6c33886cf0d71 0x2d400848f3841e 0x23de17585f691eb 0x19ce107862f0ce5)) (q (w 0x17da47cc44508ad 0x179c10e48fb8632 0x2276275889c91fb 0xd8a47fc187021d) (w 0x19ea480c50511a2 0x163c2fd49038e02 0xeb61d68472920b 0x1c0a1a1c3430439))) (q (q (w 0x23861b1870391c2 0x241e3e481a50f7d 0x11d2484c1910a21 0x1c1436f490b89b2) (w 0x19c6338820e921b 0x243e0c884df0a29 0x244631c86bf08c9 0x238c1b049138da2)) (q (w 0x245e2ec8828922b 0x23d248cc5dd1051 0x23a41f448f58186 0x23d647a8457088e) (w 0xa9248dc2970bad 0x17643a042a591c6 0x247e15f8732923b 0xb343de49218e62)))) (q (q (q (w 0x1d22490c921058a 0xcac15349238bb6 0x249e3478360924b 0x24a61958915054d) (w 0x24ae33186f90d25 0x1054496c4a509dd 0x1b1a497c16502ba 0x24c6344846b0c6e)) (q (w 0x23d2499c5ed0bad 0x123c2f048f5891e 0x24de2ee8740926b 0x1caa49cc5411269) (w 0x1b14231493b82ea 0xa9c49ec6870c6a 0x1b0249fc32b0982 0x15042f046c18df2))) (q (q (w 0x1ca417a83649283 0x250e0b2818902d2 0x25160ba832f06c5 0x118a4a1c9430e56) (w 0x1a3c4a3c6390d7e 0x97411782831286 0x13041ac85c70b82 0x1aa637c86a89287)) (q (w 0x252e1e589498da6 0xacc4a1494d8a0a 0x1ccc15b82c303d6 0x250e0e8893f1242) (w 0x94c0f782050b8d 0x250c3a586130566 0x253e2f1860c9287 0x186c30e874b0e92)))))) (q (q (q (q (q (w 0x1be434149439286 0x1a0e30382a70e0e 0x7bc4a8c24f0b8d 0x22a439a81f30582) (w 0x14c38649439286 0x255618b821c92a7 0x25524abc6f90cc5 0x10544a149558612)) (q (w 0x1cf41da8419081a 0xde449c894108fa 0x15142a080430732 0x250626084629273) (w 0x14aa4a1c1190955 0xc6c10e49598b2a 0xb841a8495b8616 0x18b24aec16502be))) (q (q (w 0xa242eb462d8c5e 0x257e36b86c48c5f 0x17942eb49618d0e 0x25961e785c692c7) (w 0x1a1c1534967876a 0xd8231ac6c50c6a 0x140a362c50311a2 0x162c29448cf919e)) (q (w 0x10342c983e892d3 0x25ae1bc85c70b86 0x8bc2e0496d840a 0x25c610e896f8b8e) (w 0x17824b9c2cf069d 0x17824bac61308da 0xb7c2eb497788fa 0x94c167834f05bf)))) (q (q (q (w 0x183420a84f10942 0x25e6021825303de 0x7bc4bc85eb12e5 0x8724b9c04304a6) (w 0x7bc2c285e912da 0x25942f0496d8086 0x10541da820512f3 0x25cc1a2896d0c1a)) (q (w 0x13dc1bc825303de 0x7ba4b6c45f0086 0x25944b9c24f040a 0x184c20a83b50bc2) (w 0x117c021837912da 0x8bc1e785c092db 0xed410e85e112f2 0x183c20a85850bd6))) (q (q (w 0xacc1bc83cf8c26 0x10c22f896d03d6 0x25b62a185450a82 0x93c4bcc5eb0439) (w 0x10542e3896f0c1a 0x20f424783b5081a 0xde44b685e112ee 0x25b62a285410086)) (q (w 0x7bc15f85db0f8d 0x10344a885c7040a 0x10c1bc848f076a 0x25462a085e10a8a) (w 0x11a44bdc9610555 0x10342e3497d81b2 0x25944c0c3b512ff 0xb040f7824f12cb))))) (q (q (q (q (w 0x25924c1c04306f2 0x7bc127896586f2 0x24bc3b949858086 0x261e27b816902e2) (w 0x192a43ac0d310e9 0xbfc099846310f2 0x45c3ab80a9096a 0x21d43b981670222)) (q (w 0x10544b7821d130e 0x1541da8419081a 0x22cc3d287bf091e 0x17841cc83790ffe) (w 0x1c640c487588267 0x25c608b89708c97 0xbdc2e3825d06c9 0x140c25a89710ea6))) (q (q (w 0x59c4a3868f0da2 0xed41f2840d082a 0x251e1cc83790776 0x21d24b8c5db1161) (w 0x26263d0876f00aa 0x251a4c5c1830bb6 0xeec1da898b0832 0xafc099818312e2)) (q (w 0x26140f582b3056e 0xe641bc86170982 0x17844a889830086 0x1f52099c5410a8a) (w 0x93c0f782bf0bb6 0x1b5c35649478b8e 0xed420689468d5b 0x10c1bc8133091e)))) (q (q (q (w 0x4ce2a085e10a8a 0x10c099820512c9 0x4ce2a085e10a8a 0x19224a3c2fd1251) (w 0x25dc09946498c6e 0x4ce4b689390a82 0x254631386250005 0x1662438c871020d)) (q (w 0x16662e185c707f2 0x5824b6c5570791 0x13c0824971822e 0x262e22589329307) (w 0x1bca4c6c05512d9 0x1543ae498f8ce6 0x21b433149918ea2 0x19a631b86688cc7))) (q (q (w 0xa9c344c6370d11 0x264e0f2821c90db 0x141a31bc6370cfd 0x19b4107467f9292) (w 0x265602a83c88cdb 0x87235ac6b507b5 0x18ba183c315060e 0x81410e81ef0bce)) (q (w 0x265e2e3896f049e 0x26662f484e51285 0x19024cdc5890a55 0x72a33dc67b0e02) (w 0x22a380c2990462 0x1bd4355499d8312 0xa324cfc6450d57 0x267c083409b8136))))))) (q (q (q (q (q (q (w 0x18e434089249343 0x60c28286d11347 0x269e034814e934b 0x1c424d4c69306c5) (w 0x141a4d5c05500a2 0x22224d6c10710de 0x14aa4d7c6270c4a 0x34415649b18b2e)) (q (w 0x60c0bc87569367 0x26de4408104936b 0x187e310861f0005 0x364310c97b08cd) (w 0x19924ddc7eb1373 0x224423346658dea 0x3644dfc88b137b 0x270e0bc85029383))) (q (q (w 0x4124bcc58512f1 0x222400189c581aa 0x21d2312c6270c4a 0x1be4321462782e2) (w 0xab2444c6930c87 0x178c30749c78652 0x1fd416087de9393 0x273606987709397)) (q (w 0xed24c2c47d1309 0x27461bc89cf891e 0x26124e9c97f12ee 0x17842a281e503d6) (w 0x8e418e49858a82 0x17dc2f9895b05ba 0x1684192898e93ab 0x263e3018607049a)))) (q (q (q (w 0x259622f89650bc1 0x275e2a285410086 0x1df24ecc04d020d 0x15443a89db8bba) (w 0x2a434849899312 0x1d7419781b90d23 0x22c441987771052 0x59c175895b1312)) (q (w 0x16242e689d50bee 0x272415b85c1132e 0x60c12e81ef0566 0x18e434783649313) (w 0x25042fb86bf05d6 0x1eec30d89970b9a 0x106420684151312 0xe641bc83b507ca))) (q (q (w 0x7bc15989c908be 0x123c0c1825d0086 0xafc2f089390a86 0x1504021898503de) (w 0x59a1f2c9d70a8a 0x21d42e6877313aa 0x103420a8987132e 0x123c02a83b50832)) (q (w 0xf9445987ff0f4a 0xafc15b82b31392 0x10c1cc837903de 0x178449c85430a8a) (w 0xf9622f89850a82 0x10c1f2820512c9 0x274a1f2c5410a8a 0x17842a28043040a))))) (q (q (q (q (w 0xcbc34849658a82 0x256c0dc87790ebe 0x17dc41b816705d6 0x17042e6858913aa) (w 0x10544bf825d132e 0x21040c18419081a 0x1eb44e8883d0f8e 0xacc4e4847d0fea)) (q (w 0x25940f782bf056e 0x1514021898507ca 0x15042f089390a86 0x25cc4e985e082cf) (w 0x150402181670582 0x1afc4a041678a8a 0x150e098850287cb 0x1ac348c189029d))) (q (q (w 0xde41d488f48d7f 0x11f447c48f58086 0x26161bc83b512cb 0x14b21f2c70507c9) (w 0x15044bb4987872a 0x15142a0897e9313 0x93c0218379076a 0x23d610c88f51312)) (q (w 0x25fe1b288890209 0x7ba4c4c0550209 0x10c16588f5057e 0x265e055810691eb) (w 0x27460dc855703fd 0x18e631c86810555 0x4540a449d381a2 0x275e45d850493ab)))) (q (q (q (w 0x267c08249dd88d2 0x277e0698776933f 0x18fa4f0c39508b9 0x177442a49e387ca) (w 0x1ddc02a876c93cb 0x1eb426087ba93cf 0x2cc08a809e93d3 0x20fc0e889ba813f)) (q (w 0x2a44f181069377 0x1e0c0b281890ed2 0x171c4b788750506 0x184c02a818310d2) (w 0xacc15b87b91002 0x26ec16181eb0582 0x4cc3e9883f1062 0x103420c83af0752))) (q (q (w 0x15142a08399082a 0x4ce47a81671272 0xde42f08977139d 0x1504021813302cf) (w 0xade46885068267 0x198243ac05f0105 0x1a0634088f58e0a 0x522452c3311149)) (q (w 0x99c39249398232 0x26ee02283ca92df 0x11c24e7c49b0769 0xb942eb49e3888a) (w 0x1a443a49eb85ce 0xc7e16e831e90eb 0x119a4f6c26706c9 0x7ba4f7c2af12c2)))))) (q (q (q (q (q (w 0x4cc02189f185a6 0x27d6162813293e7 0x17824fbc4930bc1 0x25d43098415139e) (w 0x126c4c049cf86f2 0x10c2f08379090e 0x4cc4fa89f3049e 0x1782099c5410a8a)) (q (w 0x126e426824f8932 0x273c12982c513e1 0x178224dc0430936 0x25d4309841512ce) (w 0x25cc1bc81ef04a6 0x25ac4bc49678086 0xd8a4b5c5850bd2 0x12542f042a5854a))) (q (q (w 0x183420a83b51303 0x25cc4b381e512d6 0x10c1bc85450a82 0x1f844be8834939f) (w 0x183425c89cf0e7e 0x25cc1cc81d112d6 0x4cc4b381e50086 0x17824b3c5410a8a)) (q (w 0x25dc4b3496b8906 0x25d41e749678a82 0xde44b381eb0566 0xace2a285410086) (w 0x21341e7c48b0bc1 0x150424d82b312cf 0x181a159c1330a8a 0x170a24dc4cd065e)))) (q (q (q (w 0x26ca2a0c5c707f2 0x8022a2c0d1136e 0x1334234497580aa 0x28407f49cf873a) (w 0x27c603c808881ff 0x181a37cc6f90e0d 0xd5246bc64711ae 0x152a1aac2110426)) (q (w 0x11ca4f9c55b0a32 0x1c6a285c4770a16 0x87238dc055009e 0x1842181c303061e) (w 0x167c47949f589be 0x21ec1e449f98b3a 0x37434282ae93f7 0x15d441742af8662))) (q (q (w 0x1b8637c86e093fb 0x1b8a37cc5690fc5 0x10bc28a46e38dea 0x10bc26a85148deb) (w 0x1b7e47a86de93ff 0x152a47ac07904b5 0x14ea500c1d10732 0x45c1744a038732)) (q (w 0x278e23c89e2940b 0x183a503c5890be9 0x16943064a098b96 0x18b631680029417) (w 0xf32506c4d708e9 0xe744f74a0f80a6 0x284e03c81649423 0x11c21a1c3490685))))) (q (q (q (q (w 0x257c2354a1589ae 0x1a6c34c4a178e12 0x1426284860c8d33 0x183a50cc39d0a75) (w 0xc1410e4a1b92f2 0x14642a343058622 0x195634d8654943b 0x287e3f582fd0ea9)) (q (w 0x184c30885ad12f1 0x217417e87649443 0x20c417e875c9447 0x289e1908610944b) (w 0x238624d832f11c1 0x1842461c8c31441 0x28a64bc821d068a 0x28ae01082330399))) (q (q (w 0xeda2dbc5810b6d 0xdf428d43b786f2 0xed61bc83b48a37 0xee21cbc377072d) (w 0xb9404d43b986f2 0xb962bd85868137 0x7820f1c1ad03c5 0xdcc1c341e1835a)) (q (w 0xe961ba83a4870f 0x168a1d3c375074d 0xdcc1c2457b8afa 0x161e2be85a0870b) (w 0x21d20dfc1ab037d 0x154450c45a18332 0x21d606989ce8b47 0x223a4e7c0dd138d)))) (q (q (q (w 0x186c4d243e787ce 0x269630c8928911f 0xa4fcc57d13f1 0x188c001462b8c56) (w 0xe31480028c47 0x83a314c66b041d 0x1ac41ed420f8cde 0x19be35983da8cd7)) (q (w 0xf6a358c6b707b5 0x1aec1ed46b38d72 0x1946382865087b7 0x194a323c6d70c8d) (w 0x1a6c32746538dae 0x18a637d86288c9f 0x188a335c6fb0cd5 0x1bf433746238dfa))) (q (q (w 0x196e37b865a8cdf 0xa34dc6f70d45 0x1bbc10740038dde 0x1a8e37786b0841f) (w 0x18aa358c6cf0d99 0x1b3c359462b8d9e 0x197e346865e8d67 0x421bdc37b0021)) (q (w 0xdc4008437786ee 0xde61bc801086e3 0x421bec37d0021 0x1ea400843df87be) (w 0x1ade40980108d1b 0x4235cc8070021 0x207c00846bb8fe2 0x1b3e41180108d9b)))))))) (q (q (q (q (q (q (q (w 0x4236bc80b0021 0x205c00846ef8fb6 0x1bee39c80108def 0x4237ec80f0021) (w 0x1d6c00847058f86 0x3e00783e88023 0xfa2004c00907d1 0x186424d400d801a)) (q (w 0xf9e1f083e687d3 0xdea39cc61911c1 0x16ac3adc00d0012 0xd723d4c449111a) (w 0x1f0e194889911c6 0x163c3d484db0eb5 0x225c22484470afe 0xe3c1bd475b88ae))) (q (q (w 0x1ea622b845d0892 0x1f6e2b5838d07b1 0xaa23f8c3291131 0x202e38588078d12) (w 0x17242f382750639 0x15b42c485fb0be6 0x204e1988898901f 0x205e05880bb0d19)) (q (w 0x207e3e2839d0f99 0x253c3088259069d 0xca43f648238bc6 0xbf43a948e1865e) (w 0x10bc2874a1985ee 0x1ddc19487dc945b 0x1f0e17a87c2945f 0x202518c0c708e5)))) (q (q (q (w 0xf32519c25104ae 0x8bc47e467f8cfe 0x1842117c5fb0bee 0x9bc10e48fd8bc6) (w 0x32c4a8427784ee 0x28de25e8606946b 0x41a51cc5cd08e5 0x76429c4a3b814e)) (q (w 0x28161438a04947b 0x28fe08282a30401 0x29060d681ab03f9 0x1794271844b1285) (w 0x19a43248a3e9487 0x12c023862c947f 0x291e45e8502948b 0x18b4524c0cb0551))) (q (q (w 0x80c10081bb03ae 0x140a522ca49148a 0xcfc3b84a4b897a 0xce43c24a4d8fda) (w 0x17da19bca4d066e 0x83c34543398bce 0xc31e420f8602 0x5405680d50007)) (q (w 0x41c08282031492 0x19a43248689147e 0x18f62578a4a8603 0x1aea038c3fd00e1) (w 0x28c080468b8186 0x26bc3364a4b8196 0xd8c1918327147e 0x290434c836505f2))))) (q (q (q (q (w 0x26be3248a4b0cd2 0xdc251fc1d90a75 0x2912526c0b50186 0x181a522c6890cd2) (w 0x115a527c46f0972 0x30c22b4a518182 0x2956051862a94a7 0x24006800f0d75)) (q (w 0x2400686ce94af 0xcfc1b74a5990ce 0x28d606a8a3494b7 0xaa2518ca310209) (w 0x19540a84a5d81a2 0x181a530c70b14bf 0x8c1cb4a63913e 0x3040a7845b07fa))) (q (q (w 0xeb607883ac94cb 0x299e12182470c09 0x29a612182470c11 0x180a52dc18b14b5) (w 0x18a433a4a6b8b0e 0x10ac33586bc8c53 0x19d61a388f48857 0x263235ec34b11f9)) (q (w 0x7fa47ac37506e6 0x2b2536c1ad0356 0x13ac40140038006 0x102c29b40ad8ee6) (w 0x1541c24407880e 0x18b4001869f020e 0x414046862c870b 0x7e60fc81bb020e)))) (q (q (q (w 0x1e0a33bc9510ced 0x7fa537c86909d6 0x108c35a4a7180aa 0x1b2c05184b694e7) (w 0x29d635a86a312a2 0x29de14f85cf0bed 0x54a53cc57d0c05 0x1e0a122c243048a)) (q (w 0x1541e54a7b8696 0x1414202860294fb 0xc941b04a7f898a 0x23604680029503) (w 0x2712541c02906ed 0x540ff49c5808e 0x3c00686b6950b 0x12c1014a878012))) (q (q (w 0xd40464a898376 0x29041008105020e 0x2a2e33282009483 0x492546c5a50a99) (w 0x19a45204a8f8316 0x1ffc52b4a918c92 0x2a4e06882aa94af 0x21a54ac5ab129d)) (q (w 0xdba54bc07b0866 0xcfc0c58a2104f2 0x2a6e37985869533 0x2a0254ec86f0209) (w 0x98c3384a8185e2 0x7ac2a44a9f84be 0x3436b4aa18b52 0x2a8e41e800f0012)))))) (q (q (q (q (q (w 0x252628289490799 0x802531ca630d1d 0x2902552c3631256 0xe0c3248669135e) (w 0x154283867f0db2 0x74c1938aa4935f 0x2a9e45e88de9483 0xd82554c0b508ad)) (q (w 0x252c2834aab8d32 0xcb417c86709297 0x2ab61b18365064a 0x29d2557ca6306c1) (w 0x41c5448201006a 0x1a4c3218957020a 0x1acc36484b7155a 0xd602a85570cd6))) (q (q (w 0x19ae47983250c0d 0xd82364c58f0be5 0x2682544c6430d26 0x292431249a18142) (w 0xe0434486490d6a 0x141c33f86d90706 0x237a312c0550aae 0x22240834aad913e)) (q (w 0x2ace44f86089563 0x2ad61b187030c11 0x182255bc5e70bf1 0xaa255cca3d0dc2) (w 0x3444cf4abb90fe 0x1b7c1004abd879a 0x9c419a8a1a957f 0x27141d34a1b84f2)))) (q (q (q (w 0x19244868a3d0d36 0x1b6436886010d6a 0x19fc28386250702 0x131402a85571296) (w 0x1b7c0ff4601897a 0x2b0644181048c4b 0x7fa561c5910bf5 0x3445604ac583b2)) (q (w 0x26dc1564ac78662 0x2b2643686e6936f 0x2b2e140819306dd 0x154c51e84090a75) (w 0x1a245494acd83b2 0x274c31f4a938dce 0x166c30149d383b2 0x151c12a821c959f))) (q (q (w 0x16442e585e70a96 0x2362568c5fb0bee 0x2ada46cc44508f6 0x9cc2df821d12aa) (w 0x1ec219808504f6 0x1764418898512ee 0x1ae406184590046 0x11bc0208aa901ee)) (q (w 0x20a4222847d08e2 0x291c3034985905e 0x253c12c8a28948f 0x2922569c8c111fa) (w 0x3e44c24ad59102 0x261602a871b008a 0x191c3508a4b0c45 0x14ec5668687074a))))) (q (q (q (q (w 0x20ac0ec8a93055a 0x25dc4c8854f0abe 0x7cc222847d14a2 0x20143c880470096) (w 0x279c51780d100aa 0xe9602a87dd03e6 0x10ae25784b30855 0x243444f8a03149d)) (q (w 0x167421585030da2 0x20ac0ec8ab9111e 0x25dc4c8854f0abe 0x7cc222847d14a2) (w 0x201430d832b009e 0x13ac4198055105a 0x1f744c284b9074a 0x1543f98829057e))) (q (q (w 0x10ae15f87dc874b 0x17d2350c5a90a99 0x223e10e89550b22 0x11c4237804101ed) (w 0x2616222847d1552 0xf224c8c2bf01f2 0x30c355845906fe 0xe6408283790c8a)) (q (w 0x11c423780c701e2 0x279e222847d1552 0xafc3f185571322 0x2a0a4c8c3a50856) (w 0x241cb4a03801a 0x176446e87ea9497 0x292c1fd84570536 0x1f8c27084e708aa)))) (q (q (q (w 0x293e222847d0fd2 0x2a0e3f185d90fd5 0x1c2c20a86491461 0x12e4251860709e6) (w 0x175c14a85f69463 0x25dc2af851b1462 0x1fb4470861b1506 0x1f5c27b8771149e)) (q (w 0xa5623e84450fd2 0xa6c37789050019 0x13a454184570186 0x11f4554829509c6) (w 0x264415f87e9088a 0x279c4154295874a 0x184c19082ad03b2 0x153c2af83b70b56))) (q (q (w 0x2614078846f12ee 0x18fc43f80f90542 0x11f423880c7020a 0x155c4f34991888a) (w 0xcac1544a319066 0xa844c28a31149f 0x41431f887f01f2 0x111423e8471018e)) (q (w 0xab40fb83629507 0x20a442b89e70656 0x3e415089851506 0x190c349863f10fe) (w 0x11f423880c7020a 0x28c442b41f7888a 0x26144c881f70c36 0x15220fbc2a101f2))))))) (q (q (q (q (q (q (w 0x157c2d2860d0b96 0x186c26386069323 0x18342e585469463 0x157c4c885a50266) (w 0x2a0e34486e69323 0x18342cd8ac90a71 0xc1c1a68a209527 0x12f43594ab9862a)) (q (w 0x7e40ff4acd898a 0x19243348a45138a 0x271612f8a4083f3 0x1ad2520c8810559) (w 0x1a0c522c4c5097a 0x186c1c18381146a 0x1aba56bc32b136e 0x155c21283cd10da))) (q (q (w 0x24a2436cad70656 0x1b7428f82e5044e 0x1ba451a81f90376 0x21b45668a4507b6) (w 0x186c2ab84c5097a 0x1a0c56b832b136e 0x4120fcc61b0656 0x89e51a895115aa)) (q (w 0x292408385430709 0x1a2432486d506c2 0xb9638587090d32 0x1ad420484231299) (w 0x29141728a370c12 0x155c1c18381044e 0x1812113c32b0c36 0xe9c4c686a5113e)))) (q (q (q (w 0x2914378869b0b0e 0x1314195861b159a 0xcf40fa851e85cb 0xfd435786a70602) (w 0x109430083cd0966 0x155c30d89c505ca 0x7e40eb822703b2 0x23cc31e820e83eb)) (q (w 0x87438482d70daa 0x16442cd85a90c12 0x88c12e85c90b8e 0x83e30d836106c6) (w 0x1fcc2ab89e71309 0xe9407c81f70ff2 0xd720fbc2950542 0x3c52c42239256))) (q (q (w 0x2acc36842d790ce 0xc0623e845485cb 0xe161bf833d888a 0xe9e51784eb1065) (w 0xa6c45b85d914dd 0xfd623e844508ae 0x11cc355839912d9 0x147e08380f10c8a)) (q (w 0x292c05080c307be 0x1e1427184e908ae 0x2aa41d383f510ce 0xca4222847d067a) (w 0x115a1d3c2a10656 0x20cc1cc898d1342 0x111423e83f508e6 0x18062ec81f88a87))))) (q (q (q (q (w 0x18fc08380a112c9 0x31c06885431346 0xe161c283a7136e 0xca442b84eb0ef9) (w 0x268c31f43a78656 0x215c22b80a1020e 0x26dc068877d09d6 0xe14222847d074e)) (q (w 0x217c275877e870b 0xcac19489770abe 0x150e2af8976874f 0xd84281812b0ec9) (w 0x1a4c36980c102a2 0x18fc32184570ca2 0x25dc068855f020a 0x11f422284b907ea))) (q (q (w 0x4ac2a1885e8257 0x150c427412b874e 0x1764418412b8256 0x28446b810687eb) (w 0x4ac222847d08ae 0xe140ec83a70972 0x178c48d84568257 0x217c42d885d0a36)) (q (w 0x111423e89770abe 0x764095861d0c36 0x274c3fd412b870a 0x3444bb81050abe) (w 0xe644c640ad815a 0x147c34543858d56 0x2b1c3b984570142 0x1fcc3fc833d06fe)))) (q (q (q (w 0x2b4222847d1552 0x7dc14a83a50256 0x4ae1948544815b 0x24120fbc8d10a05) (w 0x2afc29d42958632 0x3f21d2c55303b2 0x141a1d3c6870c8e 0x12d42814427884e)) (q (w 0x9e4138821c8a3f 0x2b616480ac8a8b 0x1a2e083886f0a09 0x4234dc0c112c9) (w 0x26d2008c0c10186 0x2b605682c90d36 0x51614f8a2b0289 0x229a34dcabb0d1d))) (q (q (w 0x2d400846a7888a 0x1b4e1958aba8023 0x152c2a3825503dd 0x9562ec886283df) (w 0x146a36ec6431351 0x76415246e98b06 0x21b605a84588de3 0x1782468c0c70559)) (q (w 0x121624288d78aea 0x22f430140ad815a 0x18ec03948bd8a06 0x10a42118425093a) (w 0xe6420a83cb09e2 0x169425c854d02a6 0x194435588391322 0x7440ec81d303ae)))))) (q (q (q (q (q (w 0x4144db863f0c8a 0x13dc3bc80d10652 0x1540c1883b1012 0x8741a2860e80e7) (w 0x74e13d827312f2 0xe0c36c84b51521 0x18744a48505135e 0x12762ab80550306)) (q (w 0x23044e4834d0505 0x1c74214849d107e 0x2a8c2a0825d03a6 0x169425c84ed09ca) (w 0x20f40f9828f1322 0x1f7c039883b1012 0x12763fa8557057e 0x20fa31dca271525))) (q (q (w 0x194605688370bb2 0x226a31dc5e30c75 0x1394551891b8b1e 0x764328863b09da) (w 0x1f7c039849d1072 0x20942ab87f5057e 0x21a039c0ad106e 0x183a24ec27300f2)) (q (w 0x183a31dc5ad069a 0x25541a288dd0b72 0x4ac3bc863b111e 0x178c15f87df03b2) (w 0x20f42af88390ca2 0x209403980550306 0x20da039c0ad0fea 0xd24b6c0ad0bb2)))) (q (q (q (w 0x28dc335850304c6 0x1a3c34b889f0daa 0x10842118425041e 0x75c41c82271292) (w 0x20f40fa81f903b2 0x20fc41d88090f26 0x155c30d8055138a 0x1f7c1958183106e)) (q (w 0x2094147896d057e 0x2b43fa80731082 0x2b415f87de806b 0x75c0ec860083af) (w 0x1e4c01a855f1072 0x1540c1883b1012 0x1cc4208837104a 0x171a01ac0ad0fea))) (q (q (w 0x175414f407383a6 0x24d401a41d39456 0x1de201ac0350aea 0xb2401a41d781a2) (w 0x34419482a883eb 0x83e1cc846e83f3 0x1412113c3fb072d 0xca40a94407880e)) (q (w 0x18a4134415381a2 0x101420185368c03 0x1bac2bd4403880e 0xdcc1e28804880b) (w 0x6c043440786ea 0x9941b2401b8112 0x996270846e810f 0x15222bdc0d1138d))))) (q (q (q (q (w 0x17f42a382b38566 0x14fc20b83b68c53 0x60421485048a7f 0xd4c10b83569077) (w 0xd5e2c485f286a7 0x16f42f9496d8bca 0x26862d28a1a930b 0x140a4d1c2dd0245)) (q (w 0x16c1bd49139226 0x11c420a83b680b7 0x113622689a988e6 0x26be2c681c50a55) (w 0x4ce2a381330a91 0x14aa4e2c34d0c21 0x146429449c78a32 0x3bc34649d38ab6))) (q (q (w 0x111423940ef81d6 0x30c05a868c93cf 0x7b60f689f2944f 0x4ca51ac313116d) (w 0x18b2522c55b0a32 0xf6c23280cd01ae 0x11a4464853694b3 0x2a46222845494df)) (q (w 0x119a549c47911f1 0x1b843024aa990f2 0x2afe11580809567 0x2b1e25684bb1225) (w 0x119a56ac1ad054d 0x14438c4ad781b2 0x108422083c715b3 0x41256dc37306ea)))) (q (q (q (w 0x14642eb4ad995b2 0x2b7e2ee881095bb 0x1152570c3b715ba 0xf8c57084a7071e) (w 0xdc4147809b0952 0x26425384a508de 0x1294253847d08e2 0x2b8623e84708137)) (q (w 0x2b8e25284a70132 0x9e22a802708ad 0x2b8c1b884a714a5 0x26e23e809b0f82) (w 0x294e3ac81190ee9 0x1f02571c0a90fe2 0x1543d38ae30596 0x2b8e0c181050202))) (q (q (w 0x1b1c324868901b2 0x2b961ba880515ae 0x5e4573c0a90201 0xc3418987c10eb2) (w 0x12a457287ef0bee 0x2b5c363864901b2 0x60c0804ae586ea 0x5c40bc8a5295d3)) (q (w 0x41402a87a694a7 0x17644084aeb8596 0x2baa577c39515db 0xdd456b86c70c92) (w 0x1f0452980d9100a 0x2024572881d0bb6 0x122c526845694a7 0x2bc6245845695cb))))))))) (q (q (q (q (q (q (q (q (w 0x122c2884af38142 0x2034579810102d2 0x2b5c363864914a6 0x36425284a706ea) (w 0x18c42354a539012 0x123c0134af3899a 0x115c049837095eb 0x294c253848f15ea)) (q (w 0x205451f87a694a7 0xdd42a7855f0aee 0x1fc43ba4af58dc6 0xb343f7831d0232) (w 0x1b1c34482dd05a2 0x12a42fb85f30472 0x20844e2877495ef 0x2bdc233894101ba))) (q (q (w 0x17dc11c82dd043a 0x12a440d83750be6 0x176c3e044a9894a 0x207457bc2cd138b) (w 0x294c39b84a915f3 0x12a63ec809b1012 0x1d6438c82670f85 0x6440cd81a30eea)) (q (w 0x1fbc3e087a702d2 0xb4416682d30a22 0x202425284a9101a 0x1f6404d8a530e6e) (w 0x1264254880c95f7 0x1f6404d8a530e6e 0x133450b409b95f6 0x12a61ba80dd07d2)))) (q (q (q (w 0x1b1a50bc37515ad 0x16b43094807900e 0x10f4240850e94a7 0x2bee21e88048903) (w 0x151a450c3751141 0xbac45b43a98752 0x2504260863095fb 0x1b1a580c37515ff)) (q (w 0x130c06e8a5f94be 0xe545254b039142 0x111423f889c960b 0x66c0c8811e913b) (w 0x3741ba8af2960f 0xdd452f846a95e7 0x2c261ba846694bf 0x2c2e2d584db0c25))) (q (q (w 0x2c36007800906e1 0x8d40e44b0f885e 0x2c4e18985fa9623 0x28fa58ac1150eb1) (w 0xc4c2fb4a3f86ea 0x2c3e21b8b0e962f 0x184a58cc38d08b1 0x13b43094b1b89be)) (q (w 0xb742fb4b1d8b56 0x24c05f8370963f 0x2b6e56d8afa9643 0x1dd257dc0d9100d) (w 0x2c7c0914b15962a 0x18ec0924b1f8bc6 0x2c7c2fb82dd12b6 0x2ba258fc81b0bc6))))) (q (q (q (q (w 0x11140134b239106 0x2c04404847d164b 0x208430d832b06e2 0xfe45824b01963e) (w 0x145c3d4845d09ba 0x48c0c68b210a22 0x17dc2f982dd024a 0x206c24580270b9a)) (q (w 0x17743e047a986e2 0x2c044064b05859a 0x15a440847a98f52 0x178c31d4b018bba) (w 0x186c593c821163f 0x26c3d487d89653 0x8c22d47a98fde 0x4940c58b21029e))) (q (q (w 0xdc42fb85cd0bce 0x2cae3d4809b0626 0x402596ca0715bd 0x2cb43e04b2f9122) (w 0x48c16e82e70592 0x1ea604d87a91656 0x2cae238841508e5 0x2c52596c09312c9)) (q (w 0x2bc258ac17502fa 0x13ca598c093013a 0x121c2388473082a 0x19540a880d10e6e) (w 0x2bcc30388090e16 0x20344108775098e 0x15a421d85c88cab 0x99c05687190b2a)))) (q (q (q (w 0xb2c16687a70e6e 0xd8c17a825d0f82 0x3c385869906c2 0x206c25c84e90c0e) (w 0x202457088090c36 0x4543ac8aff0656 0x203458a861b0caa 0x4441ba832b1662)) (q (w 0x2664108099013a 0x2a4056cb2f08d5 0x1cdc3e080d902f2 0x19561ba82d10592) (w 0x2bc44064af38982 0x178c4108af315ff 0x235624188d495e7 0x2bcc58ac9651011))) (q (q (w 0x2643f7809d0eb2 0x226204cc0930bc6 0x133423586c70d12 0xcc44b2880901ba) (w 0x208404c81150eea 0x24c1ba85f70bc6 0x24c24984568133 0xcac5934af3813a)) (q (w 0x1f02593cb2906c2 0x2ba40548b2712aa 0xbac40d86990c92 0x2b5c363817701b2) (w 0x1d640908af1101a 0x2032090c2dd06ea 0xca40b7848b1606 0x48408a877508ae)))))) (q (q (q (q (q (w 0x24c0888b2d1012 0x5e44df4121813a 0x2a457f80d906ea 0xc343ac87c1162a) (w 0x1cdc09087ef0626 0x24c04e809915e6 0x24e04d87d90f52 0xe3c01581c715d9)) (q (w 0x123c22b809d06f6 0x4140228aeb100a 0x4d403380d90c92 0xdd456b86c70c9e) (w 0x1f0452689651012 0x207425a81110bb6 0x19e3ac880d02f2 0x19c17e82c90fdd))) (q (q (w 0x1d6440e85db0f82 0x19c57b873680cf 0x2c144084067903a 0x2c8422e83950133) (w 0x117204dc49306e2 0xdc4590881d15de 0x4863ec809300ce 0x4d62ed82c90f81)) (q (w 0x1fbc0c18aeb1389 0x2b5c3638649026a 0x123c404880501b2 0x26c39b812108fa) (w 0x19c406881d06ea 0x1fba04dc7d90126 0x5c452f8329026a 0x202439b80d90986)))) (q (q (q (w 0x486406847d0926 0x115a09ac4e715c1 0x27408a87750242 0x1f640338b210136) (w 0x19e049881d0222 0x1fba04dc555147d 0x16ac309409d8306 0x193e34d83608243)) (q (w 0x18423d4c81b1185 0xd8a173c2e705c2 0xb4c3d348c384ce 0x206c58749bf8136) (w 0x2bb630c88de949b 0x24f6194893d1131 0x137c26b87751012 0x2be2577c4b906ea))) (q (q (w 0xb2c4e24af38126 0x2be62af85e095ef 0x11aa57fc55b0bc1 0x2c161ba8b0381b2) (w 0x1e9a587c33114b9 0x271440e4b158aee 0x263440240938126 0x28fc37286ad0aea)) (q (w 0xb2c3d3855f102a 0x2c862a7837306ea 0x2c9e372895f15ad 0x201456b887b11e9) (w 0x120c24a87a71012 0xdd459085e10596 0x20545938a3e892b 0x153c2b8855b0f4e))))) (q (q (q (q (w 0x17822b8c375079e 0x2ca62418b218ad2 0x125440885711012 0x19c57987370126) (w 0x157c40a40678fb2 0x11bc02084708127 0x146c4f58124892b 0x2c2b78565075a)) (q (w 0x24a28dc495094a 0x1a944868093947e 0x201402a85718792 0xdd423e84450a36) (w 0x19c3ec83731036 0x1ba228dcb150a9e 0x2e409189eb0ad2 0x11cc25283b308ae))) (q (q (w 0x3a42438445092a 0x19c005851b0e6e 0x111423e84948a37 0x2bce3298686947f) (w 0x3440fc832902a2 0x146e28d8976962b 0x1fba596c4370a2d 0x5a40d08a5f0652)) (q (w 0x6342884a5f81ba 0x2bac164809c965f 0xc4c4788810813b 0x1fbc32a87590bba) (w 0x176c154881d0656 0x1a24324809d0f82 0x13044a080d90d8e 0x122c249880d0e6e)))) (q (q (q (w 0x2764048375100a 0x16943144655891e 0x183c2e5862895d7 0xaa41908af50b4a) (w 0x2b5c36386c30d12 0x2084249873701b2 0x2be440483750caa 0x203232ac7d90a36)) (q (w 0xa642954b318916 0x268a59ac5f51667 0x268e44b85fb0182 0x117426e8139023d) (w 0xe5c006850f0a2e 0xf9c4d1858f0b7a 0x2c842f080050016 0x20341dd8b311036))) (q (q (w 0x117429185e08273 0x163c1cb49a3912e 0x225c22e8b378b12 0x2cee56f87c09673) (w 0x23c416e813d0245 0x2c1f38b391676 0x4e41dd8b31000a 0x103c21b800c8247)) (q (w 0x4e62888517094a 0x2b6209ec0510209 0x192409c8169032a 0xdd406c8ad70d8e) (w 0x64409c42dd9036 0xb7640d82dd0e6e 0xb842548a211041 0x129408e87ef0426))))))) (q (q (q (q (q (q (w 0x1dd4583819b034a 0x129452f811e823b 0x4463ba81110972 0x1aac0888adb0a1d) (w 0x47439b8ad70d86 0x48c40e82dd0272 0x2034005881b06ea 0x2012088c8091662)) (q (w 0x19c598811111ae 0x26e2088c7d90a36 0xb3c39b87a703b2 0x24fa08ec37505a2) (w 0x764310411f83b2 0x4e624788d68247 0x224173822d0f51 0x1c6403a818f0106))) (q (q (w 0x12e43ba87371042 0x25042108429008a 0xf2443588a1142e 0x1b94356895f078a) (w 0xdcc1ba85550136 0x285c1698736831f 0x1c6413f85c6845b 0x14dc21084290b36)) (q (w 0xb761b98375078a 0x1cdc0c180d90209 0xf0c08e82d30fde 0x2bd416e86c70c92) (w 0x8b436186ab0dc6 0x162457b881c823b 0x26fc39b42e78b92 0xf1613f871900a2)))) (q (q (q (w 0x341678ae30fdd 0x14438c843b0866 0xb9c4df873701b2 0x204408e83c7078a) (w 0x1b8c57a82dd0aa2 0x1b0c34486490d56 0x63c3d3822d0d8e 0x206c1ba8139100a)) (q (w 0x146c404806706e6 0x44432a88150fb2 0x4462608aec80cf 0x11fc08ec0b908ad) (w 0x10b41ec418f888a 0xb762e685f6845b 0x1252173c1710a05 0x5bc58a43c58b9a))) (q (q (w 0x146e0bb83608953 0x31c0748b091011 0x1ea60b783608cab 0x3452649bf8652) (w 0x2f41c6845c949b 0x1cdc0c8877494bf 0x2b661ba8ad71142 0x2c3256dc44908ad)) (q (w 0x162455b4ae3801a 0x10bc40d8a4c956f 0x206e40d8ae2949b 0x14b2571c4491631) (w 0x135440d4af78a32 0x24c44094b07899e 0x17342f9481381ba 0x24c61fb83f908aa))))) (q (q (q (q (w 0x2bbc27a810b12c9 0x145c0d281910fde 0x13d61f083dd0a1e 0x2c12577c5770bc1) (w 0x2bbc16a4afb95f6 0xe9a582c28f06b2 0xb3c3d38a5d009e 0xdb445b43a781a2)) (q (w 0x2a41d383311042 0x68438c87750eb2 0x2c143f781a7032e 0x13d439b851702d2) (w 0x176c40e41a78fb2 0x1b8c04941a7834e 0x153c0fc87a70d0a 0x13642f087750596))) (q (q (w 0x12e41958afb1012 0x1dd41948afa8127 0x208426b84df1012 0x12e416487ef0126) (w 0x2052049c4f50e6e 0x15d42af88050136 0x1f04049850e874f 0x293a049c7d9034e)) (q (w 0x1cdc3f781a781b2 0x1dd227ac2d3059e 0x134c52ec8211026 0x2bee25c837509a2) (w 0x206c26e84db14b9 0x202425c837515f6 0x1f64049850f160e 0x111c57289c48127)))) (q (q (q (w 0x29762258494938b 0x202456b887b078d 0xdd402a89c514ba 0x24c21087d906e6) (w 0xf41d3854a938b 0x1dd440a815f0076 0x2b6432a88a10136 0x20140338879121a)) (q (w 0x153c2f0403b8fb2 0xec352840682bf 0x24c52e88090842 0x115c05883708077) (w 0x57c01d8447004e 0x10f440289c50e6e 0xee0498a4d0126 0xec2e585d10955))) (q (q (w 0xee0498a4d00ce 0x178452685e51309 0xee01d881d0126 0x1b0c37183a70bc1) (w 0x134c3ba80dd08d6 0x2c1c20788091036 0x1f641ba803b0972 0x2bbc3d3403b8126)) (q (w 0x122c04984370076 0x24e45f86088077 0x1304195861b0c61 0x17842b4809882bf) (w 0x1b404540998926 0x206c1b8c43b0117 0x21cc51084ed09ca 0x1c64325827f041a)))))) (q (q (q (q (q (w 0x1dd402280510eb2 0x7e408280a10152 0x1fbc410818315d2 0x74419082cf09ea) (w 0xb2c3e089b90552 0x1a2406c806706ea 0x1b0c57a86c70c92 0x201404c8737142e)) (q (w 0x1f6401d880d0272 0x169404e882080cf 0x20544088a450bc2 0x19c3d3809b11ea) (w 0x1b0c35586e315ea 0x1cdc3ec845f142e 0x203409c88050132 0x25dc404403b8076))) (q (q (w 0x153c2b8403b8076 0xdcc1ba80550076 0x201404c87370fb2 0x15dc01d40678272) (w 0x171a01dc0670f4e 0x10442e14067885a 0x1e3c300409b8b92 0x16bc2e1409d9032)) (q (w 0xe9e0be836083f3 0x11ba203c4c30a05 0x124452f44ab876e 0xbd40be892689eb) (w 0x2f423f88f88ae3 0x11fe1c68a90817b 0x14a2300c44b08e1 0x1744325c52d1622)))) (q (q (q (w 0x1c660588ae28cab 0x13ca3acc58d0a61 0x135c306478f87c2 0x202626d8a948fb3) (w 0x281240cc34b0571 0x25e4183881b868a 0x21ce13d8273043a 0x256c2d4826d0b85)) (q (w 0xa40e448a18bf6 0x249e2948231117f 0x23c42f985cb0a56 0x60c49d49858b12) (w 0x3400786fa9277 0x27224e2c7470012 0x3641544a058686 0x872526c87f142f))) (q (q (w 0x17cc11c8a5f85b2 0xa5c14642398bee 0x112c1324297812a 0x23fe07188fe84cb) (w 0x24fa548c4c108c9 0x257c232493f873a 0x226454ac0dd0d0e 0x2b8e2ed878895b3)) (q (w 0x126e347889f0935 0xe742d188c908d1 0x2a2654481009193 0x189a572c5d90f2d) (w 0x1e42577c055073a 0x15a45724af58aea 0x6b45384ae58f3a 0x11ec3534a718356))))) (q (q (q (q (w 0x2bee26086028d4f 0x41a582c5390f31 0x1a044924b07809e 0x2c262c788dc8d03) (w 0x1e7c19084d711f9 0x2b560d6892515aa 0x68c586c4410a2d 0xaac06c87929623)) (q (w 0x12e42324ad595aa 0x2c662a783ce962b 0x2b52598c575079d 0x1540ff866110fe) (w 0x6b458c8b310f22 0x1e2c166872d0356 0x3641554ad5857e 0x2b54164878c9673))) (q (q (w 0x2cee165878695ab 0x25ec2324ad595aa 0x2cf60e289b092f7 0x1e4259fc9770f25) (w 0x191c0828055091e 0x2cfc06c82ab0d0e 0x1cb43c681830bc2 0x1e2c0d682cd0592)) (q (w 0x1e1c56a8795057e 0x15457a4b3f8596 0x19945a0c1ff15eb 0x6b406c82ab0d0a) (w 0x153c16587870356 0x2d0e15f878b167e 0x2d0e5a182cd0e59 0xb2439685690069)))) (q (q (q (w 0x1e1c59f8b43059a 0xd656a87950596 0x2c1256ac5a51391 0x2c160d6859b0b66) (w 0x283259fc55f12d5 0x14ec063879f0732 0x21fc48682ab124a 0x19845a04a0d835a)) (q (w 0x1e642f0854f141a 0x6ac0d68483167e 0xb2c3c382bf0f16 0xb3439682c90f1a) (w 0xd459086508357 0x1cb40d5879508be 0x11f41658787059a 0x153c57a8a6c8357))) (q (q (w 0xaac3428665079e 0xb343c3872d01b2 0xafc3c581ad0596 0x2b92328c1ab0f26) (w 0x6b459c4035806a 0xd601a89348f33 0x191c08280551675 0x3643cc81830d0e)) (q (w 0xb243c682cd0e5a 0x19443ca80350f22 0xafc3c581ab0f26 0x6ae0f286a0806b) (w 0xed2328c5690f2d 0x28362a48417882e 0x19a536c171080d 0xd457140678b56)))))))) (q (q (q (q (q (q (q (w 0x125e24b88ec95c7 0x29c42ab89850f2d 0x19942f0848f0f22 0x1cb43c387990d0a) (w 0xb0416882cf0f16 0x1e1e571879d006a 0xf0425c8b050c19 0x17dc4ad89b908ca)) (q (w 0x1d3c548879f0bc6 0x257c57481050152 0x1a1434386e30c8e 0x1e6c0d6879901b2) (w 0x2b8c3ce80350f12 0x17743cb41ad8306 0x1e2c16189850e9f 0x1cb42478791035a))) (q (q (w 0xd43c489f70bc2 0xf3c3ca8ae30f3a 0x25020d6c7870f1a 0x17743c4472d8732) (w 0x6b60d68651006a 0x115a328c5ad0609 0x103c28b478785ba 0x1e361f784b68f17)) (q (w 0x1e4621e84890a2d 0x1d3a3cac55f15d5 0xd43c489770ad2 0x16da01ac1ad0f26) (w 0x6b62e185c90822 0x14560d184410a29 0x1cda3a7c3131209 0x111457040998132)))) (q (q (q (w 0x11ee23d847e8e6f 0x26223fc4910e31 0x111409a471991ea 0x6ae2b181aa826b) (w 0x2a023c4c16b0f85 0x5bc0a947938c32 0x1136005844c82a7 0x22823cbc61715f5)) (q (w 0x154c51e47998ac6 0x1e762b489848f37 0x29523cfc3fd0295 0x280a3e1c035014e) (w 0xf442e385af001e 0x7341cb820b0412 0x116c10e802907f6 0x179c2f2823508ae))) (q (q (w 0x29dc2fd85850b9a 0x736060831911f6 0xf4638d89530e75 0x22862c8827b0b91) (w 0x130c4018ad30ee5 0x23b63ff84b90982 0x73618c88f10399 0xe5c18cc3fb0bf5)) (q (w 0x1154061829b11eb 0x1cd40fa87f715e2 0x1fd4166844508fa 0x143c21083ca91f7) (w 0x21f437284b90d5a 0xe740ec80d90b46 0xafc3eb495380aa 0x254e2458953130b))))) (q (q (q (q (w 0x23b436d80d91309 0x7344a987f7136a 0x23ec1ce87f90a9e 0x1542af87fb0ad2) (w 0x15dc3d285750fe6 0x2b4247dc2cd0e6a 0x7442a685a912aa 0xe6431f887f0556)) (q (w 0x21f436d81050ff6 0x7344da87ff00aa 0x3641e787f711da 0xafc3eb89770fea) (w 0x24d43f948ed91f6 0x23ec39a87a511da 0x224456b48ed8596 0x23ee1ce81031123))) (q (q (w 0x119a476c2cd11d9 0x4024a9c39d019a 0x27433b49859126 0x14da04ec03504d2) (w 0x3640814269873a 0x26e64298a868cef 0x17ea501c5e30bad 0x119251ec591062e)) (q (w 0xe742334a55819a 0x6fe11081be94e3 0x116a53bc5d9109d 0x130c4204a81872e) (w 0x13043c24a87898e 0x1532543ca870ef2 0x22ec2344ae18b66 0x37426684649177)))) (q (q (q (w 0x2b962cd825a95c7 0x144a3c5c78b0a21 0x11e422a4513886e 0x21e0bf808695d7) (w 0x2bd6195869b06bd 0x52412b823714bd 0x5860b088eb028e 0x8de19880dd0559)) (q (w 0x116a52fc4c90c05 0x5bc0824afb8ba2 0x140a59cc0d3160b 0x263a59dc50507de) (w 0xd44fc498f806a 0x187e01a861e93f3 0x18b2311c0350c45 0xd44a8462d806a))) (q (q (w 0x18ae01a862a92a3 0x19ca338c0350ce1 0xd43364673806a 0x19ae01a866a8cdb) (w 0x2a7a479c03511e5 0xd453a4a9f806a 0xe01a800294eb 0x2962046c0350119)) (q (w 0x10842e44035806a 0x1ea619787a894b3 0x1cf259fc0b30d19 0x28c25a0c47d0926) (w 0x2cec1ed4a31865e 0x1a8e35186ca9687 0x254437646cb8f1a 0x2504204839f0b0e)))))) (q (q (q (q (q (w 0x2aac385440990d6 0x186c1978a310ddb 0x3437e478d82ea 0x28c6424800f0012) (w 0x2a7a555c62d07b5 0x2d161b083650646 0x272228fc17d0a3d 0x173c2f946518ca2)) (q (w 0x2d264c9854c968f 0x2d2e10882170639 0x2d3625f84bb0d69 0xe3c05d849108b9) (w 0x2d3e01c83b4871f 0x151a5a8c5590a91 0x26e25a9c5490086 0x7644d94b558bba))) (q (q (w 0x14ac16488be9367 0x15fc10a85690a52 0x11142554b578b06 0x2d5c4294b59947e) (w 0x2d6e2ee87d096af 0x9f613e8b570592 0x2a6a5abc0d90c71 0x17e44314a9b8ce6)) (q (w 0x15fc2c285f28bf3 0x14ac45f852896bb 0x2d7e2c1857f042a 0x170206dc0db08c9) (w 0x4cc4248b618882 0x2d8e2c1857f0b02 0x2576020803d12b9 0x2d862bf858116c1)))) (q (q (q (w 0x2d96260815f08d1 0x9f410a8b630505 0x2b5a5b1c55f0432 0x8142a44b6790f2) (w 0x2d8c2c185810ace 0x2bae2228aea840b 0x161417582f70bf1 0xc9c47945f98afe)) (q (w 0x16042c287d896c7 0x1d1c50b87e88fb3 0x25dc4fb82c3107a 0xbdc1af868f10fe) (w 0xb2c30787d10642 0x187412e85810b0a 0x2d74431827d0ffe 0x2da41e7884896d3))) (q (q (w 0xbb4179867296d3 0x2db643c886a96d7 0x1ffc30c8b5d10c5 0xa3404a896496df) (w 0x36441e84450bae 0x16143e885f915ea 0x1fa412e85830436 0xb0c165827d0ffe)) (q (w 0x9f45b4886716de 0x160c16987468b07 0x17e62ee88528b07 0x2bd615f87d116be) (w 0x2d7e0c180551549 0x1d1c243893f1079 0x1fa40ec832b16be 0x20bc30d855515ea))))) (q (q (q (q (w 0x1704220843f1092 0x1ffc12e857f0b02 0xa0c3db820510b6 0x178410c827d042a) (w 0xbec479482f8b06 0x167c336493f85e2 0xc8406382b895eb 0x13ac435883c96d3)) (q (w 0x9f410d8219069e 0x21e4102885b0972 0x218c30e890096df 0x27dc3a3818316ba) (w 0x170419084b90842 0x2d84424860f0c1a 0x160c141882f10ce 0x8642c08585042a))) (q (q (w 0x9f43ff825d0afe 0x6e416687d0842b 0x2dbc0ec866103fa 0x216c12e82c50fd2) (w 0x214c307854f040a 0x161430682150ad2 0xafc3e841fd8b02 0x2dbc4ab82030372)) (q (w 0x214c12e868f0d26 0x2374431458380aa 0xd741b182eb0c3a 0x9742bf81830b06) (w 0x160e190827d0ffe 0x18342c181fd0e8d 0x16042c285690c1e 0xd8a0fec2150a9e)))) (q (q (q (w 0x7f44fe45838306 0x15dc3db41fd842a 0x27d20fec21503fa 0x34c36d45c18696) (w 0x1d1c02a882f82de 0x1edc4fe839d058a 0x137c3c0834f0aee 0x20f4307860d0972)) (q (w 0x16140fe88490fb2 0x1ffc10d82190b02 0x854102885b04fa 0x214c15f8b5a83fb) (w 0x1d1a10cc2150ad2 0x1f4402a821b859a 0x216c12e85dd074a 0x8643f44585840a))) (q (q (w 0x15a442987b70b0a 0x216c10a89fd073a 0x86c3e84585840a 0x76419585dd16be) (w 0x216c12e82190fd2 0x27f43db854f040a 0x186c10a856910a6 0x7f4433827d0ffe)) (q (w 0x214c1668b5a8433 0x17e210dc2150ad2 0x242a2fcc2150ad2 0x26cc1568781018e) (w 0x8041cc866110fe 0x1fa40ec832b074a 0x1542fc87d1057e 0x2124241821b0e8e))))))) (q (q (q (q (q (q (w 0x214c2c2883d0432 0x9743db856913fa 0x81442d827d0ffe 0x7f443382150a9e) (w 0xeda0fec2150aee 0x245450b42058086 0x15fc2c085c2842b 0x202c30441fd83fa)) (q (w 0x86626080d90656 0x197210dc87914e1 0x14d4341427d8c56 0xcac10c84c116ca) (w 0x6bc149421981b2 0x16061cb84548aff 0x1e5c38386c110d5 0x2b242d145858982))) (q (q (w 0x7dc1b245f983b2 0x1d1e558836483ef 0xcac06c880b15d9 0x214c5ae82548f03) (w 0x80a0fec1fd0ad2 0x1ede1b282559256 0x7223e8c03d076d 0x130458147d9804a)) (q (w 0x13142ce86028fd3 0x20f63158a9e8fff 0x6d60da82630405 0x112414580eb013d) (w 0xf341f98506813f 0xc9430240eb884a 0x2126025862a8517 0x214e06680d70c59)))) (q (q (q (w 0xaaa42dc4b51385 0x19c2431c0d90062 0x1172433c32d064a 0x2fc4f04901803e) (w 0x245602b88fe9217 0x1af2213c4b1084d 0x4b41af492b89be 0x18b41d18466825b)) (q (w 0x7ac350435f90a6 0x80c12081e288cf 0x6fc100424183fe 0x45c0ae41bf83fe) (w 0x2a641878a2083ff 0x270e56a87d48d43 0xa4a4f0c0131509 0x28724fec1b105e6))) (q (q (w 0x1f5a542c5590b4a 0x281254cc7550626 0x7f41a14a0583fa 0x2b261908ad48687) (w 0xd72581c4d305ad 0x22e43e941298252 0x2d762f282d696b7 0x2d4628c85a516a1)) (q (w 0xd825afc5cb0a51 0xcd2097c131025e 0x7f410e433583fa 0x22be0fe88ae843b) (w 0x256a2ccc1fd0b31 0x7f4183495b83fa 0xc0e0fe8302860f 0x2552182c1fd0609))))) (q (q (q (q (w 0x7f4514495583fa 0x260fe80089453 0x9da117c1fd045d 0x7f4006427783fa) (w 0x3e0fe800e801b 0x2b42569c1fd15a5 0x7f450d4ad183fa 0x223e0fe888e9437)) (q (w 0x292a55cc1fd1571 0x7f42a24a4b83fa 0x1ce0fe80728a8b 0x8e24d0c1fd1341) (w 0x7f43cc423983fa 0x21ce0fe88728f33 0x2d220b0c1fd02c1 0x7f44c94b4983fa))) (q (q (w 0x7f60fe86509327 0x19c2328c0090e09 0x3c3774b61864e 0x16a433a4b6f8012) (w 0x1b325b8c1eb04e6 0x3437b4b73801e 0x19425bac009001e 0x1d62328c00f001a)) (q (w 0x28823acc56d0382 0x3c3464b778686 0x18ec5144b798012 0x294e1a68a5296f7) (w 0x208a5bec34d0439 0x157457b4b7f850e 0x240068b728abb 0xbb4179867095ef)))) (q (q (q (w 0x2e0617e875096e7 0x2024ddc4211375 0x53c0ac895b04d6 0x8720acc069028e) (w 0x872135c26d04ea 0x5240358117822e 0x8720a4c95b029e 0x13c213ac3470682)) (q (w 0xd0647e89c90836 0x295a5c1c5911135 0x5825c2c4e509da 0x13b45184161822a) (w 0x345bc4b8789ca 0x2dbe0068b6e96f3 0x582124c24903c1 0x9342c3416181be))) (q (q (w 0x134c26e86508b0f 0x9d44b8821c9713 0xe744fd846292e3 0x2d7e2c48b5e93f7) (w 0xdba5c5c3570ada 0x28342a54b8d8a8a 0x87c4794a0d8ace 0x7060e089b0971f)) (q (w 0x206a5c8c5a90a91 0x2b5a40dc21d12f2 0x57c23246338c66 0x165c10e4b938982) (w 0x27061ce89c08b2f 0x27ea5cac0df0ddd 0xc841544b978972 0x244a5ccc5e30c1e)))))) (q (q (q (q (q (w 0x231c3b74b9b82e2 0x2e6e2618b9a918f 0x8e236ec6dd0209 0x2e7647e894f04b2) (w 0xf2a5cfc9810f89 0xb0c3f64ba18d56 0x86e10d863e9747 0x16625d2c8831115)) (q (w 0x2e9e181830f0b5a 0x231e25c84c3118d 0x2aaa5d4c5190f29 0x38c5ca4bab873e) (w 0x14e65598538972b 0x2b62559c1d10555 0xd1c15c4bad8652 0x2ec621a85c8975f))) (q (q (w 0x402558cab106c1 0x137c5974bb382de 0x2ede3ca8802976b 0xe861d183a11555) (w 0x1192555c07b0111 0x164410e4807900e 0x2d825ddc5fb1773 0xd344e44b618646)) (q (w 0x9ac0fc4bbd8b66 0x26a5dfc30b12b6 0x16245df8ab704d6 0x2e4410e409b8ada) (w 0x9d415c85d30512 0x2e5405b8158977f 0x256c568406380c6 0x34c5d941598356)))) (q (q (q (w 0x13942768b6e8357 0x21de1cc8876972b 0x4ca5d9c95b0bed 0x198c1014bc1959e) (w 0x7441cc86208cc7 0x2712310c5490a8e 0x283a2dac21d0b6a 0x15a44274a0f8852)) (q (w 0x16ec50d4bc38abe 0x286e2ee8bc28b77 0x178c307841b11f9 0x2f1647687be8837) (w 0x260a20bc41703dd 0x2f1e38989838302 0x2f261cc81d113e5 0x14422b2c5651301))) (q (q (w 0xcc44034bcb9712 0xb243ea4807899a 0xb2416087bc979b 0x15be2b78980979f) (w 0x22fa4c0c5910669 0x14a42958311061a 0x23764c088dc8a57 0x170a403c0dd100d)) (q (w 0x26842d28ad51302 0xe440e3852c9303 0xe462d989c8838f 0xe422d9c5b30a91) (w 0xe461828311066a 0x1ae25c6c8af1719 0x2f460078009001a 0xa4a5e9c0d91145))))) (q (q (q (q (w 0x264c2d9467b8cf6 0x163c2e445b3843a 0x95613382549327 0x179c09985a90439) (w 0xb5a5eac5910b96 0x2eea5ebc5a50b4e 0x17dc2e585e71542 0x2f661a2821c9777)) (q (w 0x170a5edc2730b8d 0x27c25eec5910456 0x169c1d449f184e6 0xc6c2d68a048753) (w 0x239c16a4bdf92b6 0x239e3e285750bc2 0x8de2668a95046d 0x1d8254ac5b91409))) (q (q (w 0x164454a4be182ee 0x2f8e5eb8132952b 0x47a5bec34516f9 0x7442a64be5873a) (w 0x18241cc89250b36 0x2f9e43c889f1282 0x2f024e3c559138d 0x13742874bc18b96)) (q (w 0x2fae3158b7297d3 0x1af22cbc5e70b2d 0x13b45e846bd970e 0x11c0824bd189ca) (w 0x60c02a868a97db 0x2fbe5de895a8d17 0x17da5f8c4e516e9 0x165c2fd4bef97de)))) (q (q (q (w 0xc722cbc95b0bee 0x5dc3a34bf385b2 0x8c4297474780aa 0x2fde526863e97eb) (w 0x1c24d3c0b7134d 0x11e459240718046 0xea62b083a8964b 0x2d62569c4eb15a5)) (q (w 0x187428f4b5988fa 0x251630d89448a3f 0x2f5240dc3071035 0x24ac35e4bd58abe) (w 0xa161428b7e8d7b 0x1a821d0c3750741 0x62403146a1867e 0x24ae53c898e80c7))) (q (q (w 0x9a20acc56302b1 0x2bc0b045638aa2 0x86630d821882c3 0x2e9a4c7c0d31735) (w 0x3940314b7f8626 0x39602a867680c7 0xb341908a4d0e5d 0x18e431f467795aa)) (q (w 0x2e9e5ca8b7a9737 0x2cd2447c345111d 0x2f944214b358b12 0x17ec2f38bb897f3) (w 0x17825dcc95b0bee 0x1440834bfb8ace 0x173c15c4bfd82fe 0x9d450989708b9f)))))))))) (q (q (q (q (w 0x284e06c8ba492e3 0x7641538a830a75 0x2ef44478ad4854f 0x5dc080488f8bc6) (w 0x5f40c187289507 0x13c0bf86dc974b 0x4b609683628dbb 0x2f420fdca9f03f5)) (q (w 0x2c7c5bd89551612 0x2c2646085e30eee 0x18a202fc05f021d 0x16c628c855b0b62) (w 0xd3a314c1d91421 0x4a40a84a1185b2 0x1a1c43f86530d1e 0x76411b412982d6))) (q (q (w 0x2ffe526868e846f 0xcac45145838b06 0x16445ee85f49147 0x178c56a85a50686) (w 0x2f7626985108beb 0x249e28c8927138d 0x166c15c83210c11 0x31c2a5854d0ba6)) (q (w 0x227c4a084650732 0x1dc2304c4c110f2 0xce410e488f911e 0x172c2fb433992aa) (w 0x2eec233895a938f 0x402233c9410732 0x1a3c31f836116d2 0x2a840f585d30c12)))) (w 0x60c5dd82eb12b6 0x12b7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,99515802632220),(13,7674638256168252850309),(19,14497235077),(26,56826646987983072070380302455355416580),(29,1491011),(45,7785431306752970793092),(47,65287897906426778783719557),(49,626448742861052901885496926262),(51,1148545462221480112),(56,108313439338637),(57,9408911461860494270609),(67,96718788228420167769726993),(69,62871706577752443885592712),(70,19949194611138482535448580),(73,316951037510550711912844738592),(76,548888),(77,1139536613699035293),(78,1176501089039917271056484411686916),(79,100615985537171),(86,28412966809682178847457300),(94,14429888665),(109,1540282755446136851),(114,84628017435285879810891796),(117,7140220307840622786016731407319048),(119,6752265023136403062824),(127,10330847735215691055112),(136,115457101809195093984813111),(139,783720903834050715),(142,118761349947545),(143,314467903397401868480129982505),(144,140202632405182),(145,3800421130838347161622),(148,6308062139110387334531966749032469),(149,19647073881740212246355976),(150,96718788228421267482714133),(151,96718788354523707256053781),(153,1071984270166999137),(154,140202162643094),(156,201),(158,10330505461644010897425),(162,4624854909797813294788254985568404),(164,76470978278226308315119761),(169,86441664383096057816621070),(172,1139537712606683293),(175,12655038445049581412407),(176,8191075032089131950227),(179,127557174878342),(199,14429692057),(211,11437553330685716389913),(213,10330568530181138620436),(214,9372008966515296960686),(218,89464348029149190027550728),(223,6004316231099598000573751083728900),(224,9335097462319832473769),(227,8560320698774204096645),(230,16980025501),(233,68916557090809215412502669),(235,7895918079571503816727),(240,10847144907794660253702),(241,10847144912193109417990),(246,1040457421293019271),(247,70126220951332925597876358),(250,8412530502476195242009),(251,316941969976585257892931043360),(252,1062977069301235887),(253,8194826372417464354146006098804744),(254,1148557006153957565),(255,57430876234641815261855886),(258,1035941177416278183),(263,999917878962176071),(266,316938946591989954306904424473),(268,38387195238940657437827097),(269,1265568125979009046),(270,12483674284),(273,10957658747848140128288),(275,1067478469435760772),(278,8560262141533687939208),(279,139100838830254),(283,4685936913316292403231),(284,139104999694510),(288,6004321182859828938078344638955526),(290,86441664311034065799340054),(292,10847144917140509089798),(295,15571099801),(298,97020134239597841040416776),(306,1148538315999994054),(308,13208364209916567281737),(309,12483698857),(314,105015642783903),(315,106115355779217),(318,1328598175166021636),(322,77078356052838589461323934),(325,14093889002892771729467),(330,139101979713693),(331,102266796662933),(338,316932297389270077608584019990),(339,3837386676580274069545),(343,15643410979490822930463),(345,8781695141208057766014),(347,11843386209406324178976),(363,1144034165945630846),(366,16980271292),(367,1126024165750988987),(370,13023977846617617973310),(371,106390194929471084095070233),(384,14430126276),(385,106115557081245),(386,139101174472878),(387,103915996954781),(396,139101979844796),(399,9298023808193998979227),(410,140200686117036),(411,869299739899117598),(412,139100369043628),(414,1761476),(416,77078356061860084581908638),(417,140200551833772),(425,1144019871287656606),(426,1144019871287582878),(427,16980590821),(431,1012738319093439244299231444996),(440,7563957791726800871560),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(450,128455710593099385316646937),(451,1459221259950268420),(455,13490135173),(456,1148557008704118973),(459,1026932878649892996),(464,262474421489161483201370275844),(466,31133566412661804285370376),(467,96718788372538105765789725),(468,127008761307337),(470,7969961829224622055559),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(482,1130525566757953671),(487,1900769),(488,900803498021822473),(493,15053020595190753755202),(495,112709740839044),(498,1860056471602651206),(499,139102919524552),(500,14093884498192089227295),(506,138551887700040),(513,886471458323293278057397870624),(514,1765480330611507246),(515,106390194929469984247906335),(516,465527381693864558343302414946887023083524),(523,4848070369274782622717381442863238),(525,140204712779966),(531,106390195055573521922261009),(533,109963310071862),(550,8486475169636828758163),(563,6937210552234970445064656837681239),(573,15369691337),(575,125907571515539),(576,123709958054089),(578,1761481),(586,999917878962176135),(587,123708548317337),(589,11843386225898662928415),(590,7674633752569565028492),(596,3468280650071825137689),(597,569519521424225367597751271558),(634,125907571744921),(644,9408965508355698925777),(645,8302003222551192674454),(649,123709957972128),(650,1013431976445812881),(653,96718788228421268288020505),(655,12987070831177568362525),(661,626468995062080380993931813032),(668,38690312196115996344827942),(671,1076488417469587590),(672,130857454641328),(673,1892567),(674,12953534641),(686,1040457421158686884),(689,13208364209366677250121),(690,15503990985),(695,15369773257),(696,124524082223674576783974429),(701,11437274089914821238809),(703,1387199398966370324),(704,8412688190593480327300),(705,316941969718209242021455331353),(706,38388006954235494054682697),(707,1648378493358686271),(715,139103590269085),(716,9298230997419579277484),(720,7674552683927042113669),(721,13208332683068834390054),(728,140203236565199),(729,77077581330138582339649705),(730,591805162288193768964094099480),(731,1144045712428351662),(733,140203370487985),(736,1148555359033942175),(743,1130507972356915350),(762,1148557008771539127),(764,31133566489232894494957609),(768,999919528296767638),(772,8377209640308586640281495921238103),(783,1751936540138848260),(784,71939646596776401702412310),(785,1769950938648330244),(786,13245230641827243393032),(787,3579060201952221798408),(788,31133049917342388060495894),(789,1823994134176776196),(790,1842008532686258180),(791,1126024165750956215),(792,1544805049455853630),(793,31435871731111196889497625),(794,188570405363750),(795,3547445),(796,227052842434582),(797,140204511191199),(798,106390195064580722116526109),(801,3449113),(803,3514649),(804,3547417),(805,70126147164355531113824388),(806,3416349),(807,38688024583653881769361430),(808,981897982156111924),(809,3514655),(810,70126147096801536703266948),(813,3252519),(815,3350823),(817,13023869716791220797448),(818,3481897),(820,3547433),(821,4259616578594857141790073091914923799635935276),(822,1783483730447679532),(823,14499618272979467206722),(824,1819512527466643500),(825,1842030525603495980),(826,71937838568131166416920721),(827,8377266592201256730661659817205800),(829,1265544484197007380),(831,2596405950115430860254854154289160),(832,1337638912679927846),(833,4722938491703528972326),(836,3547447),(837,2596388618047743746832667406180372),(838,756685010740740136),(840,6936691930377139396748),(844,3547457),(845,176475777458198),(848,1148539963723473053),(849,12876304794493026664514),(851,118210990350469),(852,3449161),(853,3481929),(854,3514697),(856,3318109),(857,14942340130748496445506),(858,14610298737421724516418),(859,1026900988382969956),(860,900800198816596040),(861,864771401797632064),(862,9408979000460064317536),(863,6936754981872038215825),(864,3449175),(866,316941969976585257893065359392),(868,16980590797),(869,2515281262251981717995589676318748),(870,1134987379439861884),(871,1143994578694602878),(873,1860056469454905366),(874,3514721),(875,963850593599782998),(877,28412966809682178847457288),(878,316932297389238548562029232145),(879,2941225),(880,3137895),(881,3481959),(884,15436906723),(886,14130782456952109105184),(887,819735405523927094),(888,2596403464562838815329111993745430),(890,1013431976446255264),(891,1035908187637710950),(892,128105319268406),(893,684627416702812184),(894,1008886589873487968),(895,3416445),(896,125357010518181),(897,3137857),(898,810728206269186100),(908,1477236208014221353),(909,900799093062967305),(918,1540340482491293783),(923,14899929238),(924,38388006850631808615448607),(931,2596329188160407874007276720431124),(935,139101979811997),(940,125907236135081),(941,1148557008301654164),(960,38388006882169101775986713),(963,139102717968532),(964,26296534901074886576562205),(965,123709555335328),(966,572010483352567839),(967,9371954918370355814558),(968,15101141152),(969,11806488233050628382752),(970,17114652898),(971,14093884498193632993367),(972,1139540463600345245),(973,13208364209366676987945),(974,139103590318248),(975,7564052382712339865754),(980,96718788507646094452449305),(987,2596405940442843567584320935952392),(993,14942159953224739758086),(1000,1035941177416278159),(1004,810742502202318997),(1005,1031443075883933832),(1012,103367843486942513972305945),(1016,1396163717603188767),(1023,14093889002892302229583),(1027,69824827285535),(1028,140204712927439),(1029,210560637919254),(1031,76473007636265341965115548),(1033,4685896380920652816415),(1035,756688860038086696),(1036,9408663734191356371094),(1037,9408654724793481027741),(1039,8486403092793753395252),(1041,77078356052838589796892830),(1047,28412966809700321191993352),(1053,106390194929471082819952657),(1054,2150098845719447346883892655210500),(1060,122406174390860263425384454),(1065,15089828501747556081668),(1069,106390195055573523063087129),(1073,11437373169105750794247),(1075,14905541226988472623148),(1077,1540287703718486089),(1078,972892981387763859),(1079,2892057),(1080,316941969976585239748640145416),(1081,9408654726441876037777),(1082,103367843513964111937658905),(1083,12618469216075332706329),(1084,3383639),(1085,2810185),(1086,31133308234815862091358230),(1087,3383607),(1088,2547993),(1089,154485544902678),(1090,2287643980713353723924),(1091,7564052382712138514580),(1092,2629913),(1093,10330568524683647590420),(1094,140203706269907),(1095,77078356093365488548495390),(1096,1265559328744988697),(1097,154487692648470),(1098,3468379716618840883208),(1099,139104060375188),(1100,1396163717401862175),(1101,17114833132),(1102,140202162249881),(1103,3383679),(1104,1139538263033618577),(1105,38690312124049053907869718),(1106,576530577130709023),(1107,972892981723308165),(1108,4295295000),(1109,1062948476562669620),(1110,9297884160865784561694),(1111,106115691282591),(1112,119309091799092),(1113,119309897105472),(1114,14563213336),(1115,17114833084),(1116,17114833125),(1117,1589822351347335190),(1118,38690312196112147450396704),(1119,887308094182588581),(1120,140204712566957),(1121,96718788228421267012976657),(1122,65288635762665729982627870),(1123,631424985020523768239476105268),(1124,31133566520765789206003734),(1125,1139538264443338948),(1126,8707894651363880632489),(1127,38689205319407381590360096),(1128,1396198901773951014),(1129,11843386209406458396704),(1130,1013428127752511638),(1131,1769673),(1132,14430085321),(1133,10268082216),(1134,1148557006153965756),(1135,14093889002891697987639),(1136,1144014365272825887),(1137,2629943),(1138,176475777458214),(1139,7084369478403970629684),(1140,118761014763668),(1141,67101249760377172994998414),(1142,139101107298368),(1143,756688860037414952),(1144,16980418748),(1145,262470492037476332793191841836),(1146,9335079431976458354820),(1147,16980590653),(1148,14497276052),(1149,255041944922837301300241268744),(1150,140204712902846),(1151,65287861030954679141466247),(1152,118757189034117),(1153,3416373),(1154,16980222140),(1155,6641553030194527731764),(1156,1013431976445862041),(1157,125908578181253),(1158,3383655),(1159,9408852906269245431961),(1160,227055460081686),(1161,38689205319407381590048790),(1162,65287861030954679141539975),(1163,125357748363336),(1164,125357747929141),(1165,17114833101),(1166,125354527137816),(1167,99516003303448),(1168,3624304664),(1169,138548666081304),(1170,1396185707835744294),(1171,71335183686970743228629160),(1172,38690311993429820635922464),(1173,945824880326190611723020935212),(1174,9371954918370892693659),(1175,5152286701149998147341654684778638),(1176,139102718140621),(1177,1017933926403367090),(1178,1900745),(1179,125354526547992),(1180,8080520668986331078804),(1181,711652310518341665),(1182,3468379737512246435871),(1183,2535563670948496279326200072478766),(1184,1540300898059345990),(1185,9224371956382669463709),(1186,11806488217657465503775),(1187,316951038063808897492759871517),(1188,2596405950115504647231148992495624),(1189,2596405950115430860254854288506888),(1190,2596405950115504647231149126713352),(1191,140204713033950),(1192,1787965337157812228),(1193,12618036865012607426579),(1194,139100905971886),(1195,3449129),(1196,9335097462319832735908),(1197,2821360088035796906297139106657691795101786132),(1198,5152281744856110891827563379024007),(1199,3514711),(1200,2810167),(1201,1139534965237235890),(1202,1761428),(1203,139653547016288),(1204,1044961022799618244),(1205,15571099863),(1206,16980418779),(1207,9297807599670038765609),(1208,549700692145356836058130727057),(1209,100067437764742),(1210,89464347903039054343880729),(1211,1900759),(1212,140204578291884),(1213,423386197419933718),(1214,3468379737511575207961),(1215,316932297315451567319388700680),(1216,1148557008771539137),(1217,10330613552982870114321),(1218,3468379716618840883220),(1219,1044961022799282309),(1220,10330505466592283009046),(1221,1017933926738911410),(1222,99135643779503741924089881),(1223,4722803382616873754649),(1224,140203236507745),(1225,1139538263033880752),(1226,99135754459968184181399577),(1227,10330415389651463372805),(1228,1148538315596882077),(1229,1139538264443338916),(1230,62870636590033324993511560),(1231,1481701871268839432),(1232,140203236270257),(1233,139103590613140),(1234,38388006751549868504039456),(1235,6936696433977102311557),(1236,69521204589670402100478086),(1237,756683907134595081),(1238,316941969902744220258273493000),(1239,1044961022799421613),(1240,9335097462319832473764),(1241,93695551328666361425813529),(1242,864776896871931929),(1243,18740379517029239962648584),(1244,1026940575633997924),(1245,12102005439999112716358),(1246,154487222747158),(1247,96718788228420168440864793),(1248,31133049917338538226163732),(1249,9335092937276640968756),(1250,981897982155882520),(1251,16980402364),(1252,140204713033918),(1253,117653516058678),(1254,6715326459403781218327),(1255,11437373174605322436639),(1256,89464237222577360865640456),(1257,129757876101316),(1258,6936696435076882399379),(1259,12655042948649678667808),(1260,10330505461644010881029),(1261,125354929201182),(1262,316941969976562748141802356758),(1263,7379409246058533036055),(1264,10920940888539839766533),(1265,123709958054038),(1266,138553766936629),(1267,118761685827734),(1268,9371909852130196578344),(1269,124258908332187),(1270,96718788228420167501348881),(1271,3210048754887929675798),(1272,7674633752569565028488),(1273,127008962560166),(1274,1148555359033999519),(1275,1900697),(1276,314470321470415540720478142508),(1277,31435871762645741338132488),(1278,11363487112520941248532),(1279,1013428677844263072),(1280,1044962122310148135),(1281,1148557008368713906),(1282,1148557009173799084),(1283,139105000005820),(1284,140203706310846),(1285,140204511650014),(1286,69823804974946434319433862),(1287,99135754568056224505733137),(1288,7084410015749359648926),(1289,3210012722241076404244),(1290,9408852906269715611798),(1291,1396163717401862169),(1292,810733703222796349),(1293,15637200949),(1294,1071984270167023814),(1295,9297978754048064987190),(1296,140202632265900),(1297,9298194926832661831741),(1298,9298059818841827450941),(1299,815243901531111464),(1300,1148539962448511135),(1301,125355601207437),(1302,123709958062287),(1303,7379517371482253041727),(1304,1008926177124515936),(1305,7047444454062500708488),(1306,140204712665245),(1307,14093889002891899527230),(1308,1130522268155822230),(1309,10330320812410021150725),(1310,16980025517),(1311,14899929223),(1312,1265545583842869270),(1313,1139531116677685405),(1314,130857387728993),(1315,38690312137563702892675104),(1316,1396149973036507155),(1317,8412697195593711812805),(1318,1860034479021023257),(1319,1396185707835744278),(1320,118761350144157),(1321,140202632143007),(1322,1540282755445891091),(1323,981897982156210240),(1324,129757942775889),(1325,9408708775685859303581),(1326,999919528296767623),(1327,14093889002892771942487),(1328,115758115495227372037423126),(1329,1445725857653702718),(1330,68916520251368112685056157),(1331,1720445434922934319),(1332,14093889002891697856559),(1333,945896811449463764696139677742),(1334,106390194929469984247898137),(1335,33249297426092078395867158),(1336,1540287703248609302),(1337,980480551227314684194674253890),(1338,168797668150216573936684183442075429158916),(1339,126459139039334),(1340,1720445434923409502),(1341,9408974489713611079710),(1342,99135754491495030974652441),(1343,115465402857555555510771744),(1344,8412661165696912359556),(1345,10330469431197724491796),(1346,140203236565190),(1347,1144031963700273247),(1348,316932297389292586809755353108),(1349,15680200863405396246536),(1350,1148545463832068262),(1351,65893578449967793822720146),(1352,1540300898059345942),(1353,15101255828),(1354,1148557009107099831),(1355,7637744768021773295756),(1356,9334903781686459678748),(1357,33551602663459632861003820),(1358,1589788262325731336),(1359,14905446628855839596585),(1360,1044962122311065775),(1361,981902380337037398),(1362,2596405940442917354560615908376584),(1363,13023977846616543993911),(1364,227054990180374),(1365,62871780364728738858016904),(1366,15237587135461690187831),(1367,38690312124036959078678560),(1368,316932297389292586809755336712),(1369,170435509936150),(1370,316951037510537185169835950112),(1371,139103590383803),(1372,9408839380625144406173),(1373,227053312335894),(1374,2109568691251464597811078703030280),(1375,57128128270896396512624776),(1376,2287643980713353723912),(1377,16980082861),(1378,89464348038150891455676424),(1379,38690238350585758451236886),(1380,140204712976447),(1381,869299194304913553),(1382,122408425186410819356295234),(1383,1720506457886023774),(1384,1139538264577327292),(1385,1148557007630278815),(1386,140204712976574),(1387,1540278906014588953),(1388,423386197889835039),(1389,14496727187),(1390,1126026915805282482),(1391,15301369909),(1392,9408884439712303276198),(1393,1540300897387995167),(1394,7010555477762455486575),(1395,10330415389651731947542),(1396,10330613566177009647636),(1397,15101255876),(1398,14093884498192558989367),(1399,31133418915280303409061913),(1400,15101214868),(1401,2547999),(1402,119688342114800850189107244),(1403,1135026966690889852),(1404,1892568),(1405,15235317908),(1406,17114832957),(1407,15504023768),(1408,15636914229),(1409,76775091584778102184861822),(1410,10330469432297236119560),(1411,10330361346455935025169),(1412,9408978998260906131486),(1413,140202833731774),(1414,123709554950289),(1415,1396185707164459033),(1416,123709554892945),(1417,139104060186781),(1418,188031454339094),(1419,139104999710877),(1420,1843305),(1421,1148548761964232863),(1422,140201625632927),(1423,140204712517791),(1424,1876184),(1425,29318849481637754872971284),(1426,15101255813),(1427,1616840099679887385),(1428,15369773271),(1429,972895731106570390),(1430,123709555318944),(1431,1013431976445862045),(1432,1843401),(1433,8707908163813707849909),(1434,9335178528762594345141),(1435,1139541011276013700),(1436,10330568530181138620424),(1437,12987084341976450572320),(1438,9335097462319832539309),(1439,6198813155830516449320),(1440,14563328024),(1441,67797767510155885076452265701939888160),(1442,8194885800189954724829349793832992),(1443,16980476083),(1444,71939646596761015184359593),(1445,864795044384989340),(1446,119687567288493311217205314),(1447,963883583378350217),(1448,140203236565158),(1449,1071984270166999175),(1450,1026940575633997877),(1451,1860034478551121945),(1452,1035949974515990728),(1453,1148543811141468212),(1454,9372085538152712339582),(1455,1139548710005153988),(1456,14905446628856175190060),(1457,17614096554156082120668585983862038572),(1458,38386973832966430800666646),(1459,1860034479557894169),(1461,15089914069593136472110),(1462,1860043277261791305),(1463,981897982156128310),(1464,1040432130981879953),(1465,14905446628856040955950),(1466,1035947774888738918),(1467,140202632208556),(1468,981897982156013608),(1469,1148555358832525471),(1470,140200551743647),(1471,77077581316609641717039261),(1472,6198808639032118452264),(1473,17114833069),(1474,9408843892471847182400),(1475,9408848406517640323168),(1476,8302039248048468779060),(1477,139103590449321),(1478,7121289991447957995679),(1479,428359293447726618612752400430),(1480,1044962122311000230),(1481,4685909891719199383574),(1482,9408843892471176093750),(1483,67401451830201503351078920),(1484,11438129882709094752278),(1485,154485075001366),(1486,140204713132254),(1487,1044958820688265268),(1488,15680200880999730036744),(1489,139649319157814),(1490,702645111263600673),(1491,77078245291303855749062710),(1492,17114652901),(1493,17614096576439607659686152916426702852),(1494,423386198091161631),(1495,6752310067929776644246),(1496,1062977069167222960),(1497,139104999555229),(1498,1148541614534418589),(1499,1040455771622457408),(1500,16979968157),(1501,1139538264577245367),(1502,1148557008703971487),(1503,70126220757663846895968406),(1504,945862058669541000096066052190),(1505,15637200996),(1506,139101106339892),(1507,693300828974794783238631137302),(1508,127008961519655),(1509,68010047265596024372322356),(1510,139650929770548),(1511,12952453172),(1512,9408843892472384053320),(1513,38690312124049053706543129),(1514,1139548710340714593),(1515,1076487319165960318),(1516,1148522920018280607),(1517,1071984268623077521),(1518,1013430327178428575),(1519,1148557005885464733),(1520,8264843959344669401113),(1521,70126220951343922190205025),(1522,314467903397401870129397424169),(1523,4605525872183853073753861288815289954961178679),(1524,1013428677374501023),(1525,2150098845719558045365482201071620),(1526,10330361346455935041543),(1527,9408979025752052981917),(1528,77077507507122496574054502),(1529,7084410015749225414812),(1530,8707894651363545030829),(1531,1265559328208117785),(1532,37887541454089223860015799973932621865),(1533,15503917225),(1534,10330505479785952739345),(1535,1445703313302937625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733470,get4 s2733470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f522b0c5611269 0x1f125b4c8570bba 0x155c3e54c019232 0x275c4a04c038f42) (w 0xf0626083c10786 0x1b644a083bd0a09 0x41c31f864910f2 0xef60c184c10782)) (q (w 0x98c1e0c89f1255 0x41c21187470c7e 0x1d8c02a868b05ea 0x275e0c185dd0f62) (w 0x227c33281b51255 0x41c211863f0c8a 0x1e843e580550d16 0x60c299895b13ae))) (q (q (w 0x2da460083bd0982 0xf3c41343bd8bea 0x256e2ee88429257 0xf3c3e449d7879e) (w 0x2dc45dc4b6993ae 0x157c1de8b6896e3 0x24dc39843bd8ac2 0xef61ac82d5077a)) (q (w 0xd825b4c0cd1309 0xf3c4214c0590ce 0x30261e787ae980f 0x1df44988bdd1371) (w 0x5a40b785170f16 0x1dbc4988b889817 0x5a40b785170a22 0x30362f18bee9713)))) (q (q (q (w 0x23c2607c02508b9 0xef42ac8589124e 0x249e0598ada877b 0x1f8a56dc5dd0ff1) (w 0x304e1608c118bba 0x2dc438b4c1595b6 0x5c43eb89b50ee6 0xb043df4b718302)) (q (w 0xef460a8c178f7a 0x1f8416087f6877b 0x40260cc3cf182b 0x130c069850510de) (w 0xef63ce83bc9837 0x261a1c8c391116d 0x8ba4c3c395181e 0x53a117c36f04de))) (q (q (w 0x592137c069017e 0x103c0444c1d80f6 0xef260fc07b02ca 0x6f43f14c218586) (w 0x108c1ed880f0c5a 0x2cec282863d0842 0x1d543f387bd0076 0xc94026809c837b)) (q (w 0x2ff40838a690442 0x192444f836506c2 0x6f436c86d10d32 0x2763eb818303e6) (w 0x1fb42f1823911f9 0x6f43648b94837b 0x6f63f685e3177a 0x1724364cbd50bed))))) (q (q (q (q (w 0x141438a842104fe 0x17da407c5671076 0x203c368889f1782 0x159c49a87dd0306) (w 0x1e642c48c10901f 0x2763de8293013a 0x41c28283bf08c5 0x19f443c86470daa)) (q (w 0x203c175809d0cf2 0x35c3b881bd0982 0x1f5c0c180d3019a 0x2762b389350fba) (w 0x178c0dec23915a9 0x21dc3b8480f8fda 0x203c0f28bbd15c2 0x18fc43c8a910fda))) (q (q (w 0x60c2b3809d0202 0xef461087e10fae 0x126e24d87a8813b 0xf3a407cba10c89) (w 0xef404e88778ace 0x19c204ec3bd059e 0xe5a338c2ef05f2 0xb0c3994a6987ee)) (q (w 0x275204ec3bd013a 0x146431040b38166 0x17743028c070b36 0xcac344870b0ace) (w 0xef606c8a4f15d2 0x24ba310c0d91221 0xc845068041007a 0x18c40e8851913e6)))) (q (q (q (w 0x1774232897b0ff2 0x1fdc26081710ee6 0x5a42fe845f077a 0x1061dd80d90202) (w 0x21e45278a910fed 0x21dc020863f10fe 0x2132020c09d01b2 0x2ba43b0877b181a)) (q (w 0x244606c81ab1506 0x2134497cb1511f9 0xe7c1f983c692f7 0x196c21281e10a0e) (w 0x12ec25f866d11e6 0xa4c1108364878f 0xf1c232422185e6 0x19b432d81e110c6))) (q (q (w 0x78606c82a10076 0x8840f08ad510c9 0x36415585330306 0x285c19383230642) (w 0x285c19080d912f6 0x21e435586970db2 0x191c324890310fe 0x2444320863f0c8a)) (q (w 0x274020887703e6 0x5c45f7877283c3 0x285a179c5e3136a 0x40431f887f1592) (w 0x7843fb880305e6 0x27406c804110ee 0x7861de809c8083 0x2740f088771221)))))) (q (q (q (q (q (w 0x293c49a883283c3 0xc842b3892f01b2 0x18fc43f8879142e 0x10404e80d903c2) (w 0xbce260862083c3 0x1040f088b317f5 0x96c08b81628083 0x18fa08bc411081e)) (q (w 0xb3c020416385e6 0xca40b782148083 0x2b2406c8b2283c3 0x2ba431f82f30faa) (w 0xb3c1e787bf0f92 0x27406c80410ace 0x293c190897a8083 0x18fc43f8879142e))) (q (q (w 0xa8416a43bd81b2 0x1886020809d078f 0x13dc072855f1811 0x1e2c49889b88cb7) (w 0x1df40cb8bdd0a2e 0x2b8c2458aff0bba 0x27431f88790c42 0x2bfc1c8885690c7)) (q (w 0x188443185dd0916 0x196c2af892a90c7 0x13dc020809d10c6 0xc845e945658aca) (w 0x1c443a88313045e 0x404028816902f2 0x58c26080d90206 0x58c1c887ba82c7)))) (q (q (q (w 0x1e7442141638f5e 0x24bc3ce88568cb7 0x285c190865b1522 0x18fc43f88790bba) (w 0x10406c816301ca 0x58e2b28621013a 0x209a32dc5610f55 0x8ec04048638ac2)) (q (w 0xd9c35c88af00ea 0x2c4c059822f04de 0x1c6c3ae87770626 0x5e40b880450ac2) (w 0x364081810102d2 0x18fc43c8a908207 0x40e06c8103045f 0x40c2b083911065))) (q (q (w 0x1040b1865b10c6 0x40e2b28621013a 0x145c3c589310ca1 0x2b8c3b7819717ba) (w 0x58e2458391179a 0x293419082f31385 0x18fc43c81630f92 0x18842b087c501ca)) (q (w 0x27402081030f42 0x40e1f588f28083 0x24da0b1c4c111bd 0x65e398848b15fe) (w 0x1d042b2c72d13e5 0x74438386c10bba 0x58c3858689124a 0x1cc40cb873f0e6a))))) (q (q (q (q (w 0x1d020b1c09d0082 0xb3c0cbc5dd0f3a 0x10439881630c43 0xd361a6823882c7) (w 0x11442fb82db15b9 0x14644d8855d0b66 0xa4c0d785dd0e82 0x159c2f085e311ee)) (q (w 0x6f65de81bc8abb 0x19e443f87f10e56 0x157416a45b38bc6 0x1cc415087350b66) (w 0x10404e81630e96 0x1040b1874b0722 0x7945dc87548083 0x292c22d409d83ce))) (q (q (w 0xdda0b1c5cd0bca 0xe541c9800d001e 0x3c1bd845a83cf 0x157600680091496) (w 0x1d8a2d9c1eb1771 0xe045d5465b8bba 0x118a1c0c3cd0796 0xe7c36d43cd86ea)) (q (w 0xc6c5df439f8092 0x28dc196840888c7 0x1304211803514be 0x19e606b8bec8813) (w 0x250a396c0d7073d 0x2a4243bc5e5088e 0x140b348df81b2 0x171c57d840d072e)))) (q (q (q (w 0x9b45c8858f0b12 0x1e640ac85a911ef 0x123c04e87551772 0x2a40508af90586) (w 0x275a04ec5670082 0x244604e855f0f3a 0x1b5407584090a09 0x10262608a790d5a)) (q (w 0x90414881b11809 0x29e420486970cce 0x188c32c862b0982 0x25020d8c0ab014a) (w 0x35c0d8429186ea 0x1d8c02a84650aae 0x1d5c3a889b50eba 0xa445e081eb1766))) (q (q (w 0x14cc43c889f0c12 0x29aa0d8c4c10152 0x257c375823f0e12 0x1d4423486231772) (w 0xefc1cf84230f4e 0x29405580a900aa 0x16a45ed43758982 0x1eac3ae871b1772)) (q (w 0x1414082842106ea 0xdd626080a90a66 0x2efa375c18316e1 0x1db438dc5b31142) (w 0x902492c7510e22 0x1c82120c1b90aae 0x1c6e3b1877d0e36 0x1c6c38c827d0481))))))) (q (q (q (q (q (q (w 0x906299883b124a 0x1ddc5dd85b308c5 0x35c07d82410eba 0xdd421080c701a6) (w 0x1a9436886eb0a0a 0x1e740d8863f0cc2 0x2be42af848f05aa 0x2ac05489110982)) (q (w 0x27604e8041014a 0x2a640d8c6c91625 0x157c1608c190eaa 0x104054809d06b2) (w 0x157c43c8466813b 0x5640f288f68483 0x2be4247855f0f32 0x58a0accbb90b52))) (q (q (w 0x17dc56885c7081a 0x1e743a7831304e2 0x2ee42d4815905aa 0x123c245855f0ec2) (w 0x5643ab416395f2 0xc4c0d841e5859e 0xb543ce865b0363 0x2840b18b9303ca)) (q (w 0x36415080410152 0x5fc09e409d813a 0x7962458af882c7 0x2bec1cc837f1319) (w 0x2a843e586a50a9a 0xb5412081eb0b52 0x5645dc87a10f3a 0x2840f287c90362)))) (q (q (q (w 0x10457c88b10abe 0xc9454f41eb813a 0x199c4ba824186c2 0x182420481d10d2e) (w 0x9c602a8879113e 0x1a3c120c24106c9 0x1a64096427184e2 0x140c4338a9f0db2)) (q (w 0x9c409882f905de 0x300c44a80d70f86 0x1efc3d0879d00aa 0x1f3c3de8bcf0586) (w 0x22c42af84c10f82 0x5e405380a315f2 0x7943e481eb0ea6 0x29d2096c09d0082))) (q (q (w 0x140c59d863d0846 0xbcc1cf86d10a0a 0x29c0bc812d01b2 0x2be445881eb0ea6) (w 0x13043e087cf0bde 0x27402081e50f92 0x4b6268855c813b 0x2732098cbdf1209)) (q (w 0x1a3c4df41eb81b2 0x9f62ee885684e3 0xdd604e82c30f3a 0x5660d8815905a9) (w 0x274426876b06ea 0x10405081e50152 0x118e2af85f486eb 0x6f2233c4ed129d))))) (q (q (q (q (w 0x194c12241bd8bc6 0x160c10a868716e6 0x260419087571132 0xe7c315855f15aa) (w 0x1d543ae81710986 0xec3b387610e9a 0x7843fb424583d6 0xbac0ac877b0fc2)) (q (w 0x6f41228a350bee 0xdd42f1856108c6 0x2ac05480a103ca 0x1f52122c041014a) (w 0x6f6122809d037a 0xd5c2c784890259 0x226c3ad8a0b1012 0x1f542f180410142))) (q (q (w 0x1ef2096c245013a 0x1efc50282eb042a 0x178c1c88b830bee 0x1dbc09687c902e2) (w 0x2b5419085a5037a 0x27604e82450faa 0x29ca096c1890291 0x52659d85050c7a)) (q (w 0xcac260887f17cd 0x1cc41618196837b 0x6f42b84197813a 0x188439a41bd8656) (w 0x1ccc0ac8729037a 0x1cfc398855f032e 0x1d2c02080a103ca 0x2d2c11c4197813a)))) (q (q (q (w 0x2b540ac89810bee 0x1cfc23185e30abe 0x65c02080a103ca 0x1d40414041813a) (w 0xdec1bb8454813b 0x10dc0068009001e 0x125c28b878b07ce 0x16445c64197891a)) (q (w 0x6f62fb85fb0bce 0x115a1bac49315f1 0xb343df4391888e 0x186c3ea439f85a2) (w 0x1226223845488c7 0xd261a485e30471 0x5e4246c0a91309 0x2db4352449781b2))) (q (q (w 0x155402984290796 0x2db43684571873a 0x16ce5b6863e8b07 0xcc456c45f5820e) (w 0x12bc1c046098982 0xf2c28083830736 0x155c0298429141e 0xcdc56587268703)) (q (w 0x57449681648707 0x280a280c079183e 0x2e0c374831d05b6 0x1fc2310c4471172) (w 0xcd40fe466790fe 0x1b2645b81fd8622 0xb7a0fec1fd11b9 0x24006882306f6)))))) (q (q (q (q (q (w 0xd042f184f1001e 0x1bae56c89da85bf 0x1f7438a805313f5 0x18a238cc7e50f46) (w 0x1dbc3e687a101ba 0x168438c86eb11ce 0x171422e837f044e 0xd3c5a582510172)) (q (w 0x15d42bb854f05b2 0x2be416289f70ad2 0x253c25c83210926 0x253c20e840f0bee) (w 0x1ba41a082df0b56 0xb142ba856907ce 0x117c24989f715f2 0xb7e48d85e309ee))) (q (q (w 0xd0656a86210681 0xb545ef8b4b0472 0x178c16f84f708be 0xb6e16d85d68b43) (w 0xd065a58a110681 0xa3422d8007044d 0x504040428d852e 0x2d240ac8b4f0286)) (q (w 0x111c14685d70dd2 0x171c27882570886 0x16b413688231392 0xc6c18588b91136) (w 0xb0c49a83411772 0x13dc22f85a10aee 0x17dc2f1891b05be 0x8ac2e241438bc6)))) (q (q (q (w 0x15dc16a41598b22 0x2f7c1a782510b8e 0xb7c16c8159063a 0x16ac4a7840f0836) (w 0x50e2f185f70286 0x23c25442518d92 0x37406c872a811f 0x844109834e84af)) (q (w 0x8741bd82da852f 0x1ba40078009001a 0x23f456a8b1d09ca 0x17dc11c8b1f0bc6) (w 0x246c2f188b91706 0x16ac2334239963e 0x94611c825085b7 0x11521a0c5e30699))) (q (q (w 0xd362f98027044e 0x177442b86090ef9 0x119e16087a2869f 0x1cca1a7c34f1825) (w 0x2bbc3ee44a98582 0x1e741a745918ee2 0x16862ee884e869f 0x2a40bc822f0201)) (q (w 0x3642ee88570ec6 0xc4c0de4609926e 0x182630481bd8316 0x304a310c80f020d) (w 0x1e74168834f0c12 0x41402a87c4869f 0x29343e6863f0ac2 0x2f3c0698331046e))))) (q (q (q (q (w 0x8de12887d502e2 0x21f4304c1390f89 0xc14565462981b2 0xe042a687130b52) (w 0x1b6406d832103a2 0x21e452686390d56 0xe6431f86450c92 0x1540bc86db020a)) (q (w 0x15840d887c50ea6 0x36431487cd0abe 0x1dbc5e787c10f9e 0x13041688731046e) (w 0xd3c3d087cb0faa 0x1fe20d8c2510f3a 0x217a11bc8570c36 0x1fb21c0c7fb0c36))) (q (q (w 0x20ca314c7d70c36 0x1bae3c2874b15de 0x1b7e2d186df13a1 0x9442ee879d046d) (w 0x19ec08347198362 0x1c6e17a80a90cf7 0x1efa11bc5dd046d 0x6c438c846388c6)) (q (w 0x267c1e541b184a2 0x6c416782368e33 0x2d741ab474f84a2 0x170c2e4843b0822) (w 0x1b6c028872704fe 0x104606c81830b12 0x364054889115d1 0x21dc0f38b8a8eb7)))) (q (q (q (w 0x2a1c3ad876b0136 0x117c1ce84110972 0x1046401874b1066 0x1d6e3ab89b515cd) (w 0xd5c5c585e503cd 0x1d6c407c09b0f33 0xe743f486c70c92 0x186c39a87f301b2)) (q (w 0x15dc3a781390822 0x94416182cf0c52 0x79a208c1b105a6 0x29144e985a712da) (w 0xe0411b86298b12 0x9440d882cf0822 0x9440d882cf08c6 0x8de559854a8363))) (q (q (w 0x39606c822f01c9 0x1cba091c39d0245 0x8e4395425191b6 0x94e12983388703) (w 0x22dc113829b15f5 0x10541da80051136 0x2b543148253151a 0x1d0c4c8855f0f2a)) (q (w 0x230422f80dd10fa 0x4e439d828f04a2 0x247c16683810986 0xe06166874b059a) (w 0x1b1c2cd86891731 0xe7406c846914de 0x1db2208c7b10aa2 0x118e25c84c316f6)))))))) (q (q (q (q (q (q (q (w 0x48c23188b90821 0xe0406c88c10bc6 0x5440898a9e8823 0x2ba432987c30252) (w 0x26dc31f8687008e 0x130c19486670af6 0x20b43ae81d91612 0x26d409c84110f56)) (q (w 0xec06c88ed039a 0x44e15083810592 0x226c22d8005044d 0x2a340508415076a) (w 0x174431f825315d2 0x157c3ca8ad50cee 0x230422f87b31322 0x36416488ed0272))) (q (q (w 0x106c5f8877e8253 0x29320a8c8fd15aa 0x18fc33381510642 0x246c0948055020a) (w 0x36447681cd136a 0x1454041298592 0x15340508415076a 0x174431f825315d2)) (q (w 0x1e5456a85a50cce 0x20ac58489910abe 0x230448d845f0252 0xb2406c88ed0272) (w 0x22e41c081130253 0x1e8c5d385908227 0x54646085e3057e 0x189c1cc82531519)))) (q (q (q (w 0x1542af8ad5111e 0xafc3d187e50fba 0x230409c811302a2 0x1c62089c3811236) (w 0x15443e815189f6 0x2a2a129c0d9073a 0x4144db864506b6 0xf5c1cc863286b7)) (q (w 0x1140278727087e 0x15d4164880306b6 0x3641298833091e 0x4e4419404f83b2) (w 0x5e4027855504a7 0x13e0d881cd0ed6 0x152c2d48955138d 0x54423443d78a9a))) (q (q (w 0x74443c83d70732 0x155c082835b0c7e 0x20cc42b880300aa 0x157c2b086290592) (w 0x5e406c804f10be 0x13e0d881cd0ed6 0x13c3f682bf0361 0x6c41c081130f76)) (q (w 0x54616488ec809f 0x13e0d8804f0c36 0x13e02782cb0361 0x3120d8c95b0f91) (w 0x6940cb435b801e 0x1574004835a834b 0x145c3c583e7086e 0x694189836d0f22))))) (q (q (q (q (w 0xd6e2e68454834b 0xf5e29787d908b5 0x168a208c10b08ad 0x13b4529441583b2) (w 0x158c2ff886a88c7 0x2c7227dc879121a 0x7e410e452f867e 0x172c2f381c104d6)) (q (w 0x204a0e0c56d0b12 0x163c2ae41f9899a 0x143a2a5c3e7112e 0xee420f455d886e) (w 0x107e01385808773 0x3642c8c9bd0209 0xd5c0e087988bff 0x194e1bd84548383))) (q (q (w 0x18ca33bc1d90c65 0x14da3a7c1d9073a 0x244062475b964e 0x204e2ee87c88fb3) (w 0x208e02788430592 0x154526863f1671 0xca440982cd0e7e 0x1ebc42182390ef6)) (q (w 0xb34409487d8fee 0x764422488f809e 0x1d840bb8ac09123 0x36402a83c7039a) (w 0x2134195888f0e7e 0x1fdc42187af10fa 0x13c409487d809e 0x208c43e88430596)))) (q (q (q (w 0x204a411c04f104e 0x13c0d84813857e 0x16461ce85908363 0x208c3f082bf0361) (w 0xef408041b1809e 0xef606c81770152 0x1c6a411c39915ad 0x1e7243ec1770372)) (q (w 0x223e3fb82c9059e 0x23c43ce85cb1665 0x22562b4858906ae 0x1b4c31f48998362) (w 0xef416587c88da7 0x1f8404d873f0ec2 0x2264161879905a6 0x4e40d8804f111e))) (q (q (w 0x26e2ee87be809f 0x1cd40d8c2c50fad 0x163c2e6841e877b 0x6943ccc5fb0bee) (w 0x13c245809b034b 0x17dc113835a8137 0x223e14d80c30bf6 0xaba04dc1510135)) (q (w 0x1f540ec84150dc6 0xabe2ee87a10ede 0xabe15785dd0f89 0x1d9444cc2670f11) (w 0x1ecc3e6877f0e46 0x42c2a58809055e 0x65c0c881a30336 0x2be41ac82a105aa)))))) (q (q (q (q (q (w 0x2a5444d42af8916 0xabc2ee89209183 0x143a46ec09b009e 0x1174217837f172e) (w 0x18fa473c48b0a96 0x239c050810709f6 0x1f3446080550faa 0x17743d087c51712)) (q (w 0xb5424585e115f2 0x26c1ac88dd01f2 0x10bc5f444fb809e 0x7c20e808491bb) (w 0x89c038850f0352 0x10bc3c588dd0b7e 0x28f42a5889708ba 0xb3447bc88f0a97))) (q (q (w 0x26c1ac84fb039a 0x26e027848b0bc2 0x1df439088990ec5 0x6440d1819b0fc6) (w 0x21aa27dc197058a 0x1084488c50f0972 0x191443c86ab14fa 0x239c05081070c7e)) (q (w 0x13ec3a08c0b00aa 0xe743e581a50ff2 0x20a424585e11786 0xb3416488f689f7) (w 0x122c2f084fb039a 0x13c04d84fb8f62 0x13c24585e10aee 0x23de2b483ce8137)))) (q (q (q (w 0xd6a48fc48b1345 0xd6e2fd85f70a46 0xf3a291c00d06f5 0x6aa1adc48b06b6) (w 0x26a0d5c32917ee 0x13c58c804f11ee 0x107404281a8809f 0x13e09c804e8137)) (q (w 0x18fc2a688791045 0x3644db810503a2 0x249651e83389047 0x1d3a417c4cd105d) (w 0x16b45ed492d8aaa 0x2c742318bd8925f 0x250e2768bf088c7 0x25b63b281790e85))) (q (q (w 0xce45a2823f0ce1 0x108c25786b3147a 0x5f428285031676 0x25ee3388b448673) (w 0x260621284b30a0d 0xc9c4c2c25f06c5 0x1acc4bdc97b133f 0xce425f84bb1302)) (q (w 0x13c432876b02fa 0x43c224805a9347 0x36423249b188ae 0x12441c789b0937f) (w 0x38c06f83769363 0xe3c24889b108ba 0x38e0ba840681bf 0x261206fc0b901bd))))) (q (q (q (q (w 0x172c2954407865a 0x14ae2c4835711e2 0x222a4c2c2730439 0x124422a488b82f2) (w 0x74c0a749b1871a 0x1a8c25b41d394ca 0x270e02588528d47 0x265a4e3c04b1475)) (q (w 0x227c53f49978096 0xbe41318364939b 0x161e2c3860293a3 0x140234ec61f0d39) (w 0xc44a849d584e6 0x15f42b1885893af 0x19bc125840493b7 0x92e4ed85630b46))) (q (q (w 0x8da202c25d0b91 0x37a11bc39908c2 0x36457340df830e 0x2ac052862c88c3) (w 0x148e00485228b47 0x19be1fc83f70a51 0x228e06c84c11145 0x26524dfc4b9137d)) (q (w 0x2fd41eb4995873a 0x276e05d865487af 0x26624f9c7c30ce1 0xe41e94999888e) (w 0xe8c23443d987b2 0x1b8413449fb81ae 0x188c3e189d88dc3 0x18aa311c6590cba)))) (q (q (q (w 0x2fe232cc7c313b2 0x197613e85a10bba 0x27661688adb073d 0x1efa501c34f15b5) (w 0xb6c16f4a0585a2 0x256c11c82de941b 0x1f24506865085bf 0x124c1f3891b05be)) (q (w 0x1ec216fc9d906b2 0x197632e8a0d8bba 0x1e8440f811f0fa9 0x276432e87cd0f92) (w 0x1ef216fcc0105be 0xb1416f86f90bba 0x12e430842df93ee 0x5e405480ad03fa))) (q (q (w 0x1e942f18a350ea2 0x1e941ce834f01b2 0x1ebc3d987ab0e5e 0x1d3c49b434f85be) (w 0xd3c60085a10aaa 0x24b43d0434f85be 0xd3c3e687310f8a 0x119c3d2434f85be)) (q (w 0x8e4577877288cf 0x119c16f86c90e6a 0xb043f24467869e 0x3054233865d8ff6) (w 0x119e4ad8a03069e 0x119c3f982c10fb9 0xd3e1a78c17069e 0xf1a0a1c2390285))))))) (q (q (q (q (q (q (w 0xf1e1a782df06b2 0x50e1a783590285 0x50c42188130fc1 0x1a941e44143878e) (w 0x214c34f8b6d070e 0x1542aa839d036e 0x7a42e785f688cf 0x12740ae8065027e)) (q (w 0x1e413989f10036 0x4fe0c48bb9068e 0x1c84233871b0ec6 0x10842128429018e) (w 0x1df4260894d0db6 0x30442ee881110ae 0x24dc0c1805515de 0x1684027839d0aaa))) (q (q (w 0xd3c0a1895b141a 0x50e48c83c705be 0x214c1ed84af119d 0x119e2fa80a7814e) (w 0x31c389813f0ea6 0x108421184250852 0x1f54260894d0db6 0x1f043e7804f0472)) (q (w 0x1dbc02a81830aa6 0x1cc43e287a115de 0x1f2c3e4881f0f7a 0xd3c1e381430f9a) (w 0x177427d413f85be 0x168409f8a0d0aaa 0x10dc48841439232 0x237431f865110f2)))) (q (q (q (w 0x20bc050876f020e 0x1545c487d511ce 0xf9c3de89211182 0x6941e787bf055e) (w 0x1e8440f848b0aa6 0x50c3e687cb0f8a 0xb34397413f827e 0xe0408f89208287)) (q (w 0x50c16681510e7e 0x47e09f839d051e 0x2d92157c1130f75 0xafc3d142df81b2) (w 0x1ebc15782df069f 0x1fb21e3c151073a 0x19dc089849d857e 0x1d5227dc39d0aaa))) (q (q (w 0x19dc01d87e708ce 0x253421284230db6 0x60c1ce85550982 0x13c27d82bf00aa) (w 0x1f82233c13f039a 0x155433b8467057e 0x54408f83c7073a 0x2e4c42f411f827e)) (q (w 0xb343a180d90252 0xf1e211866a8253 0x54409482bf0fc9 0x47e08f813f108a) (w 0x23ca089c5fd0225 0x8642154129864a 0x1cec0a881131066 0x20ac09f8827059a))))) (q (q (q (q (w 0x152c1e7411f823e 0x122c16682c9111e 0x47e08f813f039a 0x4fe02986630a09) (w 0x250433583bf0369 0x108c43c889f12ae 0x141459d868f0d26 0x8fc55383390c7a)) (q (w 0x5f42ab804f124a 0x16a449243398982 0x8be1178104877f 0x6141338429027d) (w 0x1b441cd83c0827f 0x13042ab8505129a 0xf061e086d08857 0x119e203867106c1))) (q (q (w 0x141431e825f078d 0x1b5410181b51302 0x1a4c34b889f12ae 0xf1e0be85570d1e) (w 0x18f4359886708cd 0x10ac21184250782 0xf064e8817d0982 0x119c315815f01b5)) (q (w 0x10220afc17d0982 0xf1c43c889f0376 0x13042ab868f0d2e 0x6ee1e0805502fa) (w 0x1d1439483391241 0xf0614783398e82 0xf0402a8183045d 0x1f9c0dd8754845f)))) (q (q (q (w 0x60c06680d90fc6 0x8bc19c803b00aa 0xafc01d828f0a66 0x1e8a0ddc04f0082) (w 0x57a117c1431146 0x18fc0828033138e 0xbcc06c82df0d1e 0x1cec3ee817d0656)) (q (w 0x8bc0dd882d0eba 0x10415f803b039a 0x47c2af804f13ee 0xcac1df88228067) (w 0x1d843f0805502ee 0xcc43187af0e7e 0x27dc02082bf039a 0xce08f855f009e))) (q (q (w 0x1540bb83211045 0x1d843f085a515aa 0x218c3d789670e7e 0x157c0278041057e) (w 0x1a5c36c89a282bf 0x36408286470c92 0x20cc3f680550306 0x57c0898381055e)) (q (w 0x73415f803b0066 0x13c2af89f70082 0xcac3d14033823e 0x27dc02041138f76) (w 0xcc02781510abe 0x79408f4033823e 0x1774428411f8066 0x57e23c846e82a3)))))) (q (q (q (q (q (w 0x28720ddc36d0bf5 0xb0c3ce422f8b4e 0xabc2ed8860855f 0x5463e781510f9e) (w 0xabe22e89db08a9 0x11c423984e9076d 0x143c21e83e685bf 0x10602780408673)) (q (w 0x1c3a12cc25906a1 0x1c5a1a8c17f02de 0xd461a8877302da 0x20da188c3111585) (w 0x31422b43818bba 0xefe2228479164a 0xce21e0c53d0dd1 0x15454e43c7899e))) (q (q (w 0x10ae0bc89810813 0x10f607a80ed06ed 0x4e08280130201 0x119e0ef83a30c65) (w 0x98c17d861d0f6d 0x2bcc4e744fb8306 0xbe017803102a6 0x23c00981050006)) (q (w 0x130c33381ab0c7e 0x1fc282403181b2 0x293431f86d1020a 0x275c082407f81b2) (w 0x192452482ad0026 0xf6c21386d90d12 0x19b4339807f097e 0xd8c17d82f104c2)))) (q (q (q (w 0x36430e8ac706c2 0x156c2a3407f97fe 0x10c5a841538a32 0x3045494261950a) (w 0xde41bd846e884f 0x152e17a878c8a7b 0x1e322a9c55b0a59 0x88c10145f585ee)) (q (w 0x27b2111c26700a6 0x1324435466382fe 0x2a410d8a828cd7 0x1ede0fa87ac8e1f) (w 0x204627384e10ca1 0x1ada325c5690c95 0xcac30246b78bba 0x83e25c820e9027))) (q (q (w 0x17342d583b708ed 0x219a431c6110c26 0xe6c234486b959a 0x228e26b89e2911f) (w 0x230618c81410a2d 0x2c1a473c4cf0a21 0xbdc327491182fe 0x250623e8458924b)) (q (w 0x1020afc4d702bd 0x124c22a496785a6 0x1ce60b9873893af 0xbec54f8b6106c5) (w 0x191c34b8b4505e2 0x1fb402a80d9020a 0xafc41987bb1006 0xd8e49a82cb0592))))) (q (q (q (q (w 0x27b24ecc0bb08b1 0x10e416b49db830a 0x157c2e342d78862 0x27b616687d493c7) (w 0x1f524f8c5d910d1 0x19dc24e4a038596 0x11f44208555073a 0x12763dd848f1066)) (q (w 0x10ac56384bf0d65 0xbf430e851f168a 0x1a5c36c89a310d2 0x36408286470c92) (w 0xb2415f88030fda 0x49c02a882110ca 0x11f4420848b109a 0x1d2c3dd848f1066))) (q (q (w 0x12fc1cd86da8857 0x109425885068a3f 0x1b6428f86b30cef 0x18741b18649158e) (w 0x73406c8869020a 0xb2415f88030fda 0x123c419882110ca 0x11f4420848b109a)) (q (w 0x154215876b0abe 0x217c3dd848f1066 0x200a1b1c74b093a 0x21341b181830592) (w 0x8ba1b1c74b0916 0x2f5c52243af875e 0x217c3a788328857 0x17842a78af90272)))) (q (q (q (w 0x8a411a81ac893b 0x24b4419474f8422 0x111424e88409347 0xafc14e87ed08ae) (w 0x24b43f6449d8f76 0x280c1b1849c941b 0xd8e3ea89ed0e96 0x73a24ec5db10d1)) (q (w 0x27b6147802511ee 0x14960148525039d 0x117238dc1770e35 0xa3c4f683cf0a4a) (w 0xa460749ed8916 0x60c17b867a9407 0x280c59081ce941f 0x165c4344a11851e))) (q (q (w 0x200c38d8a0f0ed6 0x217c49687ed0582 0x724108823513a6 0x2840128453039e) (w 0x27b4426828f035e 0x20cc02a847d1082 0x963dd874b091e 0x274c2cbc5690e9d)) (q (w 0xe640f6474f846a 0x46436787850c4e 0x4cc16a8bd70236 0x14841c9814d0b2e) (w 0x8c4119874f0a4a 0x27b4426828f0392 0x1dac012847d1082 0x1540d788030e36))))))))) (q (q (q (q (q (q (q (q (w 0x1eec3a5848f1066 0x7b612a86628237 0x62403d84330105 0x155437581ed0e4e) (w 0x162c0048be310be 0x116c57d84470a52 0xe543a5883300aa 0x213430e82f70ad2)) (q (w 0x20cc02a871b0ed6 0x1e7443442558e96 0x46c00e802104aa 0x11f442089ed051e) (w 0x123c0d78803004a 0x624092401d8f76 0x116c0a7814d088e 0x187417b81ed0e4e))) (q (q (w 0x84c11880070052 0x72c0e7855710d2 0x7442b8a2b0066 0x6bc401871b0ed6) (w 0x21044f6884d051e 0x123c419805508fa 0x7601287bb0e96 0x10a43c2892d0705)) (q (w 0x1042838a6d10be 0xbac17f8869009e 0x192448186d90526 0x2a40bc81070c82) (w 0x863a58055051e 0x217c49682c10fd9 0x1eec22d84470856 0x210424788330e96)))) (q (q (q (w 0x110c2e4411b88fa 0x189c42f8399045e 0x6740c587850dd6 0x8a41188233029e) (w 0x46c45f85250a4e 0x15423e8841109a 0x1eec3a5848f1066 0x4962b489688237)) (q (w 0x46c1c981ed95f6 0x8625a80208237 0x53c22d84a7151d 0x8c40038029029a) (w 0x28ac0e581cf0426 0x21a4010876b0236 0x21343dd828f035e 0x2104247883313da))) (q (q (w 0x7600e802508fa 0x210400e88950065 0x27b4508848f08fa 0x862498b20803b) (w 0x276a012c28f039e 0x21a2019c429056e 0x9208dc04f0c3a 0x7600e84931406)) (q (w 0x86c080402585a6 0x20cc4e088408397 0x84e105893512ee 0x210410dc0410939) (w 0x84c42f856712ee 0x2772109c74b051e 0x1272114c4bf0846 0x8c62cd85c30b12))))) (q (q (q (q (w 0x1240ef8b9b0209 0x12c440788688467 0x141c55486d084ab 0xf0c4ee8b4d04aa) (w 0x215c118875b0bfe 0x25441ce88650bba 0x8c641080d90466 0x3640ee832713dd)) (q (w 0x8c410d885e84ab 0x213441982091082 0x15dc1e7893512ee 0x29405480ab0ed6) (w 0x1d2c1478ba30426 0x86e16788028427 0x5fc10d42318306 0x145c26982d70e4e))) (q (q (w 0x213424581690a22 0x118442042318462 0x82c16189770fda 0xbd4149867d0c8e) (w 0x6bc05482cf1006 0x2c0a149c74b0462 0x144428b878b086e 0x46c426848b031a)) (q (w 0x86c10589771082 0x8c410982930ed6 0x11144a042138e96 0x7401282128463) (w 0x2ac5f5421386c6 0x8cc0e58255014a 0x25da0e5c0d9073a 0x72c419420b8416)))) (q (q (q (w 0x1fb44708215126a 0x10442f85770586 0x5bc1058841009e 0x1d2c147882110ca) (w 0x1e14012801d0436 0x761b18213093a 0x21b2012c0551589 0x61c0b041cb8892)) (q (w 0x51c18f814e82c3 0x84e1f683868417 0x5ee17e817b06c9 0xb5410dc57712ed) (w 0xae410380648527 0xd54005807d010a 0xefc5a581a90456 0x145c2f38141063a))) (q (q (w 0x115c2f985fb168e 0xfdc1ee8b25044e 0x1364575841f07fa 0x11140d2829308e2) (w 0x1f628c855280cb 0x2532103c4e303cd 0x54a115c17900aa 0x11aa0a9c5190566)) (q (w 0x13343dc81d90c6a 0x230a159c39d01ba 0x164c5d842b782e6 0xb5e20485048573) (w 0x21e45ab8a0108d1 0x2cb45e542ff81b2 0x2c8218ec1910932 0x103423a431f8932)))))) (q (q (q (q (q (w 0x13543c5850f0212 0xae085802a86ab 0xd8e3e3838f023d 0xfe428b810d0055) (w 0x17cc38083fb07fe 0x157c1db402b8bee 0x1428b81090a16 0x194401585cd049e)) (q (w 0xb4c1b18355078e 0x10dc3e98499063e 0xd8c1aa83c70ca2 0x1f4c24c831f05a6) (w 0x1f2c2ec824f0aea 0xb143de402b863e 0x1f1402983a5021b 0x157c2ba87cd103e))) (q (q (w 0xb4c3d0831f0f96 0x1c4c13385e1049f 0x145c48381a306ab 0x13dc16984370f42) (w 0x136c32887c70932 0xd8e3ea84d109ae 0x1ce21c1c5d90f95 0x133c3e3839f04ce)) (q (w 0x145c3c584370ca2 0x1dbc16987a106c6 0x12645888713063a 0x2bb438182b6870f) (w 0xcc41c389070c32 0x1e841b184b909ee 0x1c4c18e876f05a6 0x43608684991622)))) (q (q (q (w 0x1f1c113824f1269 0x42c4b2889708ba 0x2c443898267032e 0x2814015831f0932) (w 0xae08687d311b6 0xd52086c0e10e09 0x1e8424c802b0a2a 0x2342127c39f05a6)) (q (w 0xe64330847510fe 0x14c15bc3a50402 0x1f342a787c503b2 0x1f1c57c85e1090a) (w 0x24841338329049e 0x1e843b78713073e 0x3e4169831d0a2a 0xac18f87cb0932))) (q (q (w 0x436074810c8057 0x25da127c139023d 0x2fcc2fb431d8ad2 0xb1444e818f052e) (w 0xa4e14987d30bc6 0xad42eb83c108e5 0x7f414942978562 0x1f4c4bb85e3052e)) (q (w 0x7f618e844508fa 0x138432888d90699 0xc740fe88fd0836 0x1f4c2f1847d088a) (w 0x17f42dc88aa83fb 0xa4e3e985e11392 0x29bc06c82c30f79 0x1043e6881f0aa2))))) (q (q (q (q (w 0x123c249811f0e62 0x12e42cd82931162 0x1f1c3e988fd1392 0x9c2149c7cb03fa) (w 0x1dbc3de87bf16ce 0xd041a1833505d6 0x13c2f18b830bee 0x124c3988041103e)) (q (w 0x1f4c0fe87c7091e 0x1b4453642718526 0x15dc08f4293949a 0x1f4c13885e111ae) (w 0x7f65ad81fd0f8e 0x1efa138c5411021 0x236c16787310432 0x225408f429783e6))) (q (q (w 0x18241dd87d30563 0x1ef414b87cc8683 0x1f4c1a082c312ce 0x1f1a14bc1fd0faa) (w 0x264a10dc2970436 0x1406243418876 0x11341db84570687 0x111423e84731656)) (q (w 0xd8e3ec845686ab 0x111457c8355004e 0x18241dd80f908fa 0x4321aac2970f8e) (w 0x1cc42228487004e 0x43614b87c706aa 0x13cc1f08b21072d 0x1f1c24384f70776)))) (q (q (q (w 0xe1e30481fd052e 0x248417581d91251 0xe1c27186510632 0x2c438283b30f9a) (w 0x2cac4b28455004e 0x1114086873708e6 0x1f5430d821b0f42 0xb443df817d03fa)) (q (w 0x1f4c1aa8731090e 0x2c63a982970f8e 0x115401382271625 0x1f1a086c47d088a) (w 0xe1e14b835588fa 0xe14322438f9642 0xdfc21e81071472 0x1154013834d0142))) (q (q (w 0x60c16a844512ca 0x1e841dd80f900aa 0xe3c3e586090436 0x1f4c14b87c7070e) (w 0x63c398421b86b2 0xa5c3e380b10436 0x86c08687be8437 0xa5c3e380b1071e)) (q (w 0x2c630483bb0fa6 0xb5407a80ed0e09 0x1f1c0d28065164a 0x7f40f9811f0916) (w 0x1f2401586090776 0x19628e87d30162 0x1e84076c577079d 0x19605887c900ca))))))) (q (q (q (q (q (q (w 0x1f2c05888f70f91 0x15a43e5406580ca 0x2c603285d90bc2 0x17341e2853f02bd) (w 0x7f624180b082bf 0xc8419f89b30edd 0x1f144968bce8437 0x1cc42bb85750f42)) (q (w 0x7f43e387cd0056 0x2f3c4968b9e852f 0x1f1c14b82cf0f42 0x1f34015873103fa) (w 0xa5e50481328057 0x278a1a6c30306dd 0x268457c85cb0a12 0x24b43e687950b4a))) (q (q (w 0x1f1c0d087910f8a 0x1cc416787a1179e 0x12940a5438585a2 0x103c278823b06d2) (w 0x2dfc52d85c3052e 0x157c28c859913c6 0x1e542d289911342 0x52e3e480650bde)) (q (w 0x10fc3898b9b1305 0x16b41a6423b81b2 0x86c389860f0502 0x1b1c31f86891306) (w 0x36446384650c72 0x52c3e681d90f92 0x1cc45e787c7070a 0x86e16787a105a2)))) (q (q (q (w 0x19442d682b912f1 0x17a42a280670b8e 0x18fc5e340678bd6 0x19c10d8639033a) (w 0x7643e285750476 0x1f240a587cd125a 0x1e8439880d9070a 0x1f1c16782d1179e)) (q (w 0x52e27586a080cf 0x26444d0855f04e1 0x86e0fe87c90b4a 0x8ee3e28b9b1311) (w 0x1f3406881d9090a 0x52c3b781710436 0x2f3c03381fd0f92 0x19c16787a080cf))) (q (q (w 0x19c1cf873080cf 0x344462406786b2 0x17f409c823b018e 0x19c3a9817908be) (w 0x7f43e482d10e62 0x1f3416787a103b2 0x7f623e8bcf0436 0x16944118321052d)) (q (w 0x1e8402a892d0f9a 0x1f1c1678bcf0bbe 0x1f240bc88b103fa 0x1cc403387530916) (w 0x19e0588359140a 0x16620fec5690705 0x86e181830f0b52 0x291211dc80b0c0d))))) (q (q (q (q (w 0xdbc181821b0b52 0x1d4c140823b0642 0x260c0b481790e26 0x1f34179863f1312) (w 0x2f3c2ef80d9125a 0x124c3e387310982 0x1f5430b85ef08fa 0x1e84058806500ce)) (q (w 0x19e05888b1059e 0x25ca138c4c117a5 0x10e2a385490086 0x19c3e481e50055) (w 0x11c425185d68057 0x274a033c091012a 0xae60f380958b16 0x9961328a5d076d))) (q (q (w 0x2542187c0a108ad 0x27621a6c04d0092 0xed21b4c395088a 0x1ef2130ca8504c2) (w 0x34c06c876f0696 0x1fe0c1807e870b 0xe1e24380e70c01 0xe3e23e844508dd)) (q (w 0x22c21cfc58d13a5 0x133c5ac43b38776 0x18402d43b787c6 0x1861ee878e80b7) (w 0xf062d584e7129d 0x181a1d7c559075d 0x2ec48043c38b0e 0xe9613383a48177)))) (q (q (q (w 0xde21c1c38300c9 0xe3c51f87370122 0xb9e26382e6878b 0x4f21a1c00b0685) (w 0x10ec04e413d8302 0xfde2f18b9c813b 0x11f401383c512c9 0xd3435a43ff888a)) (q (w 0x10ae5a084568813 0x10f63dc82d30e91 0x62413b833303fd 0x92e299824a83ff) (w 0x258a13bc44f1265 0x5bc3a643338896 0x110e2ed883e887f 0x5ea225c5db1061))) (q (q (w 0xe341cf417b84ce 0xf741f084ee873f 0x271c33c8950889f 0x54e2ad815288c3) (w 0x92615482490555 0x936303824d0c05 0x46a154c4df170d 0x134419c411b8c36)) (q (w 0xe1e271838688d7 0x8ba237c199134d 0x13c122422f8ab2 0x128e2aa8994848b) (w 0x25c2252c57d1535 0xe6c11444a78312 0x962aa80248453 0x306a266c2670db9)))))) (q (q (q (q (q (w 0xfbc36544db82e2 0x45e209811687df 0x8ca0e9c0c103a5 0x614019423381aa) (w 0x29e0bc80a68067 0x21a04ac38b0129 0x13241e1408785f6 0x26e21e1c6f307b6)) (q (w 0x1ea2209c437085e 0xfa630c83e90e06 0x100603785930801 0x13be0c180d91225) (w 0x38607080e90df9 0x49400683b1045d 0x122c5da40e98a32 0xec626b8494845f))) (q (q (w 0x5dc19586ed1025 0x142626c851089e3 0x1fec175849b0e85 0x17dc42f877f023a) (w 0x11ac26984a1162e 0x1e2c2888b750bca 0x126e41c848b009e 0x143419c842f16e9)) (q (w 0xce624589310936 0x1f340a0835b0b41 0x122c19c8517039a 0x4e4076811e8673) (w 0xce641c8339123e 0x13545ba89311181 0xf1c57583ff12ca 0x28b219cc3390906)))) (q (q (q (w 0x84c1e4435b89aa 0xb3403242138796 0x1e2c21b8af68793 0xf2e24c819117ba) (w 0x1e241338b0d0e49 0x115c41f80b90ed2 0x1e2c57b8447099e 0x3e421e84990a22)) (q (w 0xb343e982d11002 0x126e3c182c50fd6 0x1cdc3928899107d 0x4240d1850d0ed2) (w 0x1e0c21b849b0336 0x3e421e82c50fd6 0xb343e982d11002 0x20fc26c87828213))) (q (q (w 0x26fa24dc1a7161e 0x1d2424d868712be 0x12862ba896a8937 0x134e0dc8b2910a9) (w 0x1e0a285c4d707fd 0x3b43dc450d91aa 0x68c4b787888a2b 0x2eb43c141a38ed2)) (q (w 0x149625c84df0a43 0x2172290c4b90a41 0x14542fc852795f2 0xf2c28b453f8656) (w 0x126429085458322 0x126e29288690936 0x1e0a290c92d0a4d 0x2bfc42e82b31212))))) (q (q (q (q (w 0x14540f9853f10aa 0x1d22159c32b0936 0x122c28a82b30a42 0x9862d882608567) (w 0xf2e24c83cb121d 0xf2c08484990a2d 0x126c0cd81a28937 0x1fac16887831002)) (q (w 0xf2428a82c50796 0x15120cdc50b107e 0x201c3f541a38932 0x21a441f82c50f06) (w 0x145a0cdc1a30336 0x42424c89650216 0x1432084c19b0346 0x4243a480c701a2))) (q (q (w 0x12841db8af68337 0x122c57c8b2d13fe 0xacc3c888308347 0x20c20d1c1a3107e) (w 0x2be446b885d125a 0xf26434850b107e 0x4243a485150346 0xc3c07e41a38916)) (q (w 0x76415686870c8e 0x11140cd8af910ba 0x122c19582b3107e 0x145402a81a302d2) (w 0x14541e481090e92 0x3f624581090e92 0x3f607e81391061 0x3443c188ad0a11)))) (q (q (q (w 0x134c012419b89ee 0x66c15586850cca 0x20fc24182c90fa6 0x20040848749125a) (w 0x9628a81d901fa 0x192084c9e50fa5 0x21540cdc5dd0592 0x20c407e88010ade)) (q (w 0x962458527004a 0x1fac2ee82bf00c9 0x84a012c855004a 0x2c8401240fd8d3a) (w 0x5c43c140258916 0x192436c89cc8347 0x172c4d742b38c7e 0x7be1da81ee861f))) (q (q (w 0xa5a1dac2671549 0x139430842978b4a 0x111c56e43c98bd2 0x87457b82890bda) (w 0xe7c28c8aa10752 0x944254095812a 0xe7e02a88708513 0xea608089c3020d)) (q (w 0x1e02126c4c10499 0xbc432743cb8982 0x126e28c83828933 0xf3a269c27b1309) (w 0x3da0fec06503fa 0xf1422b4007800e 0x11845a64509888a 0x262404680a7019a)))))))) (q (q (q (q (q (q (w 0x1f043e78679020e 0x1f240c180650c3a 0x15401587bf03fa 0x101c381824c811b) (w 0x1b544e640a78c3a 0x13ea126c68f0d2e 0x22ec07141b38366 0xcac1d340e38986)) (q (w 0x143624980b089f7 0x1e4c00a81e303f5 0xf2c0c183a9014e 0x1e82000c0010cbe) (w 0xd41a680010586 0x108c1ed86b30d6a 0x1b0436a8a550a0a 0x12c434c86490cd2))) (q (q (w 0x1c2c3838709095a 0x4cc2cd8797117a 0xf2c26087bd0abe 0x1f3c3e387950faa) (w 0x1f14032861d0f82 0x7f43e487310306 0x56299802b0f7e 0x5600a847d0161)) (q (w 0x29e211839b1299 0x56286849b0029 0x92a0f1c4bb119d 0xc43de41fb8dc6) (w 0x38c3d084b50586 0x18743e080d315de 0x7f43e4818300ca 0x2622125c02b0f7e)))) (q (q (q (w 0x60c16187a1137a 0xac3df81fd0f92 0x82452c89dc8737 0x162c51085310972) (w 0xf240f386510eb2 0x7f43e4861d163a 0x15a401587bf00ca 0x28644cc81e68413)) (q (w 0x1a3c2e183610b56 0x2aec135858d0eb2 0x824190834516fa 0x18741cd87bd05aa) (w 0x7f43e4818300ca 0x1dbc2b4802b0f7e 0x9a2104c7310496 0x20642cd81d10c4a))) (q (q (w 0x172c2e981af0c1e 0x49402a85550a62 0x79c32887a10b16 0x1ef458e83c90586) (w 0x82406380d9070a 0x1cc42b4824b0ede 0x41c00b84a2835f 0x60c31f86a5011a)) (q (w 0xac3df81fd0f92 0x10942118b6d00aa 0x1e8402a8555129a 0x1cc40c180650c3a) (w 0x1f24260802b0f7e 0x8643de82c303fa 0x1f1440f81af0faa 0x7f43e4850d0e62))))) (q (q (q (q (w 0x543e6802b0f7e 0xecc05883550706 0x173c30a40158162 0xae2118504802f) (w 0x5a02fc0b700bd 0x14dc29d859b03a2 0x11a400983a0802f 0x23620c87d080cb)) (q (w 0x52058c5ed05d1 0xc3400a41af858e 0xcac0ec853883fb 0x14642ac89ae8413) (w 0x9a623c88e68497 0xe5a135c5db10a9 0xb1e22b845b091e 0x52174c5dd0029))) (q (q (w 0xd162ee830d859a 0x6b21aac04f0f71 0xd9c457833b0b1a 0x86e1b5821a835b) (w 0x14aa0a9c5a502a5 0x209219dc11f0ad2 0x246219dc33b12ee 0x25dc3d643678ad2)) (q (w 0x122c590891886d7 0xd9c19d4383904e 0x4e416785db1062 0xd9e2ed89e48677) (w 0xcec1c2c2c90029 0xe6e27086008677 0x521d0c3ab07a5 0x176c00a42bb8576)))) (q (q (q (w 0xeae26784808753 0xece0f4807704b5 0x1faa1e9c2cd0e91 0x122c3f044198752) (w 0x120657f862908b7 0x171a22dc45b15fd 0xb2c1d440438086 0x133e24087eb0937)) (q (w 0x2bfa20cc4810831 0x130445e450d88fa 0x1ccc0c187950fda 0x166c57f87d70926) (w 0x156c28c845b0266 0x1064164850d0fbe 0x1acc00083da8a1b 0x141408384230006))) (q (q (w 0xb416487d70306 0x1b5452a85a703de 0x1a6432486690d82 0x130438587070e12) (w 0x1545d487ed0f2e 0x11f439987dd0fbe 0x12b42588493091e 0xec299850d096a)) (q (w 0x12043f58aff0fce 0x146422d81330b36 0xa3c26787a30ab6 0xb243eb40018832) (w 0x116c20c80010c3a 0x2eda000c4810fd6 0x11f44e5402d8c2e 0x146401688010082)))))) (q (q (q (q (q (w 0x416082c5057e 0x1e54434402d95fe 0xb430e861b0c52 0x101c339402d8a32) (w 0x1a5c1e189fd0516 0xacc2128903113e 0x1a2c320863f0c8e 0x130402a8183020e)) (q (w 0x101c5b9824083df 0x1b5459d83c28483 0x1a3c34b824d113e 0x294315862d0482) (w 0x130439681ef0156 0x218440e847d107e 0x25441841ef8306 0x1ee4162874903de))) (q (q (w 0x5429982c315fe 0x156c099859b057e 0x25628c879510d2 0x3a0f7c2bf0751) (w 0x7bc04a427784ee 0xa2e1628748812b 0xb400086290129 0x2562ed8800805b)) (q (w 0xb415f80150c52 0xf1a016c0010582 0x176c14443c38906 0xafc00a88950833) (w 0x4161802d0002 0xb652a84608003 0x253222dc2fb0ce5 0x11cc23883990972)))) (q (q (q (w 0xb5c10787188903 0x83e02a8481018e 0x120626388d31289 0x1d72267c1f50029) (w 0x5c44c4450d8a96 0x5228ac8310f06 0x16945044521857e 0x1041c045258f2a)) (q (w 0x14ae2ec87e28a4f 0xb2c02045398002 0x123c000811f0926 0x14e629c87eb15f2) (w 0x2be429c847d0fbd 0x5400085268a73 0x149e29c82c5057e 0x14fe10882730b31))) (q (q (w 0xafc29380010211 0x542ed85390a86 0x2772000c539057e 0x17643fc41098842) (w 0x14e615f82e88a4f 0x151602083a910d1 0x2be22a4c3bb0675 0xb2c2a2445388a6)) (q (w 0x259442087bb05a6 0x15c1bd455388a6 0x2afa2acc10f00be 0x1512105c20b00f6) (w 0x114c4b2884106ea 0x215c11b898c8acf 0x1aac43f837f03ce 0x41431f82ff0c8a))))) (q (q (q (q (w 0x8de2d380d900aa 0x87414385ed15b9 0x8dc1f082c70496 0x4cc20b85a9000a) (w 0x158441981f30542 0x4166874b0306 0x11442af89651082 0x3ac359413395f2)) (q (w 0x215c1758557168a 0x4cc2e98519053e 0x46c43282a10076 0x1a5c32286ab0a3e) (w 0x41432486d90c8e 0x60c2b0883300aa 0x74166874b01b2 0x4ce00089651082))) (q (q (w 0x4cc11bc4bb08c9 0x364082863f10f2 0xb343a580550306 0x259442085530ace) (w 0x20cc000884d08a6 0x4ce0f288030ac2 0x8442d48a450b31 0xb442a242c78abe)) (q (w 0x2102099c1330592 0x27c2099c1330a86 0x114642b81f3023e 0x215c3dd82cb05d1) (w 0x114400e813300fa 0x15842af89771082 0x1f600e813300fa 0xd2099c0d91505)))) (w 0xb2c00a4035911e 0x53c0aa814c85d3 0x14d80de 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892406),(1,19949194611137382822494212),(3,6715326495144419573893),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,99515802632220),(9,1261025489527685125),(10,1474612),(11,7261734054629727131314445500604486),(13,7674638256168252850309),(14,17047003262),(16,1876121),(18,16913277052),(19,14497235077),(21,106390194929471083222999072),(22,65969876568185734030741041998471602201),(23,232759023920552554471440326663),(24,16118654181955354913900530910475026457),(25,316941969902712713205172740113),(26,465523892125557326400481637227177852452868),(29,1491011),(32,1139537711398584407),(33,8781695141208057839798),(39,16979599447),(45,950370032562618505),(47,65287897924442826694860933),(48,1144037465621373086),(49,626448742861052901885496926262),(50,3813808562814048273380929668880884341988835346),(51,68312389455026564260602003),(56,108313439338637),(57,9408911461860494270609),(62,17047543934),(63,20771337609743961784390301034488209425),(67,96718788498638894191026193),(69,62871706577752443885592712),(70,126457260597391),(71,28412155085388391460806675),(73,316951037510550711912844738592),(74,138551350526005),(76,548888),(77,303566435420301727351683638885278209376392),(78,61963351929505397001486471),(79,100615985537171),(83,2596405950115504678759645254516744),(86,28412966809682178847457300),(88,8080529691580627828890),(89,846764701547470995),(93,118757524578437),(94,14429888665),(109,1540282755446136851),(111,110511590187161),(112,8265109703064537825376),(113,316941969902775766349070458902),(114,314466089639674506419445637140),(116,1040457422635303047),(117,7140220307840622786016731407319048),(118,1843369),(119,6752265023136403062824),(126,54500457445390403898905619738776354820),(127,10330847735215691055112),(129,507587455961990950708201242668),(132,517497625626608359539504054294),(134,9335079440222996930717),(136,115457101809195093984813111),(137,9371765736939972976680),(139,4239536171769933726358021428469917),(141,1143985230362370113),(142,118761349947545),(143,1139536063473451095),(144,140202632405182),(145,3800421132487614603286),(146,125909249663172),(148,21103644591356310488466182758950354988),(149,19647073881740212246355976),(150,9334836215053907296401),(151,96718788354523707256053781),(152,1148557006959206557),(153,84628017399257081986621460),(154,140202162643094),(156,201),(158,10330613570575056158737),(159,2596405950115504615701551742484497),(161,99517076930584),(162,4624854909797813294788254985568404),(164,539065757831043960501898758054120083685405),(165,1148536115432775837),(166,61964495758257750625460372),(168,12282396779),(169,140203236565118),(172,1139541561568633005),(175,5172635967072812137148966724362440),(176,999886538988003475),(177,10330505479785952755729),(179,127557174878342),(189,96718788498638893922623505),(199,14429692057),(203,139103321718937),(205,12953026661),(209,9297870650066969305113),(210,76472970819351583693217972),(211,11437553330685716389913),(213,3210026233039891406868),(214,76775349870732975155962015),(215,12953395252),(216,105563384447030),(217,2535558721303479567159450054754309),(218,89464348029149190027550728),(221,139104060186785),(222,139101174227101),(223,6004316231099598000573751083728900),(224,16980418729),(227,8560320698774204096645),(229,118760410620051),(230,16980025501),(233,68916151262439593802465437),(235,7895918079571503816727),(240,38688836253903923871735833),(241,38689205310399632579805216),(242,1892577),(243,125908712800453),(245,819741999438700567),(246,125907840303252),(247,1499261),(250,8412530502476195242009),(251,316941969976585257892931043360),(252,572004986129932319),(253,70617793114729892649027562768291143746),(254,139101174472756),(255,58337201659966613343051918),(258,1035941177416278183),(259,8449613206687204286623),(260,316951037510582242057031966761),(261,2810175680719974772841096334223388616453881992),(263,294039692281700512898998135673853025976345),(265,812186592599971412728172576772),(266,316938946591989954306904424473),(268,38387195238940657437827097),(269,76170886965428710440149149),(270,12483674284),(272,792374717153412948367394471956),(273,2109551357672841624852033526038545),(275,1067478469435760772),(276,38689205287875036433350678),(277,21269757543346214070117573646639931417),(278,8560262141533687939208),(279,140202833338525),(280,14430011540),(281,3800358072195683131399),(283,1540284404982276118),(284,17114833055),(285,4722938491703528972310),(288,8194885800190729672730778962042912),(290,76473081297118850762317849),(292,93702598165046503502168070),(293,127008962420909),(294,11843386225899334131744),(295,139103523110999),(296,92362466721816),(297,17046683720),(298,31133049903833238445875225),(299,711652309847171095),(300,9372022455321329352886),(304,1148544913942167752),(306,631418941461512557183219908808),(308,123709756727456),(309,138553766740021),(311,846764701413154949),(312,38690312137559852588654617),(314,105015642783903),(315,8338856175002692501651),(318,139653278580789),(322,77078356052838589461323934),(324,16912449632),(325,138550747037720),(326,586852495141521617315425583283),(328,1540300898059345987),(329,316941969902775761950352859161),(330,139101979713693),(331,1148545463832002657),(338,316932297389270077608584019990),(339,3837386676580274069545),(340,1148540514217484384),(343,70126147119319534840119449),(344,139101644062807),(345,10367646700002570002464),(347,2475676756727030871907466699316289960468070408),(348,1040457422635385037),(349,12953509940),(355,1135034111502966881),(363,2596388618047743746819472662667286),(365,140204712779935),(366,16980271292),(367,569517707998579934007720591494),(370,13023977846617617973310),(371,106390195064580722183626777),(372,1384500),(377,15237582615368918556697),(383,1022608598670675382811293573145),(384,14430126276),(385,106115557081245),(386,139101174472878),(387,103915996954781),(390,1253428),(391,1130531065188229293),(392,16980123821),(396,139101979844796),(398,1876183),(399,15369773209),(409,1139534965237276850),(410,140200686117036),(411,869299739899117598),(412,1139537164662710374),(413,1581128),(414,1761476),(416,1139538262832316561),(417,810733705035423879),(418,1253477),(420,140204712648887),(422,14647043593583743614985),(423,99517077045288),(424,864777999537676313),(425,1144019871287656606),(426,756675664220446760),(427,16980590821),(429,123709555400911),(431,1012738319093439244299231444996),(433,65289742702434638481252484),(435,16913301557),(436,1031443076353302661),(437,127554623815720),(440,7563957791726800871560),(442,1892505),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(448,125358687567925),(449,109957605818421),(450,1581108),(451,120410952949913),(455,14899929286),(456,14698610836),(459,1026932878649892996),(461,1148538315999994006),(463,2596388618048186468677241691906068),(464,70125667467950870096281735),(466,255046176052570540550318596104),(467,96718788372538105765789725),(468,1474685),(469,123709756727497),(470,7969961829224622055559),(471,127008962699471),(472,9408852906269715611783),(473,71938096854073946101915783),(474,2596405940442917323033768846565384),(475,1035951624051941576),(476,4827783005190447967763901656973446),(478,105557411676184),(479,8302003206055699611794),(480,140204712845519),(481,139103322202327),(482,122060220309636),(483,1139534415481471191),(484,140202430939295),(485,38388006895679900658098201),(486,188022797295683),(487,1900769),(488,900803498021822473),(489,138550612819992),(491,584376917884746612275928268968),(492,8560262142083443753095),(493,15053020595190753755202),(495,112709740839044),(498,1860056471602651206),(499,139102919524552),(500,38388006850631809420746777),(503,307041169708493862060008423452),(506,138551887700040),(507,17114833118),(511,1818839),(512,936861435589664925),(513,886471458323293278057397870624),(514,129757943038001),(515,96718788507646093580116000),(516,2150158270771006149771421596925961),(520,118761349980313),(521,1026944424730042468),(522,108202661339699891323461673),(523,4848070369274782622717381442863238),(524,16912220213),(525,140204712779966),(527,1026939476390805704),(531,123709488013469),(533,115458653732888),(542,138546786926616),(543,5829873724570430832665),(545,138552827101237),(549,138551887462453),(550,8486475169636828758163),(551,1144037465621446861),(557,123617277219031559224901678),(560,8052809885368284702762095335383058),(561,140201625485471),(563,3837386685925652897799),(565,1148557008301678808),(567,846763051877277829),(573,15369691337),(575,125907571515539),(576,316951037030858788857664765983),(578,1761481),(580,14698610884),(582,28412966733120985450618902),(586,999917878962176135),(587,29319919505384022590332953),(588,316950431387276292734308319254),(589,1384573),(590,139654889193525),(592,15101255881),(593,99135717629532080812924953),(594,4095636594410358423596),(595,67102135271649454511538321),(596,106113073070104),(597,569519521424225367597751271558),(614,38688024583643434395549713),(615,8412152194057900466201),(617,12483698833),(621,38689205287875583370534932),(631,316941969976585269987894550553),(632,316951037510406578031393218585),(634,125907571744921),(637,792320315454780923693266034717),(640,345764107516461582118808967110381446242440),(644,122060287959172),(645,17114603735),(646,495223168507026963970325389343),(649,123709957972128),(650,5679698671254388260722213331869718),(653,96718788228421268288020505),(655,240186664672854735527751106568),(656,1499188),(657,981900731069595794),(658,17114652862),(659,125357211492416),(661,125356540403766),(663,140201625657503),(668,1499237),(670,8191327264453851922564),(671,9298230997419579269265),(672,130857454641328),(673,1892567),(676,1646785),(677,4685909879623765975069),(684,4381522933448164993406141788733585),(686,123709958062285),(688,1892553),(689,13208364209366677250121),(690,103371681004228430906794071),(696,31133418946813199529615377),(701,11437274089914821238809),(703,1387199398966370324),(704,8412688190593480327300),(705,1589827299619561545),(706,38388006954235494054682697),(712,31133049917325893372657672),(720,126459138850869),(721,15089733919008555704326),(729,1265568126448885833),(730,591805162288193768964094099480),(731,1144045712428351662),(733,140203370487985),(736,1148555359033942175),(743,1130507972356915350),(762,4686035998006323879967),(783,1751936540138848260),(784,257515709381291294091886362632),(785,5984004101564573910334227410468870),(788,139103724937313),(789,1823994134176776196),(791,1126024165750956215),(792,1544805049455853630),(793,31435871731111196889497625),(795,3547445),(797,140204511191199),(798,106390195064580722116526109),(801,3449113),(803,3514649),(804,3547417),(805,8449626707038980866180),(806,3416349),(807,38688024583653881769361430),(809,972885281450541188),(810,70126147096801536703266948),(812,8215069157966257656968425051930630),(813,125354794983452),(814,126450682822710),(818,3481897),(819,1860034479222349855),(821,12618144960200965808201),(822,1783483730447679532),(823,1044961022799651021),(824,14905446628856040898589),(825,1842030525603495980),(826,71937838568131166416920721),(827,106390195055573521922596896),(828,10330568516987066195975),(829,18135842811238431282331656),(831,2596405950115430860254854154289160),(832,1337638912679927846),(833,4722938491703528972326),(836,3547447),(838,756685010740740136),(840,6936691930377139396748),(844,3547457),(845,176475777458198),(849,307041169708493860410606764060),(851,118210990350469),(852,3449161),(853,3481929),(854,3514697),(856,3318109),(857,14942340130748496445506),(858,14610298737421724516418),(859,1026900988382969909),(860,900800198816596040),(861,864771401797632064),(862,9408979000460064317536),(863,6936754981872038215825),(864,3449175),(866,316941969976585257893065359392),(868,17114833089),(870,1134987379439861884),(871,1143994578694602878),(873,1265581318641999894),(875,963850593599782998),(877,28412966809682178847457288),(879,255046176679795866753950859272),(880,14130701413602044862537),(884,15436906723),(887,819735405523927094),(888,2596403464562838815329111993745430),(890,1013431976446255264),(891,1035908187637710950),(892,128105319268406),(893,684627416702812184),(894,1008886589873487968),(895,3416445),(903,255041944922882352690147565590),(908,257515709381291294091886379016),(918,3468379739159299039239),(923,14899929238),(931,2596329188160407874007276720431124),(960,38388006882169101775986713),(963,139102717968532),(965,123709555335328),(966,572010483352567839),(970,17114652898),(972,1139536064547455164),(973,13208364209366676987945),(974,139103590318248),(975,7564052382712339865754),(980,96718788507646094452449305),(987,68916667739741308687400985),(993,14942159953224739758086),(1004,6641530511650326749316),(1005,1031443075883933832),(1012,103367843486942513972305945),(1016,1396163717603188767),(1023,14093889002892302229583),(1028,140204712927439),(1033,14093889002892771729463),(1035,756688860038086696),(1037,9408654724793481027741),(1041,4827787959666002072814074915397640),(1047,38386604821521011883319304),(1053,106390194929471082819952657),(1054,2150098845719447346883892655210500),(1060,122406174390860263425384454),(1065,15089828501747556081668),(1069,106390195055573523063087129),(1073,631418941461494533986939224198),(1075,14905541226988472623148),(1077,2576128492272046993798201755557932),(1079,2892057),(1081,9408654726441876037777),(1082,103367843513964111937658905),(1083,1139532766213562525),(1084,3383639),(1085,2810185),(1086,30527775260712291088408584),(1087,3383607),(1088,2547993),(1089,154485544902678),(1090,2287643980713353723924),(1091,7564052382712138514580),(1092,2629913),(1093,84628386433217747979804692),(1094,140203706269907),(1096,8486511133003174191143),(1097,154487692648470),(1098,16980418728),(1099,139104060375188),(1101,17114833132),(1103,3383679),(1104,1139538263033618577),(1105,140202833797270),(1106,576530577130709023),(1107,972892981723308165),(1108,4295295000),(1111,106115691282591),(1113,119309897105472),(1114,14563213336),(1115,17114833084),(1116,17114833125),(1124,31133566520765789206003734),(1125,1139538264443338948),(1126,8707894651363880632489),(1127,38689205319407381590360096),(1131,1769673),(1132,14430085321),(1133,10268082216),(1134,123709555335327),(1135,12618144956902162227225),(1137,2629943),(1138,176475777458214),(1140,118761014763668),(1141,67101249760377172994998414),(1142,139101107298368),(1143,756688860037414952),(1144,16980418748),(1145,262470492037476332793191841836),(1146,9335079431976458354820),(1147,1876193),(1148,14497276052),(1149,255041944922837301300241268744),(1150,140204712902846),(1151,65287861030954679141466247),(1153,3416373),(1154,16980222140),(1157,125908578181253),(1158,3383655),(1160,10330469437794794242065),(1161,38689205319407381590048790),(1162,65287861030954679141539975),(1163,125357748363336),(1164,125357747929141),(1165,17114833101),(1166,125354527137816),(1168,3624304664),(1169,138548666081304),(1170,316950431387276290535150845974),(1171,14496800915),(1172,38690311993429820635922464),(1173,127556771381320),(1174,3800421132487614603289),(1175,1148545462288375953),(1176,139102718140621),(1178,1900745),(1179,125354526547992),(1180,8080520668986331078804),(1181,711652310518341665),(1182,3468379737512246435871),(1183,2535563670948496279326200072478766),(1185,9408875428115404546150),(1187,316951038063808897492759871517),(1188,2596405950115504647231148992495624),(1189,2596405950115430860254854288506888),(1190,2596405950115504647231149126713352),(1192,1787965337157812228),(1193,12618036865012607426579),(1194,139100905971886),(1195,3449129),(1196,9335097462319832735908),(1197,125359358738485),(1198,5152281744856110891827563379024007),(1199,3514711),(1200,2810167),(1202,1761428),(1205,15571099863),(1206,8486204919017993150497),(1210,89464347903039054343880729),(1211,1900759),(1213,8194885800189954724826600075165725),(1214,3468379737511575207961),(1215,316932297315451567319388700680),(1216,106390194929461736971173917),(1217,10330613552982870114321),(1219,1044961022799708293),(1220,10330505466592283009046),(1221,1017933926738911410),(1223,4722803382616873754649),(1224,140203236507745),(1227,10330415394599735599109),(1228,140202430685341),(1229,1139538264443338916),(1230,62870636590033324993511560),(1231,96718788228417419125006368),(1233,628933990896997336276363714585),(1234,38388006751549868504039456),(1236,69521204589670402100478086),(1237,756683907134595081),(1238,316941969902744220258273493000),(1239,1044961022799421613),(1240,125908175888537),(1242,864776896871931929),(1243,18740379517029239962648584),(1245,12102005439999112716358),(1250,981897982155882520),(1251,10330361346456203501573),(1252,140204713033918),(1255,11437373174605322436639),(1256,96718788228411921164140573),(1257,129757876101316),(1258,42207532655818064186526380050776989832),(1259,14094467225),(1262,316941969976562748141802356758),(1263,7379409246058533036055),(1264,10920940888539839766533),(1266,138553766936629),(1267,118761685827734),(1268,9371909852130196578344),(1269,124258908332187),(1272,139654889193573),(1273,2150098845719558013830939430526982),(1274,1148555359033999519),(1275,1900697),(1276,314470321470415540720478142508),(1277,12618036868861837647879),(1279,1013428677844263072),(1283,139105000005820),(1285,140204511650014),(1286,628928550730809070446285496345),(1289,3210012722241076404244),(1290,9408852906269715611798),(1291,1396163717401862169),(1293,15637200949),(1295,9297978754048064987190),(1296,140202632265900),(1297,9298194926832661831741),(1298,9298059818841827450941),(1299,815243901531111464),(1300,1148539962448511135),(1303,7379517371482253041727),(1304,1008926177124515936),(1305,7047444454062500708488),(1307,14093889002891899527230),(1310,16980025517),(1311,14899929223),(1312,1265545583842869270),(1313,1139531116677685405),(1314,130857387728993),(1315,38690312137563702892675104),(1318,1860034479021023257),(1320,118761350144157),(1321,140202632143007),(1322,1540282755445891091),(1323,981897982156210240),(1328,115758115495227372037423126),(1329,1445725857653702718),(1331,1720445434922934319),(1332,1026935627428962436),(1335,33249297426092078395867158),(1336,1540287703248609302),(1339,126459139039334),(1340,1720445434923409502),(1341,9408974489713611079710),(1348,316932297389292586809755353108),(1350,1148545463832068262),(1353,15101255828),(1355,7637744768021773295756),(1358,1589788262325731336),(1359,14905446628855839596585),(1361,981902380337037398),(1365,62871780364728738858016904),(1366,15237587135461690187831),(1367,38690312124036959078678560),(1368,316932297389292586809755336712),(1370,316951037510537185169835950112),(1371,139103590383803),(1372,9408839380625144406173),(1373,227053312335894),(1374,2109568691251464597811078703030280),(1377,16980082861),(1379,38690238350585758451236886),(1381,869299194304913553),(1382,122408425186410819356295234),(1383,1720506457886023774),(1385,1148557007630278815),(1386,140204712976574),(1387,1540278906014588953),(1389,125357210992693),(1390,1126026915805282482),(1391,15301369909),(1394,7010555477762455486575),(1396,10330613566177009647636),(1397,15101255876),(1399,31133418915280303409061913),(1400,15101214868),(1402,119688342114800850189107244),(1403,1135026966690889852),(1404,1892568),(1406,17114832957),(1408,15636914229),(1410,10330469432297236119560),(1413,140202833731774),(1414,123709554950289),(1415,1396185707164459033),(1416,123709554892945),(1421,1148548761964232863),(1422,140201625632927),(1423,140204712517791),(1424,1876184),(1426,15101255813),(1428,15369773271),(1429,972895731106570390),(1430,123709555318944),(1431,1013431976445862045),(1432,1843401),(1434,9335178528762594345141),(1435,1139541011276013700),(1438,9335097462319832539309),(1439,6198813155830516449320),(1440,14563328024),(1441,67797767510155885076452265701939888160),(1443,16980476083),(1445,864795044384989340),(1449,1071984270166999175),(1450,1026940575633997877),(1451,1860034478551121945),(1452,1035949974515990728),(1455,1139548710005153988),(1456,14905446628856175190060),(1457,17614096554156082120668585983862038572),(1460,3468379716618840866835),(1461,15089914069593136472110),(1462,1860043277261791305),(1463,981897982156128310),(1465,14905446628856040955950),(1467,140202632208556),(1468,981897982156013608),(1470,140200551743647),(1472,6198808639032118452264),(1473,17114833069),(1474,9408843892471847182400),(1479,428359293447726618612752400430),(1481,4685909891719199383574),(1482,9408843892471176093750),(1490,702645111263600673),(1495,6752310067929776644246),(1497,139104999555229),(1500,16979968157),(1505,15637200996),(1506,139101106339892),(1508,127008961519655),(1512,9408843892472384053320),(1518,1013430327178428575),(1519,1148557005885464733),(1520,8264843959344669401113),(1522,314467903397401870129397424169),(1544,125356539822133),(1550,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c2b0826113c9 0xa3c122807d08be 0x8941b2414f81f2 0x191c37f86970be2) (w 0x58a0aac2fb0c82 0x1262043c0871112 0x53c17442258646 0x2be40208b40829f)) (q (w 0xb2c0f9849b087a 0xb241d4443d85a6 0xdd40f2873e88a3 0x106164804083cb) (w 0x1cd402084510e91 0x25dc39e404186ea 0x1061ba855f0082 0x1b0434181d10ac9))) (q (q (w 0xcac08884c10e0e 0x1d0428c879500fa 0x1874000873d0bb2 0xc32088c04103ca) (w 0x44608884538bb6 0x1d42232c29700f9 0xae44e244998172 0x16a410e82871316)) (q (w 0x29141d78015135e 0x114c3a085db0a32 0x17642af811103ca 0x44459a87488223) (w 0xa8416a855b0a32 0x1041ac843d0002 0x17942f385b48573 0x2cf40f28a450572)))) (q (q (q (w 0x10f400082a105aa 0x4443a4804106b2 0xc620f2c5190ab6 0x16544ac89d30532) (w 0x415082d503ca 0x1d240208359087a 0x1d042ad85190222 0x5d4240404186ea)) (q (w 0xd1402041e58c36 0x47c5a08af88533 0x1d2421e80410a3a 0x1062b082990222) (w 0x13c2088c0d903ad 0x176442141d785fa 0xae65c087b88533 0x26243f983cb1061))) (q (q (w 0xdd606c82f30c7e 0x8a45638b6300fd 0x1eac3dc8711044a 0xa8401d87b50f4a) (w 0x79c074407f81b2 0x75c3fa40e98b4e 0x135c28441d78ebe 0xae615c87a4887b)) (q (w 0x12063fa82fd0ebd 0x269224dc7b71069 0x1ee2284c17705fa 0x1ec22a2c7b10bb2) (w 0x2c122a9c84303ea 0x2f2456b455b81a2 0x1c1c34486c1055a 0x36419588130e16))))) (q (q (q (q (w 0x1f22b2c0010082 0x4190832b0a4a 0xaa421d80728acf 0x5bc0bf877b0e3e) (w 0x159c2e588231416 0x1f43ca85a50abe 0xa243d7861900aa 0x209c00a804f0596)) (q (w 0x1fdc23e8835091e 0x1040008af90916 0xc1c0ad814482ff 0x5bc3b0877b0182) (w 0x14fc505816902ee 0x14942e585d31046 0x17f40a987950b4a 0x209c02a855f002a))) (q (q (w 0x159c266871f091e 0x20d406c817f0f5e 0x10400087f708fa 0x74a0a2caf90916) (w 0x56e28c853f060e 0x2d4c2a3843302cd 0x5dc3b0815b0086 0x157c150882302d2)) (q (w 0x54247882700aa 0x1ebc2b384cd0e3e 0x5fc23e883501b2 0x122c00080410fee) (w 0x159414c404395f2 0x51403e80430b36 0x5fc23e88350fee 0xba457c848b0bde)))) (q (q (q (w 0xa2416582b08087 0x20d424780150086 0xb2457c848b08fa 0xf2c2324043802a) (w 0x18fc4c487a50f72 0x10406c83850086 0xbcc03e41458002 0x177c0a2815b852e)) (q (w 0x2be40208001039a 0x24e20a2c0150086 0x105c2d480e9060e 0x17643fc8519148a) (w 0x30400082a10abe 0x20040b8877302d2 0x541dd845f039a 0x10402181450306))) (q (q (w 0x2c20a2c2e9070a 0x874223828713d6 0x105c2d480e9060e 0x1edc28c824b148a) (w 0x10400082a108fa 0x157c0218af9002a 0x2c617481450776 0x3a606c88831311)) (q (w 0xc343895f01b5 0x18fc0268101142e 0x36452688230e5a 0xa92026c2a10076) (w 0x3443dc825d0c3a 0x1db40e882950a82 0x139c2758a8d16f2 0x13424d846d09c2)))))) (q (q (q (q (q (w 0x2be400a87a50306 0x2c4190812709ee 0x41c2804105d2 0x16942fe81530abe) (w 0x13602189910972 0x2e1438b88730a81 0x60c0b881810ee6 0x169402681f501d2)) (q (w 0x542fe899102a6 0x10405883210086 0x1362af8001070a 0x49206dc61704e1) (w 0xb844c58a570f3e 0x16a412c8307050e 0x1fd428c8a45075e 0x23b440080db03ea))) (q (q (w 0x540b481830f4a 0xa8402083210086 0x1fd20a2c07d0002 0x54e1c28af908fa) (w 0x148a0b3c8870249 0x26ac083417f84ee 0x59c3cf80a10312 0x2b74223817f024a)) (q (w 0xa841a980410a32 0xba402681450002 0xb6400a8287070a 0x59e05882e105c6) (w 0x59c0bfc5d90aa5 0x964409870b0c92 0x13dc00a859b0b4e 0xba400082a10082)))) (q (q (q (w 0x54c30d83850162 0x54e026807d0086 0x540a98a4502fd 0x10c174804109ee) (w 0x2be423e883e82a7 0x54e00a81cd02a6 0x73431f89890f71 0x54c06c80db149a)) (q (w 0xba4026807d028a 0x10400080b10642 0x1361c28043002a 0x2c60208a4d0001) (w 0x157c058832102b5 0x1344da89890c7e 0x10406c8043070a 0x159c05841458002))) (q (q (w 0xd32058c3850f4a 0x18fc09981050146 0xa8401d86b50162 0x10406c8043136a) (w 0x1ed41c287a50002 0xd52058c04d0ea2 0x12bc48941538c3a 0x188c124415b8976)) (q (w 0x4cc08280a30092 0x260436c86890c92 0x54c114815b0162 0x3640a287a50ea2) (w 0x4150803b0a66 0x1041c2804d136a 0x186c0eb40498086 0x984314807d107e))))) (q (q (q (q (w 0x1edc3fa8a450b36 0x5402080010092 0x1341c283bb0086 0x1261748af908fa) (w 0x245a026c629023d 0xdd4418807d04c2 0x11f43d58825009a 0x10c0c18001091e)) (q (w 0xcec45982e90082 0x2092021caf90092 0x123c23e8831009e 0x123c23e88248093) (w 0x12e419088fc809b 0x51617285028163 0xe020a9c48f1061 0x10407c828f048a))) (q (q (w 0x18a441a41678086 0xa3c12281670916 0x11f402080f90086 0x176c021416795f2) (w 0x74e19d87f282ff 0x150c0b3817f107d 0x1ee40d180e882ff 0x53c16a8321067e)) (q (w 0x3e415085fd052e 0x5fc0008043051e 0x158441880410512 0x2c3a074c1670abe) (w 0x53e3c185151102 0x153449c85a715ed 0xd41cc821b07d6 0x8dc3f4851903a2)))) (q (q (q (w 0xec43c82ff16ae 0x130443080d90542 0x2a5c57b40358316 0x24e4457814d00d6) (w 0xa0416383031596 0xd431f89830e4a 0x2a43b4814f0316 0x1ee407280a10156)) (q (w 0x1f45c98801059e 0xa24418855f01d2 0x3642b081670086 0x176c000804102fe) (w 0x57c30940018086 0xd626b84830c22 0x10619586191249 0x6a021c5db11dd))) (q (q (w 0x176c3dc401b89a6 0x3962708b7880fb 0x1ee40cd88950f61 0x9c34640e988a2) (w 0x53e01f81f0829b 0x1cba0afc4830a21 0x59e05088ef1116 0x22e0ce82810115)) (q (w 0x11620bfc4ed1839 0x1344288418b8b9a 0x2cb428b842f16f2 0x9bc059868c8337) (w 0x67605f8b3e8167 0xf041fb891b01c9 0x12441c682ae81cb 0x30415c8a888347))))))) (q (q (q (q (q (q (w 0x17bc0688041002a 0x18641ac83310142 0x7c6021872e83af 0x126439741d783ae) (w 0x75e0eb816f02d6 0x1e920fac4270029 0x1eb20ebc1d701d2 0xb54061843d0fe2)) (q (w 0x40431f887f0916 0x10c39780d102de 0x1e943dd80a10542 0x520ebc1d701d2) (w 0xae417b821b8182 0x2a22122c7a50bde 0x187419480a101a2 0x1e940eb87af02ea))) (q (q (w 0x75e0f880e9048a 0x7c61cd8b2b16f1 0xd415a8157000d 0x66c45183b1087a) (w 0x1e9430c87bb0272 0x117c1b5848301d2 0xd8c2264007888a 0x2cb414d8141077e)) (q (w 0x13545bc88d90632 0x2c9457883c307fe 0x111400387b915d6 0x2de2003c4830002) (w 0x15120cdc9ff165a 0x13c1e782498ad2 0x114c003424b8f5a 0x42c47c42598496)))) (q (q (q (w 0x9643dc83c30336 0x1e1258483000e 0x1e9430d891b0f75 0x92e00387af01d2) (w 0x45bc84e116b1 0x121430d87bb0782 0x1c3d780e90f4a 0x92e125804f0f5a)) (q (w 0x1e94125861d0f71 0x1e00387af01d2 0x75c0f7c1ef0f45 0x2d6422b84eb0eda) (w 0x423e84450272 0xafc089424b87ba 0x3043a884b5148e 0x11145ac84570972))) (q (q (w 0x1eec00083dd000e 0xb3439781830496 0x44e07487a5002a 0x1a9c1d681cb0d19) (w 0x5408984450712 0x13dc27983fe8227 0x1ee412583e107ba 0x92c23e81128497)) (q (w 0xd3a089c7b900fa 0x1eb434986431116 0x1b6425f885a8497 0x56c324815511e6) (w 0x1e8c06c832302ce 0xd841b28243057e 0x1d445d284b50496 0x91447780c10e5e))))) (q (q (q (q (w 0x1c3da87a70142 0x543d680e90f4a 0x59e24788e882ab 0x1b6c02288731339) (w 0x86401887bb0eda 0x43d987a701b2 0x3a43d28183002a 0x1c44036834f0ea2)) (q (w 0x59c3d5839d1076 0x216c28287510842 0x5400087b3000e 0x1e940c183eb02aa) (w 0xd3a121c7ad01d2 0x2954032424b81b2 0x1b64368864910f2 0x92c56387b50486))) (q (q (w 0x43d9801507d6 0x1eb407487a50306 0x1a4403f4065800e 0x2ae440d821f00de) (w 0x1eb41f5800714a6 0x3a43d281830226 0x1db44f484b902ce 0xafc3d180650986)) (q (w 0x543dc83eb02aa 0x2882037c1130f5a 0x146c1908b61043e 0x1e8c03787510572) (w 0x27a425f86b3057e 0x92c56380650972 0x1c3da87a70306 0x543d680e90f4a)))) (q (q (q (w 0x50c3dc83eb0226 0x254c2044065802a 0x4140b387ab0452 0x9440c1824b158e) (w 0x1a3c34988790c86 0x1e9c00a815500ca 0x1e943dc80070f6a 0x44c3d683eb01d2)) (q (w 0x78a032c0010f66 0x12fc015406f895a 0x1ee42ed80648227 0x10e02187b880cb) (w 0x1db43d4832f14c5 0x2cac25c8b7909c6 0x3a43d280070e6e 0x131c5314167888a))) (q (q (w 0x520f1c7a9065e 0x3cc51387a30082 0x31c0f1876d01e2 0x1e940c1800702ce) (w 0xea2020c0e9048a 0x3c62758a3f144e 0x111404880f50299 0x3c43b681d70f46)) (q (w 0x19439780410f76 0x1eec0f887b90086 0x1943dc84450082 0x552020c0430e5e) (w 0x176c09b850707e2 0x1e940c18007096a 0x193407480a1048a 0x1d4432486d90c82)))))) (q (q (q (q (q (w 0x3062ed80150182 0x30408080d903dd 0x1e940c180a10f5a 0x11f402040c181d2) (w 0x1ee4021872f0182 0x2c741e48b788083 0xf8c27082648087 0x3c62748b788183)) (q (w 0x233a080c04112c9 0x1ecc3d5839d000e 0x60c12841378002 0x1db20a6c0e90f4a) (w 0x86401887bb09da 0x2de425a82bf0f46 0x1e9c22b84471226 0x1ecc07487a5000e))) (q (q (w 0x92c0a684b90002 0x55600a88db0e5e 0x1eec3b683210085 0x1e8c10c8031142e) (w 0x43d987a7057e 0x1a2400a80e90f4a 0xe7425a84690d8e 0x55424787ab026e)) (q (w 0x53446d872f0496 0x12e400087b3002a 0x10403287b90bb6 0xd3a021c1010f5a) (w 0x1cbc4c784b50062 0x1c3d3801511b6 0x176c07487a502ea 0x1e041a740318eda)))) (q (q (q (w 0x3a43d287bb13d2 0x2aaa0aac72f0f5a 0x26ac210818910e6 0x1c36d89dd008a) (w 0x3bc0a74167873a 0x224034806b022e 0xc8412e817f0102 0x1b1c34c836106ca)) (q (w 0x1e9c022834d12a6 0x1e9400087b3000e 0x1ca034c07b01d2 0x1c642a785ab0866) (w 0x1ecc3d5839d00d2 0x1fc1a740698002 0x1ee40038711010e 0x1eb43d580e90f4a))) (q (q (w 0x62403440738202 0x2de40b384f900e6 0x8a435a81551332 0x5446d872f0496) (w 0x1ed43d387ab0bb6 0x19400087b3000e 0x12b408087ad0062 0x1ee425a87510962)) (q (w 0x1afc03940698272 0x8a4479823f1036 0x92c09c87ab02aa 0xbc400a88db0e5e) (w 0x1a417582f705f6 0x1e9400387b50f4e 0x4043d6803101d2 0x1d4425884ad0082))))) (q (q (q (q (w 0x82a034c7b9096a 0x2cc5bc80bb0046 0x245422e83910d1a 0x1cbc147849302c2) (w 0x6140c1814d0e22 0x12d43a8806902d2 0xc403280e90f4a 0x10408087ad0086)) (q (w 0x1f446d40238f72 0x3a43d281830e5e 0x123c4f4813680d3 0x2de41c887ad1332) (w 0x236a039c7ad0062 0xc3c5be407f8bb6 0x15a42d58b1d0c1a 0x176448987b113d2))) (q (q (w 0x92c043c7ad000e 0x1fc397807d002a 0x10c018806500e6 0x1ee402081010f5a) (w 0xe9a020c0690046 0x18443d183210d36 0x1e9400385e9057e 0x27a4489407381d2)) (q (w 0x92c0438b7900e6 0x50c3d68031000e 0xae43a885db002a 0x10c01180690082) (w 0x3a43dc80650202 0x8e1a583c8800f 0x882018c0dd0245 0x52020c1770152)))) (q (q (q (w 0xa7c00a4043862a 0x1a614780c480cb 0x52039c0b50029 0x30c00a407d8536) (w 0x21e14e801480ff 0x52059c2bd0029 0x70c00a40b58612 0x3160e280148187)) (q (w 0x722077c28f05a9 0xa3c0e74117851e 0x50e18b8014826f 0x520a6c9550029) (w 0x2b4c00a414f94a2 0x59e453801482ab 0x520bfca270029 0x13d400a40118022))) (q (q (w 0x2f605e80148387 0x19520e2c28f0f39 0x28f400a41c9851e 0x7360e68014839f) (w 0x520ebc28f1695 0x206c00a41e3850a 0x71e0e3801483df 0x6920f8c28f0519)) (q (w 0xa3c1eb41a5851e 0x886147864a8417 0x1f620a8c28f02a1 0xa3c1df423f851e) (w 0x72e0e580148487 0xd0a122c9af0029 0xf4c00a424b851e 0x68e14781a2802b)))))))) (q (q (q (q (q (q (q (w 0x9462b48b5f140d 0x7162ee81c5106d 0xe1422182cf070a 0x24424a853c84b3) (w 0x135c2228b2508ae 0xbc422d40919146 0x9860ec89a484bb 0x1a4c43c86430059)) (q (w 0x2744433402d8d1e 0x1acc35a802d074e 0x12bc260861b02fa 0x1f0c5b4402d8966) (w 0x219c336867912a2 0x274420389c7064a 0xb412682b3074e 0xb6260861b02fa))) (q (q (w 0x8fa051c0a316d1 0x634289424d804e 0x17a4270860c84cb 0x37426188c884df) (w 0x2c9459b8aea81bb 0x14a2138c4a10bf6 0x9de1c5858b0ad6 0x2be05b80af07bd)) (q (w 0x2de18f83810619 0xa162b48b410bc1 0xa1e07c85dd106e 0xe9c20389d10251) (w 0xc32094c17d0c36 0x9643fa4287850e 0x16c24887da851b 0x15ac0d1428f88fe)))) (q (q (q (w 0xfe420685228347 0xe342b988cd07aa 0x16c22385d10922 0x70c0d1828f08fe) (w 0x261c034405b9362 0x115422e85d10892 0x16e2b5805b071a 0x9dc02e822d0019)) (q (w 0x174422381c906f6 0xe3422a890b124e 0xe8202dc05b0ad6 0x194a02ec00d085a) (w 0x68e1c6805b0396 0x17602e843507b1 0x59e0e385d102cd 0x59c1c6805d0345))) (q (q (w 0x1f7a02dc56b00b6 0x16a02ec1eb0222 0x148a02dc38d0912 0x14c2088c449088e) (w 0x16a0b3c58d018a 0x314032405b891e 0x31627180f080cb 0x1f2072c0e50f75)) (q (w 0xfec3d885fb0bba 0x31422b845503ce 0x11f422284e309d2 0x152c3a840c587fe) (w 0x3a43d2819d02fe 0x3a6062876d12ca 0x205c346823f0899 0x2bc4592819d02fe))))) (q (q (q (q (w 0x3c623e84450002 0x3c43d780e901c9 0x1842c040e98272 0x3a424a800509ee) (w 0x15a406285fd088a 0x18609c847d0bc2 0x1f408581410485 0x1843d782710336)) (q (w 0x11f422283e708ae 0x39409c80e90016 0x1ebc4b582490017 0x47a005c00b0202) (w 0x18609c85e10ad2 0x2c3d68895049d 0x1eba062c5450017 0x314005800711ee))) (q (q (w 0x2e00083b6800f 0x6943c5836d11e1 0x82a062c5490916 0x172c2e685e503ce) (w 0x47c2c488f106ae 0xb3c062854904b2 0x3a62ee841281cb 0x145a062c0c516a9)) (q (w 0x3a4062858f0376 0x39424183c31652 0x6bc08f8258818b 0x7f42a4827111e2) (w 0x6440cb40e5818a 0x3c61518a7081d3 0x145c28788dd0135 0x16fc2de8aa3003e)))) (q (q (q (w 0x225c03883fb044e 0x50c03e83e708ba 0x17843cc80ef039a 0x394150811f0916) (w 0x2da04dc0ed0776 0x3b41dd809b023e 0x2de556868e8137 0x4064cb862b0481)) (q (w 0x50e07a81e9175d 0x187a0bfc0530769 0x2092065c0cb01aa 0x7cc44a809b1662) (w 0x3b6076800681ab 0x14e441b40d581aa 0x3543ef83cf0ad2 0x2ac025867a81ab))) (q (q (w 0x6460f981c48097 0x7cc0c88895099d 0x35441a82870e7a 0x646174800681ab) (w 0x66e0e0838101aa 0x1a0cec61b09f5 0x181a06ac0d50336 0xe44f3419b94c2)) (q (w 0x30e06180068073 0x1a0d1c577000d 0x138c51841af85a6 0x98c33941bb89d2) (w 0x2dac1b08365064a 0x9e411e41c1880e 0x71619a836e8387 0x1caa0e3c0011071)))))) (q (q (q (q (q (w 0x1ca20b5c17702d6 0x1cfa0b5c16b087e 0x72649d877b02de 0x5d60be81750e99) (w 0x72e5d28be10e7d 0x594040806b115d 0x1bbc02b807503fe 0x5840cc831308de)) (q (w 0x59409d8a3280d7 0xf42ac805711d6 0x11c402f837912ba 0x66424383f708ea) (w 0x39c035816101ce 0x1b40cc809c807b 0x290c2748b6f00ae 0x664243805e80d7))) (q (q (w 0x454377405f81ce 0x1ac057814700be 0x13a45b7806d0332 0x23fa01ec03d1486) (w 0x15e02b80b90926 0x1bbc1ca8063023d 0x474493845d0ab2 0x1f7c06f80b90926)) (q (w 0xf601e80570332 0xac202bc56d1195 0x17e366848f05d2 0x1b3402f82e900c1) (w 0x186110824e80bf 0x17c03080570d6d 0x15e366837706fa 0x1b5c1bb837b0601)))) (q (q (q (w 0xb3c003405780ae 0x18602780d480bf 0x2d62031c4d90375 0x10ec045406b8002) (w 0x19e04b806680db 0x7c203ac4bf014d 0x15e400340818baa 0x25e16180068117)) (q (w 0x1a04ec27f000d 0x16400340a784da 0x1e106800680b3 0x4da057c1f3022d) (w 0x7cc14140df83e6 0x3be0f980ee822b 0x15a061c0c30a59 0xdf406181178bb6))) (q (q (w 0x8c2061c56906ee 0x8d406180af010e 0xddc1be85290a5a 0x275a043c6d70ad2) (w 0x642061c37706f6 0x4e435c411f822e 0x30c37d811f125a 0x148209bc0010dee)) (q (w 0x4dc377813b822e 0x3da043c087026f 0x285401a815f02ae 0x5dc4d286cf09ae) (w 0x1114118801105fa 0x1bdc0ec837700ae 0x25ac24184a10002 0x133c37e83850d76))))) (q (q (q (q (w 0x21c08f813b0dde 0x4dc36b80c30df6 0x16c4f24011822e 0x15e0008858806b) (w 0x43a182d10ff5 0x30e241835a810f 0x3de2c583930a61 0x80c0ed801901f9)) (q (w 0x1b044ab895312ea 0x1aa42518055073a 0x3f64ef873a8033 0x256a00bc535002d) (w 0x1114273845503ce 0x23e405f83c4823f 0x53c00080c1023e 0x3bc0d1411f888a))) (q (q (w 0x2d1c0a141378bc2 0xfec12584f31772 0x115422b8b2b072e 0x111400280f5147e) (w 0x161f385e10ad2 0x259449380bf0021 0x4ee22289a881eb 0x4222803905bd)) (q (w 0xde01b80388287 0xe61a280211085 0x51e196859f0c09 0x16dc0ac81150b89) (w 0x55e5618b76822b 0x12aa014c029015d 0x1faa0acc4d70762 0x420b0c85d125a)))) (q (q (q (w 0x26007800d0012 0x164c2e2400f885e 0x2cb40044165886e 0x66623c89ff04d2) (w 0x6ee5ee84dd0011 0x220edc91b0011 0xf2400441e98b1e 0x220f9cb0b03e3)) (q (w 0x13840ab407b80f6 0xf040988bdf0012 0x55e27080088263 0x220fec0390e7d) (w 0x7fe1e0891b04de 0x6fa021c04300c9 0x278406580fb0cae 0x32e272800880cb))) (q (q (w 0x23f41e0891b02ad 0x55e53d87ea81f7 0x4c642a81310ec5 0x6fe2cd83211635) (w 0xfe102803f08ed 0x6241b8807b0111 0x1ec219800880f7 0x1c5203dc09d06e2)) (q (w 0xf6a01ec7eb007a 0x12f421284fd0382 0x1ee0c4807a8113 0x1314211859d0125) (w 0x1b6437384028127 0x8165208ae88407 0x172c2d7866f0011 0x1292105c5c90b86))))))) (q (q (q (q (q (q (w 0x227c3ff420d848e 0x108c26285050da2 0x8b60d189768443 0x226c1fb84e103d1) (w 0x68c2f041e98782 0x2437480668463 0x4ec59588d908f6 0x111411f824b00d2)) (q (w 0xbd405b819c80cf 0x173401f85ce80d3 0x3cc58e861110c6 0x1d0a01fc0010696) (w 0x81a05bc7650172 0x2a7c0f2419d89d2 0x1a8c25b84230d62 0xfbc1f9894883cb))) (q (q (w 0x192408041e583ca 0x33c06481018d32 0x127c51b819b0e16 0xcbc176809303ca) (w 0x155402a81830f1a 0x286c4bb4093898e 0x266c01485288193 0xa62c483570b96)) (q (w 0x3bc2ee813110ad 0x25944bb80b90ad2 0x1407a40cf824e 0x20c4049878281eb) (w 0xffc19e805b033a 0x207443088550e92 0x11f407a40938c36 0x11f409b40f5890a)))) (q (q (q (w 0x49c27b809301ea 0x176c06480cf0bfa 0x63c2ee8359045a 0x259401380668127) (w 0x19e000844508fa 0xbd40be861b1251 0x1be43b1885703b2 0x7a42f082c50ad2)) (q (w 0xc7442a40cf890e 0x24c2ee8067019e 0x24e06485db045a 0xfa014c5690051) (w 0x504138403f89d6 0x210c064ca930332 0x84401485dd019f 0xce442241279772))) (q (q (w 0x24c093822c8263 0x2e1d5800a824f 0x49e04981270831 0x50621884390011) (w 0x8742db84d302c9 0x17cc0eb81150bce 0x242c78437120a 0xf0c0f480010186)) (q (w 0x63e093806682cb 0x66e2ee831d1085 0x66c20c835902c9 0x24c093818f035e) (w 0xf1c1ad80088127 0x93422b41278aba 0x43407a813682cb 0x19c2f08569090a))))) (q (q (q (q (w 0x10a4107418f8bfa 0x66e2ee87410e42 0x11f40c78b2106cd 0xd5c2c4820a831f) (w 0xc44014827c833b 0x79604981e91006 0x7940f4805f1005 0x13fc55e41e58126)) (q (w 0x17740cd87e30efa 0xc0c0e181c502d2 0x52c2dd85c50b5a 0x29a41fe806d04fa) (w 0x1542a78227072e 0xcec06f89770272 0xdc19e837f1642 0x249c01381170582))) (q (q (w 0x17c222847d00ce 0x79c49b406d812a 0xffc19e84e109ce 0x24c0f2806d0e96) (w 0x152408f406d831e 0x1fdc426847d00ce 0x1b6049818f00da 0x19a06fc5e50339)) (q (w 0x2421b85170342 0x1b424180c30016 0x24c0368b2915b6 0x1b62b48ada8017) (w 0x30e16884870bc2 0x21aa005c0930016 0x1041d385031302 0x192448186970db2)))) (q (q (q (w 0xbd40c186410c8e 0x5c454e82e68083 0x45e27381208127 0x4860ea8a670401) (w 0x1dda044c8890111 0x176c42e414b8a1a 0x402f87fa831f 0x215408680668337)) (q (w 0x25dc2b485db0bba 0x43623e8b2115b6 0xd9c0cec3c103b5 0x4d20d0cb210182) (w 0x41a08bc117056a 0x1540c1839f0112 0x1540c189ad0846 0x1dd402040898c36))) (q (q (w 0x1544c480930e9a 0x3cc0a5861b0306 0x54407a813b018e 0xd640008137000a) (w 0x11f427b800b045a 0x9f418e8367021a 0x21f43b24005863a 0x19a020c84f0262)) (q (w 0x3d43b04093819e 0x33c0648066819f 0x11f409b809310fa 0x246402a841906b2) (w 0x14086822d063a 0x2792002c31d126e 0x256c48c839f0c3a 0x115c25c81c90142)))))) (q (q (q (q (q (w 0xfc08b806b02b2 0x3040d180ef033a 0x111423e89771642 0x43400283590002) (w 0x674491400b8016 0x2c000847d0182 0x452002c485000a 0x17ec1fe81d70106)) (q (w 0x163c498810b08aa 0x115c05c82d10002 0x1da430d80688017 0xb142ed88690fd6) (w 0x3422b80b90016 0x50c59584b9011a 0x111439b89e70276 0x6bc06184870002))) (q (q (w 0xa9a006c38701ce 0x1d9201fc4730732 0x196a033c77f0a96 0x1ae0ec892905ea) (w 0x1ac3b8854b0ea9 0x9f40ba861b00ce 0x4742f082c50ad2 0x30c22284870002)) (q (w 0x1062006c00d035e 0x2cac031808d0016 0x111439b89e70286 0x6bc07384870002) (w 0x10440cc400b801a 0xfa035c445090e 0x1774421836901c2 0xb142aa832f0fc2)))) (q (q (q (w 0x209c422877b0fee 0x4222806b109a 0x3400582d1090e 0x424381a1035e) (w 0x1232002c005090a 0x21bc41d400b8306 0x160c0a4400d827a 0x13042d98107069a)) (q (w 0x1c3c06680a90306 0xf6c2d1839e807f 0x1b1a035c42507de 0x334035866b0202) (w 0x130439686db129a 0x1542aa8075073a 0x2f7c45b40758306 0xd2c13281f28107))) (q (q (w 0x24e192883c811b 0x1b642d182371685 0x192415983a310f2 0x30608286db0c7e) (w 0xa0456585010609 0xe742aa894c8187 0x1a62608068819f 0x14e0298429019d)) (q (w 0x260431e811307b5 0x5f434786d10382 0x39e1a389d481c3 0x233a079c18500a5) (w 0x87207ac17d096a 0x22e45c186e90c5e 0x106c4e481110b5a 0xd2448d85e315aa))))) (q (q (q (q (w 0x145c26881408203 0x137c046410b8a22 0x21c06c87e4811b 0x6dc025410d8002) (w 0x200c168874a8097 0x1d2416888008227 0x24d4077808a822b 0x1d0416887f88117)) (q (w 0x7dc06b8092822f 0x31414441318d8a 0xa1c39e413589ee 0x4ee06a883e826f) (w 0x252a09ec879046d 0x1d0a0a0c4b1084a 0x217a0a1c001035e 0x432e41499346))) (q (q (w 0x1dcc168872a8297 0x6600c869282a3 0x56600285db0275 0x2c7400481e703d9) (w 0x23ea0bac0230696 0x17c38b418581b2 0x18dc2bf8006833b 0x1fa44be86c703a2)) (q (w 0x17c3fb40078982 0x1440ce809d000e 0xe740d18185008a 0x1f5a003c1590336) (w 0x1e003819d80be 0x18402881810181 0x20043fe87170982 0x17c0ac80050fee)))) (q (q (q (w 0x56406c80970076 0xc84567825a8183 0x18c403c81d10e12 0x184096897d12be) (w 0x20043ab84c10fd2 0xe74002805f0fee 0x1dca096c09d02b2 0x7e4060812d00be)) (q (w 0x2a40508159073a 0x66c04b8007033a 0x177447887f8800f 0x1c175805f1002) (w 0x125c0588884800f 0x2c606c8757136a 0x2c7c21084db0ee5 0x1c5c0588bb3125e))) (q (q (w 0x1fec0ac818500a2 0x178c00280610002 0x175c20781108163 0x29c04086e90b8e) (w 0x22e41fb889b0b5a 0x2a43ab8bb30616 0x246c2f188b70162 0x1fdc40087d71006)) (q (w 0x40d1809700be 0x2b6a003c3bb000e 0x20619d87f300b6 0x176c0d183cf000e) (w 0x16bc21983b8800f 0x1ec004807900b2 0x2741a088771772 0x1dec38f84b90512))))))))) (q (q (q (q (q (q (q (q (w 0x58c23485db0ec2 0xeec1ce870f10ea 0x191c06c81a3000a 0x257c46f8001108a) (w 0x1c0ac81a70d0e 0x209c02d895a80b3 0x1a1c4af88df00b2 0x1660ac8007034e)) (q (w 0xca447e89430efd 0x2bf410a409d8642 0x18448d809d0163 0x211442e885f0306) (w 0x2760ac8001000a 0x21e4060c0f10555 0x2ba4509863f10fe 0x36404e884d0306))) (q (q (w 0x22078c00702b2 0x87c43085e90206 0x288447e86110b56 0x12e425d84bf0c26) (w 0x2b41908323064e 0x36401d81831426 0x7843bd40ad82b2 0x2ecc2fb8b1f05d6)) (q (w 0xa243b080610bc6 0xe7400280f1015a 0x56406c809d0e1e 0x172c4cd40ad800e) (w 0x21a400e827d06ae 0xb6c0f8401d8346 0x78410a874d0642 0x1840ac876716e6)))) (q (q (q (w 0x4242e340f1800a 0xfdc2d680a70972 0x8cc31580f11766 0xe740d1818304aa) (w 0x1c0ac80d90e1e 0x246c2f1800500c2 0x12e449e877a81e3 0x1d845d983f7163e)) (q (w 0x1c3c1ce85e301e2 0x3c6003815901b2 0x114028807b0e49 0x21e40608aba80a3) (w 0x144082863f10fe 0x24f2028c0d91332 0x60c02887830986 0x7407882890ed2))) (q (q (w 0xec05680ab014a 0x16404e870f073a 0x76003815901b2 0x146419805b04f9) (w 0xc845178bd111f9 0x209c48d81830162 0x178409c81530092 0x56400381a300a2)) (q (w 0x1ee58f8bb88093 0x7602c801d0091 0x12e425f8b8f1441 0x762ed801c8093) (w 0x1f8c02cc0df06ad 0x1d545dc80a70bba 0x1f9401d81a3007e 0x18400387e70002))))) (q (q (q (q (w 0xfe0ac87e1000a 0xfc3ee805b1821 0x10844978bb2807f 0x344ee87550e2a) (w 0x12e45ca81eb0016 0x246c3ee839d07ee 0xfc3f6808b0bc6 0x3e400287eb00c2)) (q (w 0x43f283590346 0x56400e87e10306 0x25c07685db000e 0x4344498988800f) (w 0x360ac84c1000e 0x1f8c00ec3110051 0x564003892d0bba 0x584006892d0fae))) (q (q (w 0x176c0ac80070002 0x25b40de877e801b 0x6f43b8403f8ff6 0xfc49687d70eaa) (w 0xfe0bc817101f2 0xfc045c5db02c1 0x5640038001001a 0x3143fd400d8102)) (q (w 0x69201fc001108a 0x1f5c3f0848b003a 0x1c0ac803f125a 0x1bd4004401d8776) (w 0x122c5968bdd0376 0x5b45868714807f 0x5a4245803f0ee2 0x7600e808a813b)))) (q (q (q (w 0x340008159000e 0x29619d80ee801b 0x3600380f9001a 0x34055c35901dd) (w 0x22a006c0f9000e 0x43fd885f0d92 0x22e0ac800d000e 0x2b6000891b02c1)) (q (w 0x2c600481e70249 0xf2400485db0159 0x2bbc3b8852f066e 0x1c006892d0fda) (w 0x22c49687d702b2 0x400e800702b2 0x1c055800702b2 0x3e400380a501f2))) (q (q (w 0x1fec00ec2c1001b 0x4f4035408b8002 0x8a44c482d70c7e 0x1ae0c1872d0016) (w 0x2a417a802d0111 0x6c1d980108113 0x464004840f0b5e 0x1e4253815d089e)) (q (w 0x4fc391818904e6 0x27c42781b90aae 0x85c3bf802904ea 0x2ee406380d30422) (w 0x3400285ef00d6 0x186c26084f70bfa 0x216404580890eca 0x40ac8007102a)))))) (q (q (q (q (q (w 0xfa00dc001031e 0x27e3bf806b831a 0x21743b282f707d2 0x15a45e1804110fa) (w 0x22c00d8845079e 0x1c0ac800100aa 0x20ac02d85a08037 0xa200dc0010036)) (q (w 0x1062c485fb0636 0x108438b88a10051 0x1d5c4da822b00a6 0x1c2aa85690082) (w 0x140308159073a 0x130400e8adb003a 0x252014c01b02b2 0xf3a014c029003a))) (q (q (w 0xa400e87f700da 0x186c04480748053 0xa4443d84a280db 0x1b8453c407586e6) (w 0x176c03640898afa 0x130430d80750112 0xfb4359406d8aaa 0x1aac34b84a30482)) (q (w 0x1c6408286450c8e 0x13241ce855500aa 0x24c55840758996 0x2a417a87470096) (w 0xf3c3b0409380aa 0x25600385690082 0x1df43b1848b165d 0x35c04980951086)))) (q (q (q (w 0x20bc25c8075019a 0xa40368055073a 0x1840ac80070036 0x1ac3b14075800a) (w 0x24c04a88430efa 0x1d439686db019a 0x1b402a839d105e 0x564003801b0052)) (q (w 0x1d62ee800500c2 0x1df2049c43b0011 0x2542ee8843007e 0x20bc03a816902ee) (w 0xa40368055073a 0x10640ac80070036 0x1c00d802900da 0x2c041e7407582b2))) (q (q (w 0x23dc4284095901a 0x25403a88470bba 0x564003802900da 0xa6040801b8036) (w 0x28c016804b0261 0x13040c182f50016 0x1043ae406d8c36 0x177400381391052)) (q (w 0x1c014806d0036 0xd4225402982b2 0xa600d85db0052 0xd6402805b15bd) (w 0xd401481391059 0x4e41c140298036 0x6e014801b006b 0xa602d85691255))))) (q (q (q (q (w 0x1b601481391051 0x254c109835f0d3d 0x18fc32288790d56 0x5e42ee804b020e) (w 0xe742aa80550152 0x200403d87568097 0x1d616088030ee6 0x2bbc00d800d0096)) (q (w 0x1ee0ac80070116 0x20616082511001 0xdfc04082c10ff1 0x41c32286ab0946) (w 0x15400681590bba 0x5e403a4081800e 0x2040548074812b 0x6c03d82eb012a))) (q (q (w 0x1c0458aef001a 0x1fba03ac5db02b2 0x1fe203dc00d0582 0x20616087f711ee) (w 0x2342e681650b9d 0x3407c85c10696 0x22e245801b1006 0x16440b4810b06a1)) (q (w 0x122c045877301a6 0x74400e88030fee 0x1d40a580810dbe 0x1c0ac805500f6) (w 0x7600d800d0542 0x7419d81390fe5 0x2448d818e803b 0x341a58b1d0046)))) (q (q (q (w 0x1d6000801b10be 0x2c3b28041031d 0x1d43bf80d30986 0x740038159109e) (w 0x12a03ac5dd0002 0x10424e404b85ea 0x6c42b804b0ed6 0x56403a8007003a)) (q (w 0x1d4025801c80f7 0x1da2025c159000e 0x108420040819172 0x28405f8621015e) (w 0x79c004817501ee 0x1e0c0ab8023163a 0xa842b480810082 0x2060038055001a))) (q (q (w 0x20442a80830ec5 0x2bbc0c1804b001a 0x1d42aa839d0bb6 0x1ec0ac8007003a) (w 0x12e400b404b8bba 0xf3429b853b018e 0x192443c890d1312 0x128c1a586af0d4a)) (q (w 0x12c1b988210eea 0x1d42aa839d15de 0x3400381590306 0x168200bc01d0036) (w 0x5c000884511ee 0x215c47b884c8097 0x1dec47b877c80eb 0x12e40b586db01a6))))))) (q (q (q (q (q (q (w 0x20c48d83f70d7a 0x15400e841901f2 0x564025839d000e 0x3400d801700ea) (w 0x4e441540078bba 0x1c02840178002 0x246c225401b8036 0x8c1a58b1d0012)) (q (w 0x1c006801b0272 0x1d74041844a8047 0x1ddc07e84c30016 0x1c07c81390046) (w 0x6c00e8159001a 0x2c00380348017 0x2e2ed8114800f 0x24da006c0071151))) (q (q (w 0x1ca45dc80a700b2 0x248c00381a3035e 0x1d2c04b873300d2 0x4dc006811b035e) (w 0x1cca006c005000e 0x1d2200dc1af012e 0x1faa00ec72b0bea 0x30a011c783114a)) (q (w 0x16240d685c91376 0x64c14085690002 0x31c38686a50016 0x1ccc091857116da) (w 0x1cd42ee81170582 0x21c1ce855509ee 0x1c09b81130982 0x8408b400b800a)))) (q (q (q (w 0x2e003800b0bba 0x8600384a90e69 0xc401082d10361 0x140038137010e) (w 0x34003800b02a2 0x865b680e08017 0x1d1404c80410e52 0x4dc00087430982)) (q (w 0x382025c007000a 0xe743a2809907ca 0x43a18005026e 0x7445724051800e) (w 0x1661ce88c914de 0x1b7c2d781d10ce9 0x113c02281190012 0x31c25380e702ba))) (q (q (w 0xd1c139807900b2 0x1ca40c48bb90422 0x13dc025874100a2 0x1c345f287330aaa) (w 0x1304000874301e6 0x1c00281370236 0x1c005800d1246 0x117405d8226808b)) (q (w 0x1040c3810f112e 0x1a40638765016e 0xeec16287e51726 0x4dc005811b001a) (w 0x1142498005000e 0x106000818f0002 0x26401e80210ea9 0x155404480f317ca))))) (q (q (q (q (w 0x1400381370982 0x3402085db058a 0x1c09b800b0236 0x1e1a010c045000a) (w 0x1e3405c885d05d6 0x1dfc03384930bea 0xf600380010e86 0x1c00e804b126d)) (q (w 0xbac16e811c803b 0x1dc42a5878d0eaa 0x8a020c493058a 0x1400381370516) (w 0x2f9400e80410bb6 0x46c0068021007a 0x1400381370016 0x177459088568017))) (q (q (w 0x36003874b0926 0xb6c065400b8016 0xfdc25c893d0e56 0x1400381371236) (w 0x50c1ce801b1246 0x22a40d78005026e 0x27da00dc0070016 0x400387431436)) (q (w 0x1c45c8922803b 0x8e16d80088043 0x8a436184b303f5 0xe7423480e302b6) (w 0x1c0108936807b 0x246c1f380228043 0x1f8c018877d04d6 0x1400381370776)))) (q (q (q (w 0x842498b21058a 0x1774005801b003a 0x1cec02d87408017 0x7609c873a8037) (w 0x22d459088d71231 0x7f2005c0070016 0x24da010c00701da 0x88a011c8f7000e)) (q (w 0x1f8c0b4832f0372 0xb140cb87710e2a 0x3401180e91622 0x26c175854f077a) (w 0x4d447b87990bc2 0x7f41dd848b0512 0x842ed8005000e 0x11ac00440058016))) (q (q (w 0x1420c891b1012 0x1c00581fd0916 0x140058034800b 0x1e47b809a800b) (w 0x3a005c479024d 0xac359400d886e 0x5f44c0863d159a 0x3c3388128801f)) (q (w 0x86002830c801f 0x2ca011c0050179 0x140c8402b800a 0x18f44c0800e8063) (w 0x1a5c36c82030242 0x191c324889f0cca 0x3e2aa863f0c8a 0x16c418852102c1)))))) (q (q (q (q (q (w 0x1d2418e813b0002 0xd600280310042 0x24841c28be50e69 0x147400d88f703fa) (w 0x1401880010e86 0x6e18e80210276 0x8400d88b90e95 0x8643ee401b806a)) (q (w 0x2ada020c82b104e 0x1722022c005016a 0x33c38a842109a6 0x12e02a892d00a6) (w 0x364028c6d31311 0x12e260804b0fca 0x12c422892d0fc1 0x2f140e58041008a))) (q (q (w 0x15a40e68521070a 0x23dc000858900b6 0x1840108031000a 0xd418e813b0036) (w 0x1484506885e808b 0x16c01888b91066 0x6c02280050002 0x6e18e813b006a)) (q (w 0xd617e817d04c1 0x1160ec88e5074d 0x24fa025c5d30489 0x51c51b83610cee) (w 0x192444f86970db2 0x185c110863f0c8e 0x41c340806480a7 0x7642aa8053136e)))) (q (q (q (w 0x60c02a82a10076 0x1422029c0050656 0x640bd405983b2 0x10a00cc55504ce) (w 0x53a021c0050436 0x822032c005088a 0x18642aa80530afa 0x15a4025804280a7)) (q (w 0x172c0584043800a 0x10c0f784630c76 0x19fa021c0051332 0x9ec1bf85c90842) (w 0x12e002858d02ce 0x10ec2c5840503ed 0x28841e48aa30972 0x1c740258b7d08c6))) (q (q (w 0x1d7c24084b50066 0x18741ac85690086 0x441c85550036 0x14c09588410ef2) (w 0x60c01881d900aa 0x2c84026848b106a 0x147418e87df1072 0xce14280010036)) (q (w 0xcc18e83850fe9 0xe143fb4033800a 0xc3439d404d800a 0x1d0a029c00517ca) (w 0x140008053061a 0x14c1e781fc80a7 0x2114452809e80a7 0x18640008029125a))))) (q (q (q (q (w 0x16c2b4805301b6 0xcac019801b0062 0xab4471851a80cf 0x24b40ec875d144a) (w 0x98c106406981b2 0x25fc11d82250816 0x288c02a817709e2 0x19c034882b0eca)) (q (w 0xcc2f7805301b2 0x6c30c80310002 0x14e2b4805b0656 0x2c741e481e702cd) (w 0x11425c83211442 0x10c39482fd01ea 0x14c3a5839d0ad2 0x6c24581fd0c3a))) (q (q (w 0x1d0c45a812304ae 0x2c8424980010062 0x2122022c0050066 0x130c54f808f008e) (w 0x1ddc3788205136e 0x76406c803b145e 0x11e0c1892d105a 0x241f5804909dd)) (q (w 0xc9c25a8b1d0792 0x10c034875d0642 0x60c5638225008e 0x24b4014882d0c3a) (w 0x36401d801b0bde 0x14c022805b0292 0xa600080330062 0x10c359897b0ec9)))) (q (q (q (w 0x1a5c36c877f0cee 0x18fc32386490cce 0x60c28f8105158e 0x5c42280550c3a) (w 0x52447b802900ae 0x401d801b00b6 0x11406c80530062 0xc3439940298066)) (q (w 0x219a022c029000a 0x214c12e8aaf0366 0x1b6c2cf86b307b6 0x1614110806f0282) (w 0xe7402a81830982 0x1c52023c6190aaa 0xfc3aa81950032 0x1dc402387e100d6))) (q (q (w 0x1f9c01d8619105e 0x43f2839d00aa 0x294c0258a288093 0x3d400c84b90e2a) (w 0x1dc40218755096a 0x1f8430e818315de 0x155402487ed11ee 0x15a43ee8055073a)) (q (w 0xec00d851d00b6 0xa43f280310066 0x1cd200cc0450002 0x6459083850926) (w 0xe143fd401b800a 0x16c01881d3125a 0xcc00d80190002 0xe143eb401b800a)))))))) (q (q (q (q (q (q (w 0x148400280190036 0x141c24019800a 0xa600282ba8037 0x1f2019c00500e5) (w 0x1403f4043800a 0x1260028520808b 0x532025c0051241 0x140aa4053800a)) (q (w 0xe002800280b7 0x73a033c005099d 0x140e64069800a 0x1be0028bc480d7) (w 0x7d2039c00503c5 0x1400a4075800a 0x560b9817e800b 0x3e43bd81c90255))) (q (q (w 0x1ee010873a80f3 0x24a03ec01b0e69 0x4203fc0850866 0x1cca008c033008a) (w 0x143a18729006a 0x401080670e6a 0x19c03d40338032 0xd600c80310272)) (q (w 0xca022c47d00c9 0x23d2019c0310092 0x10ac19e80270086 0x19c00c847d088a) (w 0x11401980190776 0x9e00d80350062 0x115c2c780430bf5 0x111423e873700c6)))) (q (q (q (w 0x15403c89b7018e 0x17644258485104e 0x2114421832b03b2 0x1cfc02281cb0002) (w 0xc401387f70042 0x1243f040338032 0x6c0138033006b 0xa1c033873c804f)) (q (w 0x6401388350062 0xbe401681f6804f 0xce0c184c104c6 0x1b140a282ef15e9) (w 0x19b412f8ab4808b 0xb425782ef13f2 0x1140c184c10966 0xb601981830982))) (q (q (w 0x11600c80210e81 0xeec00ec0210039 0x1d0c5f2804a80c7 0x9c031807b0042) (w 0x102025c0010062 0x9c15080d900a2 0x1243f540418306 0x1184433802c80a3)) (q (w 0x28c019800f0cb2 0x1f943aa80550e5a 0x130401d87dd0fce 0x1ac02481830c36) (w 0x4e402080510002 0x401880270096 0x3c0378800801f 0x1f9c02387e4801f))))) (q (q (q (q (w 0x1241e5803b0fba 0xc4013804b0272 0x149a016c00f0002 0x3e007802d0032) (w 0x3a016c5d90009 0x27cc099400f8036 0x193c233863f03ba 0xe742a88abb0c66)) (q (w 0x4e4413403381b2 0x7f4421832b0066 0x117c0308847101a 0x72c3b08001108a) (w 0x212c013806b0072 0x3c01a8019001e 0x24b401487e08067 0xcc3fb833b00be))) (q (q (w 0x9c000884503fa 0x3c42185d9001e 0x10c138400f8032 0x3c41b80279526) (w 0xa600c88550032 0x1d04019c92d00d9 0x12401080310fc6 0x13dc0148001109e)) (q (w 0x1d8a014c019001e 0xc43fc805900ea 0x114000801b109e 0x6441b8029001e) (w 0xd602487e28053 0x8c2014c0190052 0x3c27b848b0066 0x640228001109e)))) (q (q (q (w 0xa600c80350052 0xada013c027001d 0x65438683d104ce 0x153c25084d902be) (w 0x43a181d912d6 0x120c11880490e66 0x11040cf85168067 0x1ca40b58946806b)) (q (w 0x186400a870d006a 0xcc3958027004a 0x153c39981d90656 0x12403d82310e86) (w 0x1284000848312d6 0xa400781370046 0x8e010807c802b 0x13640054015802a))) (q (q (w 0x1dc139807e8017 0xff400881a9006e 0x2a4c0cc841f00a6 0xf1c222827115d6) (w 0xa2406484790032 0x3e41ac84a109ee 0x13dc144800b001e 0x6c037400b801e)) (q (w 0x13dc14480150016 0x13dc14480d5001e 0x2e01485d9001e 0x1c008c5d90049) (w 0x4e403d80210e66 0x3c005845f0052 0x7c03f81a8800f 0xe5c03884dd083a)))))) (q (q (w 0x11742c785bf0222 0x145c287889708ae 0x1784034800d0086 0x122c03583e70f32) (w 0x4e4008800d8032 0x1c07c800f0052 0x1bc008401586b2 0x5401483bb0676)) (q (w 0x6c3fd400f801e 0x1f5a008c001125a 0x3c0e980110036 0x5400380310016) (w 0x1cc19940078092 0xf0448d860b0012 0x2602d81ff01f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,2435096330065307287556),(2,16912449560),(3,127),(4,1148557008368754880),(6,1139534414206206104),(9,1261025489527685125),(11,835656),(12,229),(13,193),(14,589848),(16,153),(17,524312),(18,16913277052),(21,1499289),(22,16912261144),(23,232759023920552554471440326663),(24,40),(29,1491011),(30,95792481778137902427236904961761042193359799633289238),(31,15100805279),(36,183),(38,15033172032),(39,16979599447),(43,876646),(46,963870386418819095),(51,1026874047126118425),(53,2072733),(60,554644893711792767374341644296),(71,28412155085388391460806675),(72,140202833805527),(77,9335079445721493610551),(78,1013409975340638233),(110,255046177048793809618980880415),(114,16980385985),(117,7140220307840622786016731407319048),(127,10330847735215691055112),(128,17114833079),(143,77077286114673362201714784),(149,19647073881740212246355976),(151,96718788354523707256053781),(155,14362001432),(156,201),(157,14362312790),(164,628943060570866151695617171481),(176,623991299749632836744430034969),(197,138003206406292),(204,15101255840),(213,3210026233039891406868),(218,89464348029149190027550728),(223,1148541610708820031),(227,14362132566),(228,1008893188150665249),(229,1008892088639037473),(233,13422362688),(245,819741999438700567),(274,38690238206452976041852950),(279,140202833338525),(284,17114833055),(297,17046683720),(324,16912449632),(326,14362001472),(329,316941969902775761950352859161),(455,14899929286),(466,255046176052570540550318596104),(488,900803498021822473),(506,138551887700040),(507,17114833118),(511,1818839),(522,108202661339699891323461673),(576,7896071240446439505981),(593,99135717629532080812924953),(645,17114603735),(655,240186664672854735527751106568),(661,125356540403766),(685,10330469445491778330632),(689,13208364209366677250121),(701,11437274089914821238809),(712,31133049917325893372657672),(803,3514649),(804,3547417),(818,3481897),(819,1860034479222349855),(836,3547447),(844,3547457),(853,3481929),(854,3514697),(884,15436906723),(973,13208364209366676987945),(1094,140203706269907),(1096,8486511133003174191143),(1145,262470492037476332793191841836),(1158,3383655),(1160,10330469437794794242065),(1163,125357748363336),(1166,125354527137816),(1174,3800421132487614603289),(1200,2810167),(1202,1761428),(1210,89464347903039054343880729),(1220,10330505466592283009046),(1231,96718788228417419125006368),(1255,11437373174605322436639),(1272,139654889193573),(1274,1148555359033999519),(1277,12618036868861837647879),(1295,9297978754048064987190),(1339,126459139039334),(1379,38690238350585758451236886),(1440,14563328024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x199c0d5868f025d 0xa005c3290526 0x6ac31f808f0026 0x364261800b0cce) (w 0x25844e740038306 0xc26181df13f6 0x18fc017855a8017 0xe26180030cce)) (q (w 0x3e00380210e95 0x19a008c00704a5 0x1dda009c0310032 0x201402782390016) (w 0xfd400c803100ce 0x740e988290fba 0x4e40088017104e 0x245a005c0490032))) (q (q (w 0xd6400680250032 0x4e4005801d01f2 0xc2005c13903a6 0x40a44011933e) (w 0x21341dd800f00ce 0x6401880070fda 0x247200ac00b0092 0xb200bc0050042)) (q (w 0x76406e81370012 0x1cac00086e90e86 0x843a0873f0e66 0x2600c803106b2) (w 0x5a00ec4eb07fd 0x5400580090472 0x1dfa004c0490032 0xc40338003125a)))) (q (q (q (w 0x16443f240038032 0x40b0861d0006 0x2c02a806703d6 0x5e01880190076) (w 0x1f8403c80011121 0x3e40e48017003f 0x5e018800b00aa 0x6d4075801111e5)) (q (w 0x199435586970db2 0x191432386490aae 0x8945638057109e 0x36449689890a3e) (w 0x18740c1806700aa 0x58429580190062 0x4601d80670002 0x9600c803100d6))) (q (q (w 0x24b441a847d023d 0x943f08001108a 0x2c00a80090776 0xf43f240258062) (w 0x12e43f187710eaa 0x7ac00083f70006 0xec0058067009e 0x7c0188019000e)) (q (w 0x2c00a8055002e 0x2407c80250396 0x6400840038062 0x24b441a40118062) (w 0x1f84000801d108a 0x2c00182390022 0x1240188009002a 0x1fea004c0230007))))) (q (q (q (q (w 0x6c01887d7125a 0x13400980118002 0x124001800b0012 0x4dc5a080908007) (w 0x1c341e883a48013 0x273c395803f032a 0x10541ce86e70d12 0x1ccc000874303b2)) (q (w 0x3c00480210e82 0xc4001800b0776 0xac3a540098032 0xac48e400f800e) (w 0x240078101000a 0x3fa002c0230032 0x34434389650c8e 0x217c0ec87850af6))) (q (q (w 0x1c0b487ed0002 0xe641d240098062 0x13640ca838f0e4e 0x52442081990012) (w 0xeec3f6800110be 0x1c018885700aa 0xc00580490032 0x5bc0954009800a)) (q (w 0x3e01881d900aa 0x1e6c009c1bf06b9 0x1984332890d0d2a 0x65438e826712ea) (w 0x8bc01f848102d2 0x15440ec800f0ef2 0x1f7c0e388370276 0x64018850b06b2)))) (q (q (q (w 0x24b40008a76801f 0x26c14480190062 0x115a00ac01909ee 0x5e2b1859b111a) (w 0xc841bf818b13e9 0x1a64356835d0946 0x28400b86e70dca 0xc413384df1222)) (q (w 0x1a5c0098562802f 0x5c31f8647121a 0x287c0ca871504ce 0x164402e822f007e) (w 0x34245809d0fca 0x3c00a87e30002 0x15407c83bb0a16 0x2c00c803106b2))) (q (q (w 0x1240018009000a 0x215c07289f08003 0xc4018019000e 0xa32003c0070002) (w 0x2c003850b0022 0x12400080050006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h58 h81 h92 h106 h110 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4077,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1014 u28 28),(R Z1957 u110 110),Z3231⟩,⟨Z400,(R u120 Z1228 120),Z2254,Z3572⟩,⟨(R (R Z588 u28 28) u44 44),Z1525,(R Z2457 u44 44),Z3875⟩,⟨Z795,Z1724,(R u101 (R u85 Z2742 85) 101),Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),Z2011,Z3318⟩,⟨Z459,Z1341,(R u101 Z2313 101),Z3644⟩,⟨(R Z668 u69 69),Z1553,Z2577,Z3910⟩,⟨Z819,Z1782,(R Z2829 u56 56),Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u120 Z2057 120),Z3433⟩,⟨(R u106 Z504 106),(R u124 (R u92 Z1427 92) 124),Z2388,Z3719⟩,⟨Z709,Z1591,Z2630,Z3932⟩,⟨Z922,Z1828,(R (R u120 Z2906 120) u128 128),Z4036⟩⟩,⟨⟨⟨Z182,Z4158,Z182,Z182⟩,Z1190,Z2188,Z3508⟩,⟨Z542,(R u85 Z1487 85),Z2420,Z3787⟩,⟨Z773,(R Z1629 u28 28),(R u120 Z2679 120),Z3952⟩,⟨Z959,(R u101 Z1891 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1026 92),(R u37 Z1970 37),(R Z3236 u59 59)⟩,⟨Z404,(R u121 Z1274 121),(R u106 Z2260 106),Z3579⟩,⟨(R u92 Z597 92),Z1533,Z2466,Z3885⟩,⟨Z805,(R u106 Z1749 106),(R u120 Z2790 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z2029,Z3323⟩,⟨Z471,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2322 101),Z3654⟩,⟨Z677,Z1559,(R Z2588 u122 122),Z3918⟩,⟨Z824,Z1797,(R u120 Z2839 120),Z4021⟩⟩,⟨⟨⟨Z150,Z4136,Z150,Z150⟩,(R u21 Z1140 21),(R u121 (R u106 Z2100 106) 121),Z3439⟩,⟨Z513,(R u124 (R u92 Z1433 92) 124),Z2394,Z3742⟩,⟨(R Z720 u110 110),Z1597,(R Z2642 u123 123),Z3938⟩,⟨(R Z930 u81 81),(R Z1842 u44 44),(R (R u120 Z2911 120) u128 128),Z4041⟩⟩,⟨⟨⟨Z284,Z4167,Z284,Z284⟩,(R Z1205 u56 56),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z547,Z1496,Z2426,Z3816⟩,⟨Z777,(R u92 Z1638 92),(R u124 (R u120 Z2684 120) 124),Z3959⟩,⟨Z979,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4087,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1305,(R u106 Z2264 106),Z3615⟩,⟨Z618,Z1541,(R (R Z2484 u110 110) u128 128),Z3900⟩,⟨Z810,Z1754,(R u120 Z2794 120),Z3993⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z2046,Z3333⟩,⟨(R u106 Z489 106),(R u92 Z1368 92),Z2343,Z3661⟩,⟨Z690,Z1572,(R Z2593 u122 122),Z3923⟩,⟨Z894,Z1810,Z2849,Z4026⟩⟩,⟨⟨⟨Z159,Z4142,Z159,Z159⟩,(R u85 Z1157 85),(R u106 Z2145 106),Z3460⟩,⟨Z518,(R u124 (R u92 Z1439 92) 124),Z2411,Z3758⟩,⟨Z747,Z1601,Z2650,Z3943⟩,⟨Z936,Z1855,(R u121 Z2942 121),Z4045⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1217 120),(R Z2219 u123 123),Z3524⟩,⟨Z556,Z1504,Z2430,Z3824⟩,⟨Z784,Z1659,(R u124 Z2688 124),Z3965⟩,⟨(R Z986 u81 81),(R u37 Z1909 37),(R Z3182 u61 61),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z3268⟩,⟨(R u65 Z443 65),(R u92 Z1325 92),(R u124 Z2268 124),Z3619⟩,⟨Z648,Z1545,(R u121 Z2516 121),Z3904⟩,⟨Z814,Z1765,Z2804,Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2052,Z3341⟩,⟨(R u106 Z498 106),(R Z1393 u123 123),Z2382,Z3668⟩,⟨Z698,Z1586,(R (R Z2616 u49 49) u59 59),Z3927⟩,⟨Z898,Z1815,(R u120 Z2886 120),Z4032⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u85 Z1170 85),(R (R u106 Z2167 106) u122 122),Z3500⟩,⟨Z522,(R u85 Z1475 85),Z2415,Z3764⟩,⟨Z761,Z1606,(R u120 Z2674 120),Z3947⟩,⟨Z945,Z1870,(R u58 (R u57 Z2951 57) 58),Z4051⟩⟩,⟨⟨Z334,(R u120 Z1223 120),(R u106 Z2250 106),Z3563⟩,⟨Z565,Z1514,Z2437,Z3861⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u124 Z2693 124),Z3971⟩,⟨Z1001,(R u101 Z1934 101),(R (R Z3209 u110 110) u122 122),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),(R u37 Z1959 37),(R (R Z3232 u59 59) u61 61)⟩,⟨Z401,Z1229,(R u124 Z2255 124),Z3575⟩,⟨(R (R Z589 u28 28) u44 44),Z1529,(R Z2458 u44 44),Z3880⟩,⟨Z796,Z1728,(R u101 (R u85 Z2745 85) 101),Z3979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),Z2016,Z3319⟩,⟨Z460,Z1358,(R u101 Z2316 101),Z3645⟩,⟨(R Z669 u69 69),Z1554,Z2579,Z3911⟩,⟨Z821,Z1785,(R Z2830 u56 56),Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2059,Z3434⟩,⟨(R u106 Z505 106),(R u124 (R u92 Z1429 92) 124),Z2389,Z3721⟩,⟨Z714,Z1592,Z2636,Z3933⟩,⟨Z924,Z1837,(R (R u120 Z2907 120) u128 128),Z4037⟩⟩,⟨⟨⟨Z184,Z4159,Z184,Z184⟩,Z1193,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3510⟩,⟨Z543,(R u85 Z1488 85),Z2421,Z3789⟩,⟨Z774,(R Z1631 u28 28),(R u120 Z2680 120),Z3953⟩,⟨Z962,(R u101 Z1895 101),(R u121 Z3132 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1030 92),(R u37 Z1972 37),Z3257⟩,⟨Z405,(R u121 Z1277 121),(R u124 (R u106 Z2261 106) 124),Z3602⟩,⟨(R u92 Z603 92),Z1536,Z2468,Z3886⟩,⟨Z806,Z1750,(R u120 Z2791 120),Z3985⟩⟩,⟨⟨⟨Z87,Z4107,Z87,Z87⟩,(R u85 Z1104 85),(R Z2034 u56 56),Z3325⟩,⟨Z473,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2325 u110 110),Z3656⟩,⟨Z681,Z1560,(R Z2589 u122 122),Z3919⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,(R u120 Z2840 120),Z4022⟩⟩,⟨⟨⟨Z155,Z4139,Z155,Z155⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3451⟩,⟨Z515,(R u124 (R u92 Z1435 92) 124),Z2399,Z3746⟩,⟨(R Z721 u110 110),Z1598,(R Z2644 u123 123),Z3939⟩,⟨(R Z931 u81 81),(R Z1843 u44 44),(R u121 Z2939 121),Z4042⟩⟩,⟨⟨Z287,Z1214,(R (R Z2196 u41 41) u59 59),Z3517⟩,⟨Z550,Z1500,Z2427,Z3820⟩,⟨Z780,(R u92 Z1643 92),(R u120 Z2685 120),Z3960⟩,⟨Z980,Z1905,(R u121 Z3144 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R (R Z1309 u25 25) u28 28),(R u124 (R u106 Z2265 106) 124),Z3616⟩,⟨Z621,Z1542,(R (R Z2485 u110 110) u128 128),Z3901⟩,⟨Z811,(R u106 Z1755 106),(R u120 Z2795 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4113,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u120 Z2047 120),Z3335⟩,⟨(R u106 Z492 106),(R u92 Z1372 92),Z2344,Z3663⟩,⟨Z694,Z1582,Z2594,Z3924⟩,⟨Z895,Z1811,Z2850,Z4027⟩⟩,⟨⟨⟨Z160,Z4143,Z160,Z160⟩,(R u85 Z1166 85),(R u106 Z2158 106),Z3465⟩,⟨Z519,(R u124 (R u92 Z1440 92) 124),Z2412,Z3760⟩,⟨Z749,Z1602,Z2651,Z3944⟩,⟨Z941,Z1865,(R u121 Z2943 121),Z4048⟩⟩,⟨⟨(R Z323 u5 5),(R u120 Z1218 120),(R Z2220 u123 123),Z3525⟩,⟨Z557,Z1511,Z2432,Z3825⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),Z2689,Z3966⟩,⟨Z989,(R u37 Z1910 37),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u101 Z1998 101),Z3274⟩,⟨(R u65 Z449 65),(R u92 Z1326 92),(R u124 Z2269 124),Z3620⟩,⟨Z651,Z1546,(R Z2537 u81 81),Z3906⟩,⟨Z816,Z1770,Z2806,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u120 Z2053 120),Z3384⟩,⟨(R u106 Z500 106),(R u92 Z1421 92),Z2383,Z3670⟩,⟨Z702,Z1587,(R (R Z2618 u49 49) u59 59),Z3928⟩,⟨Z899,Z1818,(R u120 Z2892 120),Z4033⟩⟩,⟨⟨⟨Z176,Z4149,Z176,Z176⟩,Z1180,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3501⟩,⟨Z528,(R u85 Z1478 85),Z2416,Z3776⟩,⟨Z766,Z1615,(R u124 Z2675 124),Z3948⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2953 57) 58),Z4052⟩⟩,⟨⟨Z335,(R u120 Z1224 120),(R u106 Z2251 106),Z3564⟩,⟨Z567,Z1515,Z2443,Z3866⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3972⟩,⟨(R Z1010 u28 28),(R u101 Z1937 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1020 92),(R u37 Z1961 37),(R (R Z3233 u59 59) u61 61)⟩,⟨Z402,(R u121 Z1265 121),(R u124 Z2257 124),Z3577⟩,⟨(R (R Z590 u28 28) u44 44),Z1530,(R Z2460 u44 44),Z3881⟩,⟨Z797,(R Z1734 u42 42),(R u101 (R u85 Z2746 85) 101),Z3980⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),Z2022,Z3321⟩,⟨Z462,(R (R Z1362 u25 25) u28 28),(R u101 Z2317 101),Z3652⟩,⟨(R Z670 u69 69),Z1557,Z2583,Z3916⟩,⟨Z822,Z1787,(R u120 Z2837 120),Z4019⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u21 Z1132 21),(R u121 (R u106 Z2093 106) 121),Z3436⟩,⟨Z506,(R u124 (R u92 Z1430 92) 124),Z2390,Z3722⟩,⟨Z718,Z1595,Z2639,Z3934⟩,⟨Z927,(R Z1839 u44 44),(R (R u120 Z2909 120) u128 128),Z4038⟩⟩,⟨⟨⟨Z191,Z4160,Z191,Z191⟩,Z1196,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3512⟩,⟨Z544,(R u85 Z1490 85),Z2424,Z3791⟩,⟨Z775,(R Z1632 u28 28),(R u124 Z2681 124),Z3954⟩,⟨Z969,(R u101 Z1896 101),(R u121 Z3137 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u101 Z1985 101),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),(R u106 Z2262 106),Z3613⟩,⟨(R u92 Z608 92),Z1539,Z2470,Z3895⟩,⟨Z807,(R u106 Z1752 106),(R u120 Z2792 120),Z3987⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u85 Z1105 85),(R u120 Z2043 120),Z3327⟩,⟨(R Z484 u42 42),(R (R Z1366 u28 28) u59 59),Z2332,Z3658⟩,⟨Z683,Z1562,(R Z2591 u122 122),Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,(R u120 Z2841 120),Z4024⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,(R u21 Z1144 21),(R u121 Z2106 121),Z3452⟩,⟨Z516,(R u124 (R u92 Z1436 92) 124),Z2401,Z3747⟩,⟨(R Z722 u110 110),Z1599,(R Z2645 u123 123),Z3940⟩,⟨(R Z932 u81 81),(R Z1844 u44 44),(R u121 Z2940 121),Z4043⟩⟩,⟨⟨Z288,(R u120 Z1215 120),Z2201,Z3521⟩,⟨Z554,Z1501,Z2428,Z3821⟩,⟨Z782,(R u92 Z1644 92),(R u120 Z2686 120),Z3963⟩,⟨Z982,(R u37 Z1906 37),(R u121 Z3150 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R Z3263 u123 123)⟩,⟨(R u65 Z440 65),(R u92 Z1315 92),(R u124 Z2266 124),Z3617⟩,⟨Z645,Z1543,(R Z2486 u128 128),Z3902⟩,⟨Z812,(R u106 Z1758 106),Z2796,Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u120 Z2049 120),Z3337⟩,⟨(R u106 Z495 106),(R u92 Z1373 92),Z2345,Z3665⟩,⟨Z695,Z1583,Z2613,Z3925⟩,⟨Z896,Z1813,Z2851,Z4028⟩⟩,⟨⟨⟨Z161,Z4146,Z161,Z161⟩,(R u85 Z1168 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3467⟩,⟨Z520,(R u92 Z1441 92),Z2413,Z3762⟩,⟨Z753,Z1603,Z2657,Z3945⟩,⟨Z943,Z1868,(R u121 Z2944 121),Z4049⟩⟩,⟨⟨Z331,(R u120 Z1221 120),(R Z2221 u123 123),Z3545⟩,⟨Z558,Z1512,Z2434,Z3830⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R u124 (R u120 Z2690 120) 124),Z3967⟩,⟨Z990,(R u37 Z1913 37),(R (R Z3206 u122 122) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1999 101),Z3280⟩,⟨(R u65 Z450 65),(R u92 Z1328 92),Z2276,Z3632⟩,⟨(R Z665 u69 69),Z1547,Z2541,Z3908⟩,⟨Z817,Z1773,Z2823,Z4013⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u120 Z2054 120),Z3417⟩,⟨(R u106 Z501 106),(R u92 Z1423 92),Z2385,Z3689⟩,⟨Z703,Z1588,Z2623,Z3930⟩,⟨Z903,Z1824,(R u120 Z2897 120),Z4034⟩⟩,⟨⟨⟨Z177,Z4152,Z177,Z177⟩,Z1182,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3505⟩,⟨Z531,(R u85 Z1481 85),Z2417,Z3783⟩,⟨Z771,(R Z1627 u28 28),Z2677,Z3949⟩,⟨Z954,(R u101 Z1889 101),(R u58 (R u57 Z2955 57) 58),Z4053⟩⟩,⟨⟨(R Z352 u69 69),(R u120 Z1226 120),(R u124 (R u106 Z2252 106) 124),Z3569⟩,⟨(R Z586 u28 28),Z1516,Z2444,Z3868⟩,⟨Z793,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3973⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),Z3211,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1023 92),(R u37 Z1969 37),(R (R Z3234 u59 59) u61 61)⟩,⟨Z403,(R u121 Z1268 121),(R u124 Z2259 124),Z3578⟩,⟨(R (R Z591 u28 28) u44 44),Z1532,(R Z2461 u44 44),Z3883⟩,⟨Z804,(R Z1737 u42 42),(R Z2777 u56 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),Z2026,Z3322⟩,⟨Z470,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3653⟩,⟨Z671,Z1558,Z2586,Z3917⟩,⟨Z823,Z1791,(R u120 Z2838 120),Z4020⟩⟩,⟨⟨⟨Z149,Z4135,Z149,Z149⟩,(R u21 Z1133 21),(R u121 (R u106 Z2096 106) 121),Z3437⟩,⟨Z512,(R u92 Z1431 92),Z2392,Z3724⟩,⟨(R Z719 u110 110),Z1596,(R Z2641 u123 123),Z3935⟩,⟨Z929,(R Z1840 u44 44),(R (R u120 Z2910 120) u128 128),Z4040⟩⟩,⟨⟨⟨Z247,Z4161,Z247,Z247⟩,Z1199,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3514⟩,⟨Z545,(R u85 Z1493 85),Z2425,Z3792⟩,⟨Z776,(R u92 Z1637 92),(R u124 Z2682 124),Z3955⟩,⟨Z971,(R u101 Z1898 101),(R u121 Z3138 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u1 Z411 1),Z1288,(R u124 (R u106 Z2263 106) 124),Z3614⟩,⟨Z613,Z1540,(R (R Z2482 u110 110) u128 128),Z3897⟩,⟨Z808,(R u106 Z1753 106),(R u120 Z2793 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4109,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1106 85),(R u120 Z2045 120),Z3328⟩,⟨Z486,(R (R Z1367 u25 25) u59 59),Z2333,Z3660⟩,⟨Z684,Z1563,(R Z2592 u122 122),Z3922⟩,⟨Z883,Z1808,(R u120 Z2842 120),Z4025⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3458⟩,⟨Z517,(R u124 (R u92 Z1438 92) 124),Z2409,Z3756⟩,⟨(R Z723 u110 110),Z1600,Z2647,Z3941⟩,⟨(R Z933 u81 81),Z1849,(R u121 Z2941 121),Z4044⟩⟩,⟨⟨Z293,Z1216,(R Z2217 u123 123),Z3522⟩,⟨Z555,Z1503,Z2429,Z3823⟩,⟨Z783,(R Z1656 u128 128),(R u124 Z2687 124),Z3964⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z3158,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3267⟩,⟨(R u65 Z441 65),(R u92 Z1317 92),Z2267,Z3618⟩,⟨Z647,Z1544,(R (R Z2487 u110 110) u128 128),Z3903⟩,⟨Z813,Z1761,Z2797,Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R u120 Z2051 120),Z3339⟩,⟨Z496,(R u92 Z1375 92),(R Z2354 u42 42),Z3666⟩,⟨Z697,Z1585,(R (R Z2615 u49 49) u59 59),Z3926⟩,⟨Z897,Z1814,Z2858,Z4029⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u85 Z1169 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3488⟩,⟨Z521,Z1447,Z2414,Z3763⟩,⟨Z756,Z1604,Z2663,Z3946⟩,⟨Z944,Z1869,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4050⟩⟩,⟨⟨Z332,Z1222,(R Z2222 u123 123),Z3547⟩,⟨Z559,Z1513,Z2435,Z3854⟩,⟨Z789,(R u101 (R u65 Z1692 65) 101),(R u124 (R u120 Z2691 120) 124),Z3969⟩,⟨Z996,(R u101 Z1932 101),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2009,Z3317⟩,⟨Z455,(R Z1339 u122 122),(R u37 Z2285 37),Z3641⟩,⟨(R Z666 u69 69),Z1548,(R Z2564 u49 49),Z3909⟩,⟨Z818,Z1774,Z2824,Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u120 Z2056 120),Z3432⟩,⟨(R u106 Z503 106),(R u124 (R u92 Z1424 92) 124),Z2387,Z3716⟩,⟨Z705,Z1589,Z2626,Z3931⟩,⟨Z908,Z1825,(R u120 Z2898 120),Z4035⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,Z1187,Z2170,Z3506⟩,⟨Z539,(R u85 Z1484 85),Z2418,Z3784⟩,⟨Z772,(R Z1628 u28 28),(R u124 (R u120 Z2678 120) 124),Z3951⟩,⟨Z956,(R u101 Z1890 101),(R u124 (R u92 Z3098 92) 124),Z4055⟩⟩,⟨⟨Z372,(R u120 Z1227 120),(R u106 Z2253 106),Z3570⟩,⟨(R Z587 u44 44),Z1519,Z2449,Z3874⟩,⟨Z794,Z1712,(R u101 (R u85 Z2736 85) 101),Z3974⟩,⟨(R Z1013 u28 28),(R u101 Z1941 101),Z3219,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
