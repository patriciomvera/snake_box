import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2749056 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15503532199) (lf 15101206733) (lf 958547)) (node (lf 112710479126669) (lf 11879702673) (lf 119311307448473) (lf 140203773386943)) (node (lf 99516339658901) (lf 851282596235411612) (lf 123710025162959) (lf 3375413)) (node (lf 52231030431771) (lf 99135754527523827993837576) (lf 131407143297191) (lf 3309933))) (node (node (lf 13221666949) (lf 1044931881915957384) (lf 14698602707) (lf 1859763)) (node (lf 96217938927759) (lf 1482805) (lf 51133398294557) (lf 3162371)) (node (lf 47830836371475) (lf 4228358177) (lf 9371954918370892693662) (lf 3375433)) (node (lf 2214846489) (lf 14631420108) (lf 15638241481) (lf 3506557))) (node (node (lf 891803995215036551) (lf 12684992677) (lf 990909030104334484) (lf 8523833435)) (node (lf 7674638256168252850312) (lf 1556646) (lf 121510733455517) (lf 3178765)) (node (lf 1269787) (lf 125908377247941) (lf 141302345375905) (lf 3424597)) (node (lf 123705863954589) (lf 5436465223) (lf 139104127590573) (lf 86871887822876))) (node (node (lf 110510650499205) (lf 16040468655) (lf 48934106603593) (lf 139104127525053)) (node (lf 46731190542357) (lf 8389107771) (lf 53332690034719) (lf 3440927)) (node (lf 981886983952621714) (lf 127007486189767) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 125905692598437) (lf 16040714383) (lf 16040960209) (lf 2080894)))) (node (node (node (lf 9798992004) (lf 1035923583082487942) (lf 14027399313) (lf 974899)) (node (lf 112711552966797) (lf 11879653521) (lf 1008925627905540248) (lf 1153061708313116862)) (node (lf 117110136316053) (lf 8523341871) (lf 123710025097375) (lf 3522869)) (node (lf 88521357615247) (lf 128107668906181) (lf 1071984270166769830) (lf 3482023))) (node (node (lf 1006706695) (lf 1532077) (lf 102762974726248130400632900) (lf 8389566549)) (node (lf 113810124955783) (lf 4094074901) (lf 53332555767837) (lf 3252619)) (node (lf 1253401) (lf 55530505183301) (lf 106389051217826615441096736) (lf 3490121)) (node (lf 6509830175) (lf 7315497029) (lf 1049465172316979368) (lf 3408255))) (node (node (lf 40133852209157) (lf 15906349229) (lf 103367511432038939215151174) (lf 16980598971)) (node (lf 1812111379) (lf 335897) (lf 139103322218701) (lf 3178773)) (node (lf 32437673615379) (lf 1026932878649892996) (lf 9445746397716005126304) (lf 3359063)) (node (lf 88521223381137) (lf 6375989319) (lf 69826438291535) (lf 98966650126366))) (node (node (lf 92919001391241) (lf 12819226767) (lf 48934106505241) (lf 1139548160517701820)) (node (lf 46731190509573) (lf 8389107765) (lf 53332689936415) (lf 3309861)) (node (lf 85837127663781805736230924) (lf 127007083520135) (lf 1062977070778040484) (lf 3391845)) (node (lf 99517413499013) (lf 53331750395977) (lf 17248919761) (lf 99517413499013)))) (node (node (node (lf 2483134469) (lf 3288670217) (lf 5839167571) (lf 811091)) (node (lf 17043571204103) (lf 3557187603) (lf 14832853147) (lf 8658083965)) (node (lf 117110136283269) (lf 12819325087) (lf 140202699612319) (lf 3350935)) (node (lf 855771900802187406) (lf 8560226109437932765320) (lf 57731273269289) (lf 3252619))) (node (node (lf 4764917767) (lf 3288703013) (lf 102762974726246480931749908) (lf 7852433461)) (node (lf 1187857) (lf 103366241173668) (lf 51132995575837) (lf 3350935)) (node (lf 119307817394325) (lf 55531042086981) (lf 106390194929469984315408416) (lf 3260747)) (node (lf 53328528777233) (lf 14027432133) (lf 1639370194458083372) (lf 83572547584016))) (node (node (lf 79791760605864921497911300) (lf 3288719399) (lf 103367511432038939215052822) (lf 68727732019293)) (node (lf 945853788618653843) (lf 12819341499) (lf 121510330736797) (lf 3408153)) (node (lf 120407194837147) (lf 47834058006599) (lf 6913040483) (lf 3490135)) (node (lf 725166411895472272) (lf 14027448519) (lf 17114718439) (lf 1474612))) (node (node (lf 7379382255801213173892) (lf 1450033) (lf 123709622509781) (lf 115457138711704186634747966)) (node (lf 83418980732527781374738436) (lf 68723570810909) (lf 69825364418639) (lf 3195179)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 61029942616103) (lf 3359079)) (node (lf 1026915284316102788) (lf 14027448521) (lf 1153052362330144976) (lf 1026915284316102788)))) (node (node (node (lf 11074084997) (lf 128104447385737) (lf 5839151123) (lf 2056419)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 1810525) (lf 141304359002337)) (node (lf 47830433718291) (lf 17114325167) (lf 140202699514015) (lf 3473729)) (node (lf 999903581552459918) (lf 181425459019852) (lf 128108608659625) (lf 3375485))) (node (node (lf 13355786375) (lf 7315234853) (lf 121510330671253) (lf 2056315)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 123709890978005) (lf 3547567)) (node (lf 118757994471572) (lf 112713432342661) (lf 123710025179297) (lf 3178833)) (node (lf 6509830169) (lf 15906480325) (lf 15906676909) (lf 85772107743256))) (node (node (lf 92919001325703) (lf 7449600047) (lf 122060287959238) (lf 114852675792889672121417788)) (node (lf 29139004465171) (lf 16845889723) (lf 9298154428528259072156) (lf 3326235)) (node (lf 120407194820755) (lf 56629748359175) (lf 59930162520101) (lf 3318163)) (node (lf 55528894275589) (lf 14966972615) (lf 17114718383) (lf 1835104))) (node (node (lf 42333143965709) (lf 3288702993) (lf 123709622509721) (lf 115457101795695841518534718)) (node (lf 99516339626131) (lf 103915996946589) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 8117414155484147122316) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3506535)) (node (lf 11745435815) (lf 14027448465) (lf 1153052362061512880) (lf 11745435815))))) (node (node (node (node (lf 1106053) (lf 11745419399) (lf 123709085556881) (lf 1007735)) (node (lf 112711552868493) (lf 97318390276241) (lf 123709622395033) (lf 1153061709118554334)) (node (lf 117108525703317) (lf 1135011022429847708) (lf 140202833862871) (lf 3391797)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877768) (lf 1071984270166999238) (lf 3211631))) (node (node (lf 13221798021) (lf 1044931881915941000) (lf 14430134419) (lf 1728691)) (node (lf 113810124972175) (lf 3557187621) (lf 68725718605853) (lf 3187075)) (node (lf 47830836371463) (lf 11806492702015303843872) (lf 9371950412022486253726) (lf 3408201)) (node (lf 53328528793625) (lf 1679437) (lf 15638241449) (lf 3539325))) (node (node (lf 1122313) (lf 11611185293) (lf 990910679573102740) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 12752142502) (lf 139103053766813) (lf 3293455)) (node (lf 17044376608787) (lf 117111747289221) (lf 9445746397716005191888) (lf 3473749)) (node (lf 88521357598865) (lf 6376005711) (lf 139104127393965) (lf 123155772080156))) (node (node (lf 92919001325701) (lf 12819226791) (lf 48934106603545) (lf 1153060609606910172)) (node (lf 46730922074117) (lf 68723570860085) (lf 69825498701911) (lf 3522847)) (node (lf 1286173) (lf 113812943986823) (lf 128108474179749) (lf 3514795)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 17248936169) (lf 99517145063557)))) (node (node (node (lf 1089541) (lf 1384489) (lf 15101206673) (lf 1007715)) (node (lf 774704907479523460) (lf 797232803100295312) (lf 1008925627771322520) (lf 1148555359906676926)) (node (lf 99516339626117) (lf 8523341855) (lf 140202833862815) (lf 3309881)) (node (lf 105014166282395) (lf 128107668971721) (lf 1071983720075411622) (lf 3359091))) (node (node (lf 1543626759) (lf 1532079) (lf 102762089264516544363790356) (lf 8389566517)) (node (lf 113811198828687) (lf 3557072917) (lf 68725987057741) (lf 3293443)) (node (lf 18143619768341) (lf 55531042054213) (lf 106390194929471084095537184) (lf 3162443)) (node (lf 2214830105) (lf 7315628109) (lf 1941613) (lf 3441023))) (node (node (lf 40133852274697) (lf 15906218125) (lf 103366625961301253300994070) (lf 17114816731)) (node (lf 82814444134824463330082835) (lf 171527303921688) (lf 123709890863261) (lf 3211543)) (node (lf 10404369013426366930962) (lf 1026937276696404100) (lf 9445746397715736690848) (lf 3408215)) (node (lf 123705863938201) (lf 7449862223) (lf 69826438291503) (lf 123155906297886))) (node (node (lf 110511187435657) (lf 16040583343) (lf 53332287332425) (lf 1153060608667254972)) (node (lf 46732801187861) (lf 8389107757) (lf 69825498701855) (lf 3227943)) (node (lf 103914654638235) (lf 127008023044231) (lf 1044961022799544484) (lf 3424613)) (node (lf 125906229502117) (lf 53331750363153) (lf 17248919729) (lf 125906229502117)))) (node (node (node (lf 4630814725) (lf 92919941079177) (lf 6107603027) (lf 811059)) (node (lf 25840603766799) (lf 1378133375302656018) (lf 14967070931) (lf 8658083937)) (node (lf 6641530511650192507012) (lf 17114325179) (lf 140202699579599) (lf 3375425)) (node (lf 999887088878043278) (lf 8560262138234951729288) (lf 57731139051561) (lf 3449251))) (node (node (lf 79187223900077411688054791) (lf 3288702989) (lf 102762974726248130400518164) (lf 8523800679)) (node (lf 44533509398541) (lf 103366241173652) (lf 68725718556701) (lf 3416479)) (node (lf 119307280490633) (lf 55531042021381) (lf 123710025212121) (lf 3293515)) (node (lf 6509830173) (lf 14832771277) (lf 1639378441399271468) (lf 86871082516496))) (node (node (lf 84122371432583) (lf 7449485359) (lf 999917878962176198) (lf 114852675792889672658419804)) (node (lf 1220629) (lf 12685107379) (lf 139103053717661) (lf 3522841)) (node (lf 102814874558611) (lf 56630151028807) (lf 15504023779) (lf 3539287)) (node (lf 1008894837821505680) (lf 14966989007) (lf 16040911055) (lf 1638472))) (node (node (lf 7379454313395251101828) (lf 3288719401) (lf 119311441764553) (lf 115457138711704186634616894)) (node (lf 86321931657363) (lf 103916399665309) (lf 52232641437727) (lf 3244331)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 61029808365639) (lf 3408231)) (node (lf 1026919682631049348) (lf 114912858284177) (lf 1153052362330144944) (lf 1026919682631049348)))) (node (node (node (lf 13221568645) (lf 792726454291169416) (lf 14430150867) (lf 2056403)) (node (lf 87420906365063) (lf 1532083) (lf 53332555817045) (lf 17249067233)) (node (lf 17044108140551) (lf 17114325151) (lf 8265145767599913156766) (lf 3506497)) (node (lf 1318945) (lf 1695949) (lf 15638257865) (lf 3391869))) (node (node (lf 11208351879) (lf 11879686309) (lf 990910679573217476) (lf 8523849851)) (node (lf 7674566190327676371080) (lf 12752142502) (lf 139103322218715) (lf 3358983)) (node (lf 118757524668552) (lf 125908377215173) (lf 141302345490593) (lf 3211601)) (node (lf 6509830161) (lf 13758931085) (lf 16980484301) (lf 86871619387416))) (node (node (lf 110511187370119) (lf 7449468943) (lf 122060220809414) (lf 114852565098911132447113276)) (node (lf 46731190509587) (lf 9224227824150620029082) (lf 1826911) (lf 3440925)) (node (lf 837756402579759250) (lf 56630687948871) (lf 107598678076773038304280644) (lf 3375457)) (node (lf 10773132750418941878276) (lf 16040714439) (lf 16040714415) (lf 1867876))) (node (node (lf 9887797121270329483268) (lf 3288670225) (lf 119311441666201) (lf 141304358985919)) (node (lf 117108525670547) (lf 139100905971885) (lf 123710025195735) (lf 3244337)) (node (lf 8117414157133615890572) (lf 57729796874309) (lf 108203214782563297027211302) (lf 3211625)) (node (lf 96218610196615) (lf 123709085556937) (lf 1153051262549885104) (lf 96218610196615))))) (node (node (node (node (lf 1204357) (lf 15503581351) (lf 14027432081) (lf 974947)) (node (lf 112710479093893) (lf 11879686313) (lf 1008925627905638600) (lf 1153061709118554302)) (node (lf 99516071190661) (lf 1564735) (lf 123710025162911) (lf 3424565)) (node (lf 86441664369572614550798350) (lf 99135754527527676485861384) (lf 1071984270166999206) (lf 3285391))) (node (node (lf 7231862348606289805445) (lf 163831125229612) (lf 14698569875) (lf 137454121795762)) (node (lf 113811198713999) (lf 29140480991253) (lf 53332555767885) (lf 3195139)) (node (lf 10256524826167014998022) (lf 1613893) (lf 1843297) (lf 3424585)) (node (lf 2214846481) (lf 6241787981) (lf 128108474212521) (lf 3359103))) (node (node (lf 40133315338247) (lf 15906218149) (lf 1761367) (lf 17114833147)) (node (lf 1204243) (lf 434217) (lf 123709890928845) (lf 3457297)) (node (lf 32437673631771) (lf 125908377182341) (lf 8302034753247350751392) (lf 3490133)) (node (lf 123705863954585) (lf 7449747535) (lf 1135037413527748780) (lf 1277980))) (node (node (lf 110511187370117) (lf 11745419407) (lf 53332287348809) (lf 1153060609606910140)) (node (lf 46732801155093) (lf 4094074925) (lf 53332690001951) (lf 3178789)) (node (lf 51129237069845) (lf 127008023060679) (lf 130307497435301) (lf 3539297)) (node (lf 125906229469349) (lf 1712209) (lf 17248919785) (lf 125906229469349)))) (node (node (node (lf 872488965) (lf 22542605918217) (lf 8265082710607389065360) (lf 1007699)) (node (lf 918828892453707908) (lf 1466419) (lf 6376087579) (lf 2105473)) (node (lf 117108525670533) (lf 69823216705567) (lf 140202699612375) (lf 3359035)) (node (lf 122608365609119) (lf 8560262142083443769540) (lf 1908841) (lf 3391859))) (node (node (lf 2617368583) (lf 12483674284) (lf 102762974726248130400632852) (lf 7852564565)) (node (lf 927837190414786694) (lf 93091568025196665124454420) (lf 68725987057693) (lf 3318163)) (node (lf 84628054144109948558278664) (lf 46734143692805) (lf 106390194929471084095471648) (lf 3195211)) (node (lf 53328528777241) (lf 6241755149) (lf 68726792429645) (lf 3506559))) (node (node (lf 40134926016521) (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 17114816699)) (node (lf 10403094675) (lf 4228341811) (lf 139103322218653) (lf 3293463)) (node (lf 87421711769747) (lf 1026937276964839556) (lf 9445746396616225063072) (lf 3424599)) (node (lf 123705863938193) (lf 7449731087) (lf 61029808201775) (lf 1294366))) (node (node (lf 110512261177481) (lf 16040452239) (lf 53332287332377) (lf 2089087)) (node (lf 46732801122309) (lf 8389107741) (lf 52232909938719) (lf 3309863)) (node (lf 88521223348365) (lf 1035945575865450695) (lf 1062977070777794724) (lf 3457381)) (node (lf 125906229436549) (lf 12396576851988690042896) (lf 17248886961) (lf 125906229436549)))) (node (node (node (lf 9463472261) (lf 97318121824393) (lf 5704933395) (lf 679987)) (node (lf 43432789811215) (lf 1482931) (lf 14967070875) (lf 8658067553)) (node (lf 7822122132367603810436) (lf 140200551866527) (lf 122609976598687) (lf 3408193)) (node (lf 999903581619609754) (lf 8560262142083443769480) (lf 1621353597059530792) (lf 3187075))) (node (node (lf 9597689991) (lf 7315267629) (lf 121510599237781) (lf 8523800663)) (node (lf 82209907429036952849055752) (lf 99517749035156) (lf 68725718491165) (lf 3449251)) (node (lf 87971199090824) (lf 117111747322053) (lf 123710025179345) (lf 3342667)) (node (lf 2214797329) (lf 15906513101) (lf 16980484325) (lf 123154966773776))) (node (node (lf 92918464454791) (lf 4228243495) (lf 122060287959250) (lf 114852675792889672658419772)) (node (lf 15944596496403) (lf 12685107355) (lf 139103053652125) (lf 3277083)) (node (lf 120407060603027) (lf 56630687899719) (lf 15436906723) (lf 3178845)) (node (lf 1351717) (lf 16040730831) (lf 16040911023) (lf 1736788))) (node (node (lf 15944059559941) (lf 3288719377) (lf 119311441764505) (lf 115457138711704186097745982)) (node (lf 99516071190675) (lf 139100906021045) (lf 69825364418591) (lf 3309867)) (node (lf 8117414157133615939732) (lf 1035945575865442438) (lf 108203214782563847118798918) (lf 3424615)) (node (lf 1368103) (lf 15101206735) (lf 1071986469257216176) (lf 1368103)))) (node (node (node (lf 13221601413) (lf 1044931881915957412) (lf 14698586323) (lf 2056371)) (node (lf 96216999387271) (lf 1466515) (lf 68725987057755) (lf 17249050849)) (node (lf 47830836387863) (lf 140200551768223) (lf 9371954918371161194654) (lf 3522881)) (node (lf 18144022470681) (lf 1794253) (lf 15638257833) (lf 3416479))) (node (node (lf 13355835527) (lf 12685025453) (lf 990910679573217428) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 1556658) (lf 123709890977949) (lf 3383707)) (node (lf 118757994471560) (lf 117111478853765) (lf 123709890961617) (lf 3375445)) (node (lf 88521357631641) (lf 8707854109071898083468) (lf 16980484269) (lf 123155503644696))) (node (node (lf 110512261111943) (lf 11879702695) (lf 1777753) (lf 114852675792886373586534460)) (node (lf 46732801122323) (lf 1548349) (lf 53332690034775) (lf 3522845)) (node (lf 981886983952629915) (lf 56630687883271) (lf 107598678076773038304280612) (lf 3408225)) (node (lf 99517413531813) (lf 13893165199) (lf 140203773452495) (lf 1884262))) (node (node (lf 86321394720901) (lf 11215841098488869093392) (lf 123709622493385) (lf 141304358887615)) (node (lf 117110136283283) (lf 139100905971869) (lf 140202833862875) (lf 3309873)) (node (lf 1302559) (lf 99135754527527676485877828) (lf 131407277777063) (lf 3178861)) (node (lf 127005338443943) (lf 14027432137) (lf 974965) (lf 127005338443943))))) (node (node (node (node (lf 1204359) (lf 15503515783) (lf 15101206729) (lf 974931)) (node (lf 112711552835717) (lf 11879686289) (lf 977398781112287384) (lf 1153061709118423230)) (node (lf 117108257235077) (lf 8523341883) (lf 140202833862863) (lf 3506485)) (node (lf 86441664369572614550765582) (lf 119310502125705) (lf 1044962122311188646) (lf 3342703))) (node (node (lf 1105927) (lf 1433773) (lf 1744981) (lf 8389566565)) (node (lf 96217938911367) (lf 4094074917) (lf 68725987057749) (lf 3227907)) (node (lf 10256777027746147745798) (lf 46734412161093) (lf 106390194929471084095537232) (lf 3457353)) (node (lf 53328528793617) (lf 5436448781) (lf 15638012073) (lf 3383707))) (node (node (lf 40133852209159) (lf 12684992653) (lf 52232641372183) (lf 16980599003)) (node (lf 1543675923) (lf 434201) (lf 139103322218709) (lf 3522835)) (node (lf 50029859676187) (lf 954875284611965060) (lf 9445746397716005191840) (lf 3539285)) (node (lf 123705863954577) (lf 5436465167) (lf 1957999) (lf 139648446742556))) (node (node (lf 110512261111941) (lf 16040452263) (lf 53332287348761) (lf 1153060609606779068)) (node (lf 29139004465157) (lf 4094074909) (lf 69825498701903) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 118210990497927) (lf 1062977070778040516) (lf 3375461)) (node (lf 125905424130181) (lf 53331750412361) (lf 15906709713) (lf 125905424130181)))) (node (node (node (lf 4630585349) (lf 3288670245) (lf 1728595) (lf 1007667)) (node (lf 1171471) (lf 3959857203) (lf 14967087323) (lf 70927023841377)) (node (lf 117110136348821) (lf 69823216607263) (lf 122610245099679) (lf 3391803)) (node (lf 122608365592731) (lf 7969930299079227113608) (lf 57731273498697) (lf 3506547))) (node (node (lf 2617434119) (lf 1417261) (lf 102762974708232082422267924) (lf 7852564533)) (node (lf 927837191354310790) (lf 103915996881045) (lf 68725718556749) (lf 3326211)) (node (lf 88520954912905) (lf 55530236715013) (lf 106390194929471083827036192) (lf 3244363)) (node (lf 2214830097) (lf 7315496973) (lf 68726792429613) (lf 3539327))) (node (node (lf 40134926082057) (lf 1433647) (lf 103367511405016791359471638) (lf 2072701)) (node (lf 14161191059) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3375385)) (node (lf 102815008792731) (lf 1630279) (lf 1859683) (lf 3473751)) (node (lf 123705863905425) (lf 100949364644900102929432590) (lf 1648378493358686254) (lf 1376296))) (node (node (lf 110512261243017) (lf 8781505959783715618958) (lf 48933972287513) (lf 115457138711704186634747998)) (node (lf 83417800140907063963435012) (lf 68723570810925) (lf 69825364451359) (lf 3162411)) (node (lf 103914654638229) (lf 963883583378350214) (lf 1892455) (lf 3506533)) (node (lf 810742502202318980) (lf 123709085573321) (lf 17248690353) (lf 810742502202318980)))) (node (node (node (lf 10000343173) (lf 128104447402121) (lf 6107619411) (lf 111830139851395718072385586)) (node (lf 43433863667727) (lf 12550840499) (lf 9224371956933029675162) (lf 17249067261)) (node (lf 7822230220957683957892) (lf 12819226783) (lf 140202699579551) (lf 3440961)) (node (lf 999903581619609742) (lf 8560262142083443753096) (lf 15638257893) (lf 3219847))) (node (node (lf 11208302727) (lf 3020201997) (lf 119311307415701) (lf 7986798679)) (node (lf 114910844690577) (lf 846776247694688404) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 972865490711117960) (lf 125907840344261) (lf 141302345490649) (lf 3359055)) (node (lf 53328528744465) (lf 14832738501) (lf 15906676941) (lf 1179664))) (node (node (lf 110510650499207) (lf 7449468967) (lf 118761685926086) (lf 114852675792889672658288700)) (node (lf 46730922074131) (lf 12819325083) (lf 9298167940976811344076) (lf 3293467)) (node (lf 120409073885339) (lf 47833655336967) (lf 1876069) (lf 3211615)) (node (lf 55528894341157) (lf 14027448463) (lf 17114718415) (lf 1753174))) (node (node (lf 24740957921293) (lf 3288703017) (lf 123709622509769) (lf 115457138711701987074490430)) (node (lf 117108257235091) (lf 139100906021021) (lf 69825364353055) (lf 3326251)) (node (lf 8117414157133615939724) (lf 1646665) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 1324083581899038726) (lf 123709085573265) (lf 1153052362329948336) (lf 1324083581899038726)))) (node (node (node (lf 11074183301) (lf 1044928033423917192) (lf 14295916691) (lf 1859795)) (node (lf 113809185431687) (lf 12550824083) (lf 68725718605909) (lf 141304291885280)) (node (lf 47830433718279) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 3547567)) (node (lf 2214846493) (lf 1794255) (lf 128108608430249) (lf 3441021))) (node (node (lf 13356032135) (lf 15906250925) (lf 972894631594852500) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 1458342) (lf 139103053766869) (lf 3178761)) (node (lf 972865490711117960) (lf 125907571875973) (lf 141302345474265) (lf 3391829)) (node (lf 88521357631633) (lf 1695823) (lf 15906480301) (lf 1245208))) (node (node (lf 84122371432581) (lf 12819243183) (lf 53332287348821) (lf 141304224522429)) (node (lf 15944596496389) (lf 4094124085) (lf 69825498701915) (lf 3359007)) (node (lf 981886983818403986) (lf 118211393167559) (lf 107598678058756990325784612) (lf 3440993)) (node (lf 95119098552453) (lf 16040845519) (lf 1144045712428351662) (lf 2064508))) (node (node (lf 95118293082253) (lf 11879702697) (lf 123709622493337) (lf 141304358756543)) (node (lf 86321931657349) (lf 139100905906333) (lf 123710025195679) (lf 3227955)) (node (lf 52228882915351) (lf 99135164195684672269221896) (lf 131407143526599) (lf 3195245)) (node (lf 11342766215) (lf 114912724066449) (lf 1007733) (lf 11342766215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8e1aa84650891 0xb9c33484d30f89 0x17c00447e585ba 0xbe415c405380a6) (w 0xaf202fc10b03d2 0x78c15c47e7852a 0x18ec33947e98216 0x1fb6208844c8fd7)) (q (w 0x1fbe120824302e1 0x1fc6303860d0ce5 0x1fce02d80650011 0x112a3fac79d0ed1) (w 0x1d22225c4510c0e 0x1fde39084518f4e 0x1d743fcc79d0f35 0x194e29586530ff7))) (q (q (w 0x5e2255c5ad0956 0xb0a0bcc3bb076e 0xc6434287fd84ce 0x9b613680ac8fff) (w 0x2f2400c6210b09 0x200e1d0808d013e 0x10f42da80210691 0x107432386630876)) (q (w 0x5ec16a8160900b 0x186c21e480782e6 0x198a405c6631013 0x1184216480d8c8a) (w 0x414004480f8822 0x1e9c3d2481181ea 0x195c33987991027 0x205631d863509ea)))) (q (q (q (w 0x205e0a680f902e1 0x2066280835f08b1 0x206e088833d087d 0x207614e829b02bd) (w 0x15d240fc1c50279 0x12043ea48218aa2 0x20963df88238fa6 0x209e3ec84830fa5)) (q (w 0x42421e48298f7e 0x1d243d3873c9057 0x20be3ce8714905b 0x1cb2418c5b51019) (w 0x191433348338f2e 0x20de3d3875a906b 0x20e629787a58f4a 0x112441dc82d085d))) (q (q (w 0x1af43c58616907b 0x20fe0e287cc8f17 0x1d3a420c51708a9 0xb02421c7770f12) (w 0x18442af48458636 0x212618d82bc908f 0x1d74425c79d0e7d 0x213e2d28566909b)) (q (w 0x112441bc8370e91 0x214e100858690a3 0x115a3b0c7630ec1 0x1e4c3a0485586ca) (w 0x10c442cc6db10af 0x1e8432b485b82d2 0x217e19a843a90bb 0x1162430c6450cc9))))) (q (q (q (q (w 0x219628b886386ce 0xe5241ac6991069 0x1b2c0924867880e 0xcd619a8442824b) (w 0x1532365c1bd0325 0x4243ea4869880e 0x16d4335486b8fa2 0x1ab635686cc90db)) (q (w 0x1cca366c2450459 0x8941cc86f50eb2 0x21c60ff82be90df 0x3f4439c2990565) (w 0x21de1b3800890eb 0x10ca43cc1dd0571 0x1bda215c42b0c02 0x10f237bc2250d62))) (q (q (w 0xfc10f487b8836 0x21fe0ff82c090fb 0x199a440c1ff0081 0x18d43f0488385fa) (w 0x221e269843c910b 0xaca444c1bd0f99 0xec41ca488b852a 0x8ec116488d8726)) (q (w 0x1c0e3ce8702911f 0x1354448c5bb0cd5 0x1d143b187069127 0x1f4c23d87d6912b) (w 0x1db43c48742912f 0x226e2af842f1133 0x2244ec84d0a61 0x8042c4489f853a)))) (q (q (q (w 0x228e17e82b29143 0x8b2452c1f90581 0x227421948a78626 0x22763b187448867) (w 0x22a60e581bd0f95 0x1dc2455c50508b1 0x22be3b388ad8f4e 0xafa320c6410ce5)) (q (w 0x22bc2bc48b18c46 0x22ce3238496915f 0x89245ac4c90a85 0x133444146f58dea) (w 0x22e644f82be916f 0xe8245dc20106d2 0x15341ec848f076e 0xa1411148bd8a96))) (q (q (w 0x16f414285fa917f 0x88c12285f29183 0xa5445148c38b4e 0x23163c9879e9147) (w 0xcd2463c4ad0cad 0x34c09d433589a2 0x232607f813e89a3 0x1eea465c33b0ad5)) (q (w 0x1e4c3a648cd8352 0x1124468c7ab119f 0x1c963c9872491a7 0x14bc1c188d58ebe) (w 0x2366322868291af 0x8b246dc7910d4d 0x1cba46ec2f505f6 0x236e1cc800111b6)))))) (q (q (q (q (q (w 0x237e359879b0cad 0x14c4470c7fb0cad 0x239614a82b491c7 0x239e31a84e30891) (w 0x23a639f879d0e45 0x23ae0a884c3092d 0x8b2476c0810175 0x19ca477c2f705fe)) (q (w 0x13ac29788f18f4a 0x1ac435748f38616 0x1ac632586248d5f 0x1da421486110ab5) (w 0x8b23b4c6b30e7e 0xad415983110482 0x189247ac2950fce 0x11443cc48f78536))) (q (q (w 0x1d463b1875091f3 0x228a439c0f910e5 0xa6c11648fb81f2 0x23fe08588a291fb) (w 0x14ac32b83210fd5 0x1ad43ad87990f56 0x11243a4874d0d7a 0x18a431d84110c6a)) (q (w 0x3ac2164321894e 0x14c235ec6310952 0x214429549018ff6 0x240e2db856690a3) (w 0x17c2470c8e10a55 0x14aa482c5f9047e 0x24142e24907906e 0x193411649058be2)))) (q (q (q (w 0x1ca63b187289213 0x10a2369c6b90da5 0x215c3cf47638656 0x195c306842c9217) (w 0x1adc3cf8745121b 0x1ade38287070d6a 0x1a9e35486a70001 0x10b2354c6290d6d)) (q (w 0x171235ac6b50e82 0x17162f985f9076a 0xac235bc14f0329 0x7f41164705852a) (w 0x1ae635c87088e8b 0x892384c8d50a61 0x242c21646f38de6 0x1cbe3978398921f))) (q (q (w 0x24462af81d50571 0x244e17c82f30459 0x10a448ac60d0cad 0x1ace359873f0f36) (w 0x235629888d506f9 0x10ca488c6111221 0x7c15949178952 0x246e12082b29233)) (q (w 0x15a2393c7890e4d 0x183c339491d8b82 0x248642586d0923f 0x2491c4a50851) (w 0xc82350c6a30d42 0xc143f3432189c6 0x2486490842c8d47 0x239a492c31b0fcd))))) (q (q (q (q (w 0x1a12483c4e3120e 0x104447349278c8a 0x20be417873e9253 0x1ac21a2c3450ad5) (w 0xc6c34546b1884a 0x24ae03f80be8d17 0x112c496c8370a5d 0x24c614380be925f)) (q (w 0x24ce20f829d0c49 0xa7407d814d01a1 0x1e9c3904935883e 0x24de03480c08e43) (w 0x115249cc1bd0271 0x233c224493b8836 0xe644198756927b 0x1bc09f44f989f2))) (q (q (w 0x1d5e1448936827f 0x1d9a419c3d10a89 0xc2c33947678f4e 0x242c32b493789ea) (w 0x3ac259880f127f 0x2ba4a0c62b05e2 0x182c33c494384ca 0x13d422546798aea)) (q (w 0xafa4a2c46906aa 0x8ec1584947852a 0x252611f86650c3a 0x21ba4a5c4b30859) (w 0x1eaa4a6c145028e 0x8a418f494f8f26 0x23a41c24951844e 0x2316462876a91d3)))) (q (q (q (w 0x114a48cc9190e09 0x115a4a9c42109f6 0x211c21749558846 0x17ea4abc62d0656) (w 0x10b22bec5f70afa 0x1a1a4acc7ed105a 0x2484096495b8a16 0x243e48786569243)) (q (w 0x1e743b9495d8966 0x258601f82be92bf 0x258e2e485cb10dd 0xe5a4b2c6110af1) (w 0x1fdc1c04967880e 0x203c416844e8fef 0x104431b835508c2 0x13241fd854c92d3))) (q (q (w 0x10c4485865a92d7 0x1dae3c9876a92db 0x59a44cc8990ab5 0x253c3ba496f828e) (w 0x1dde3c48776929f 0x152a4afc95f0e7d 0x14042a5497187ea 0x24c4a6497387ea)) (q (w 0x171c1a7858a929b 0xdc00b80728b17 0x25d609e8139057e 0x4e23b6c7890ed9) (w 0x14a4bbc13d002e 0x73c09e813901ea 0x25e630e82b280a7 0xb6a4bdc2050575))))))) (q (q (q (q (q (q (w 0xc941c7497d829e 0x11c6238893a92ff 0x33c4c0c9610011 0x19924c1c45508b2) (w 0x1d9c3a449858b6a 0xd54195844f0abe 0x97c44747678aa2 0x4044a587c4911f)) (q (w 0x10fa4c3c62901a6 0x188415849898212 0x26362e886829317 0x17e24c7c6210569) (w 0x24c8c5a1080e 0x118447446af8d5e 0xe844a987d7101e 0x23a61f283f50802))) (q (q (w 0x1fca4a9c50308b1 0x4f4029897501ea 0xdc15f49758272 0x265610382be9327) (w 0x3024cbc0a1032d 0x18d449b49998136 0x2676168831e9337 0x19b415f87e704c6)) (q (w 0xedc1a6499f852a 0x17ec34085a10a86 0x1a06203838f0bee 0x1b6c224817f02cd) (w 0x1d043ce87930e96 0x203c1aa89a18e7e 0x1a043e9846112d2 0x9243eb86370822)))) (q (q (q (w 0x12cc18189530fba 0xb444b082070c52 0x414084881110d6 0x4ec3f382bf01a6) (w 0x1f3432782950542 0x1f14176899f0fc2 0x254e0cd81c50396 0xb4418182410569)) (q (w 0xa544a9812f0fce 0x20524a9c1cb0c9e 0x229a40ac6910616 0x12cc32b48a78632) (w 0xacc43586291347 0xc8c38a879d0f36 0xa8431d86910616 0x1e6e17687cd052a))) (q (q (w 0x1cc10484070af9 0x4ec0f48245006e 0x23a42fd40738572 0x1f4c2d4804d0656) (w 0x7ac12287db0d02 0x81c31484b30562 0x4bc408886b12c2 0x1cc06981050212)) (q (w 0xafc18c8313045a 0x254c3cd87e10fce 0x66c14a82a10416 0x1edc0e587c5038a) (w 0x16443e9457d839e 0x17ec2e884070fba 0xb4418182490be6 0x193c4cf87e10fce))))) (q (q (q (q (w 0x1a062c681cb038a 0x1f742c888670fa5 0x4bc4088961040e 0xc64189822d00e6) (w 0x1e6c3f087e7057e 0x82c2be858d0d02 0x73c0e2819b052a 0xc0a039c1cb0f8a)) (q (w 0x4be11e828b0456 0x1f9c189888f0e09 0x1cc097879b0fc2 0x7140cd864f0416) (w 0x1ce0e587c5039e 0x24fa097c1ed0569 0x25d2145c63b0d22 0x1ce14a820b00e6))) (q (q (w 0x10bc21481650305 0x1e9c3c9873d0dc2 0xcac22687490e9a 0x15f6316841108c2) (w 0xafa2c8c6450ffd 0x1a0614a87e704c6 0xbec17a8749845a 0x1ffe03987df0e9b)) (q (w 0x1d22433c9510fcd 0x16d433287498c92 0xa54158886703e2 0x23a6105866d10cf) (w 0x1f9c33283130d99 0x23a43f086450b22 0x1ffc15982b1020a 0x1cc3ef8295038a)))) (q (q (q (w 0x1ce14a820b12ea 0x1cc13d80530f6d 0x1b362a8857680e7 0x1ffe3f386811339) (w 0x1122474c91b0569 0x246e1aa896902fe 0xaca49fc50308a9 0xa5409c81c50ffe)) (q (w 0x4f24bac66d12a7 0x20444c180370a76 0x1a6c3f0453b820a 0x1e6a4bac9751307) (w 0x71434e87df133e 0x25d408087c5035e 0x1e6e02987b704f6 0xbb44c3882f0645))) (q (q (w 0x1184182869d0fbe 0x1fcc01b87d30582 0x3d4346879b027a 0xa8443584111022) (w 0x25d408087c5035e 0x1e6e02987b704f6 0x203c218897f0fa5 0x1c542a0879d0e7e)) (q (w 0xc1401b8323027a 0x258417686290966 0x1a643ef87e7057e 0x10440d7879b0fc2) (w 0x404408886b0f8a 0x1edc13d897501a6 0xa5434682a100a6 0xa5429d82be80a7)))))) (q (q (q (q (q (w 0x1e6e47488a68a77 0x1f5c3f3853b12a6 0x14e14a807300a6 0xbb425986291029) (w 0x14ee38f871c80e7 0x65a38ec7af0646 0x203e18b82c104ca 0x20be14a874d0565)) (q (w 0x19ac2d4853d0bf5 0x8b415885bd03d6 0x1a04188820711ba 0x16a614a87e7057e) (w 0xc4446e89490459 0x16a63f386810b52 0x9144a4c8a70fcd 0x164446e82b110c2))) (q (q (w 0x15e24a9c2950d32 0x1f7a4bac3550aa2 0x16a4433482f905e 0x414408869d0e9a) (w 0x82c3ef8953105e 0x234422645a98906 0x18ec34884f5126e 0x23d43ff474d8c6a)) (q (w 0x1ffe14a82b30d02 0x20be14a88e91292 0x195a433c63712e9 0x246a468c63b0d22) (w 0x67c3ee81670c6e 0x212415f87cd040e 0x1e7c36d88d10fc2 0x12cc3ce87930e96)))) (q (q (q (w 0x1f1439f874105da 0x34c0808811130e 0x10442d48629105e 0xa5441487d50fae) (w 0x14c22e847f08f2 0xe02029c5250252 0x164446e45a986aa 0x166c1ca46db852a)) (q (w 0xec05c473f880e 0x11a43e94741806e 0x1dc4390838091eb 0x1dc63c987748e43) (w 0x14c3bac2c90f7d 0x1e4e263843c80a7 0x252a48dc29b0579 0x25624a9c63101d6))) (q (q (w 0xd543ee49598822 0xd5422449758892 0x1eac27a893c92ff 0x14c16287d0927b) (w 0x18ec38e893680a7 0x1b8a4c3c6350616 0x18ec33846e38e3e 0x1cfe1b4873e933f)) (q (w 0x242249bc63b126d 0x269634486870bb2 0x250a136c3e104d9 0x11dc40c49438076) (w 0x24a622f89289033 0x1f8a433c58f10cd 0x4744a247e38c6e 0x252e314894a928b))))) (q (q (q (q (w 0x230a49bc635126d 0x117c19048c3850a 0x12ae31384aa8643 0x19e2479c69311e5) (w 0x18dc3b346798c66 0x1aae35580008ecf 0xca000c6a50001 0x1b1c06540338d76)) (q (w 0x1a9637782248197 0xa4a112c6f10449 0x1c3416742938dfe 0xb3e38782ce8d77) (w 0xe62363c72b0731 0x1cc41cc46ef8e5a 0x1bfe39983988de3 0xf3a1ccc7350731))) (q (q (w 0x1e3430b43cf8e6e 0x185e3c786168e1b 0xca36fc7a70dbd 0x1e9c35d40338f4e) (w 0xf3e3d383ce8d77 0x1c32167c79d059d 0x1e24362470d8f3a 0x1b7638f86dc8d8b)) (q (w 0x1a92065c71f0195 0x1e5436346a58f2a 0x1c3e3cb877e8d8f 0x892000c7970001) (w 0x1e5c37742258f2e 0x1b9e3c886e68ddf 0xa4a375c7910dd5 0x1e1437842938f22)))) (q (q (q (w 0x1b0e3ac86c28de3 0x1aaa36bc7590dad 0x1d6437f46ab8eb2 0x1b6638886d88dff) (w 0xc82388c691126d 0xe7440243218d26 0x1cae0d488f28e3f 0x1d9a396c0031005)) (q (w 0x16c39f47318b1e 0x168419d83968e67 0x1cde3fa855c8e6b 0xbc44a989a112d1) (w 0x12cc1aa841101d6 0x23a418182b28e7f 0xad2181c61d0c9a 0xaf23acc1e50532))) (q (q (w 0x169c1ca4767914e 0xea4437477f880e 0x1e162ae855f046a 0xa543c4c1e30569) (w 0x22c40ff80088f1b 0x1e461fa85428f1f 0xc4c44747958a0e 0x2004110821f0576)) (q (w 0x1e5e10085d10b3a 0x1cfe23086370e7d 0x61a3cec59d1001 0x61c04a8183129a) (w 0x174410085848f4f 0x20162d185531007 0x10aa479c741057d 0x1c241c2493781c2)))))))) (q (q (q (q (q (q (q (w 0x10a40698910870b 0x212c3fa862d0856 0x244632286868e13 0x14aa320c4df0c81) (w 0xa5c4be44e189c2 0x143c21088ea929b 0x108c06848eb8c8e 0x3e40a6897d8532)) (q (w 0x19043d2852a9343 0x14aa4d3c49b09be 0x13824d4c49b09be 0x1fc421644e18936) (w 0x1d743ad884b1026 0x14341d049ab8a56 0x26be3248666935b 0x217a4d8c3bb0119))) (q (q (w 0x143c1d049b3899e 0x35435549b58a2a 0x1f403080c281ab 0x26de02b899880c3) (w 0x14c2186c30d0ce5 0x145422c49b9894e 0x26f631f86569377 0x18603089b70011)) (q (w 0x26de363877d0b65 0x1ce61f686c70e71 0x24424dfc69711b1 0xa4c37949c18636) (w 0x99c46e4293859a 0xb8617089bc859b 0x1b324dec0310af1 0x15d2128c25304a2)))) (q (q (q (w 0xbc4de43cb8796 0xc6c28b8686805f 0x15442ad49bd8c8a 0x27161d5855a9387) (w 0x224e3c3650b05 0x1a5c33349c98046 0x17442c449cb8c8a 0x273e2eb88d8939b)) (q (w 0xbec4e8c5bd10c1 0x1bfc3c085b093a7 0x27562d585fa8f03 0x9ce13982770de9) (w 0x9de2ea82050b09 0x2f24ebc69713a5 0x18cc2e749d9815e 0x1824edc6730cea))) (q (q (w 0xd9c22b4061837e 0x277e453868693bb 0x274e322869713a6 0x1e0c183864313b5) (w 0x19d24edc6ef10de 0x204c33ac6770c06 0x135426183a08cef 0x278e324866893c3)) (q (w 0x11624a7c94f0ce9 0x191c1d049e5936a 0x166c1b2839493cf 0xfc41fe83a093d3) (w 0x27b644983a093d7 0x19924f7c6490cc9 0x27c611688dd0b7a 0x1bfa4f9c63b11c1))))) (q (q (q (q (w 0x26aa4fac4e709be 0x1d6a4fbc4a901c2 0x1e2c39e46778cee 0x27e6253852a8f17) (w 0xe5a4fdc35f0741 0xd9422c49fd8672 0x15c204839493ff 0xe5400d838c9403)) (q (w 0x280e07e843e871b 0x14ac502c84d0859 0x28262118008940f 0x282e29587a50cdd) (w 0x2412506c63b0cdd 0x133c4064a0f8bae 0xc743424a118b76 0xc5c4bd4a138bb2))) (q (q (w 0x43c48982b292f7 0x285e04d80b8942b 0xd2250cc0e11295 0x22742144a1b8772) (w 0xf042ba4a1d8ede 0x75415a4a1f878a 0x288e18c82ba9443 0x882512c4e90a5d)) (q (w 0x7e415d4a2783ea 0x28ae28684529453 0x160a0edc23903b5 0x200a11cc5d10b36) (w 0x40445148038b3a 0x30400a808c945b 0xfbc2a54015817e 0x9a40564a2f8a12)))) (q (q (q (w 0x13fc056c1950326 0xd944aa4a31873e 0x28d634e86629467 0x131c2214a378b6a) (w 0x28ee2da86629473 0x25b251ec7ad0ce9 0x10c24b6c60b0c22 0x156c306876f113a)) (q (w 0x196e313896d0cb6 0xdc23b7c3d106dd 0x115422b85010072 0x1fee3fd852c92db) (w 0x113251fc01b0275 0x2142520c52b106e 0x34c1564a4386aa 0x18ec46f87a8948b))) (q (q (w 0x237e25682f10fd6 0x2382523c5bd0cd5 0x18c44a982f10c1a 0x129c295875d1096) (w 0x2926458845692a7 0xdc2525c05b0011 0x293e22a8a4d87b2 0x2946470860d1481)) (q (w 0x1f8a480c9010cb9 0x7ac2b4496592ca 0x13942974a538b72 0x18b43b14a558352) (w 0x295e228844c8ec7 0x149c305837b0af1 0x1acc3bb875b0cae 0x1d2c3a784510ff2)))))) (q (q (q (q (q (w 0x129c20886290fc6 0x1faa52cc3550c6e 0x11b44fc4a5b8c6a 0x1ff613587fc93f3) (w 0x1fb252ec41b08ad 0x7d44334a5f8c6e 0x1d6c3068a5694c3 0x1cae31a852f0e56)) (q (w 0x14aa49bc32b126d 0x210c2ba48f191e2 0x1ff44844a578896 0x298e45386890d0e) (w 0x163c532c32b1135 0x822533c62d0aa2 0x131c3354a6984ba 0x29b620385fa94d7))) (q (q (w 0x24da44cc899085d 0x42c097493788de 0x11ac195842a94df 0x29ce10082be94e3) (w 0x29d621d80210879 0x14c2464c0631191 0x6cc2954a77835a 0x117c27186930952)) (q (w 0x29ee2ec868894f3 0x150a415c47f1055 0x110a53ec40708ee 0x1522086c10d067a) (w 0x2a0634e8a7f8816 0x160a541c6c100f5 0x11d4420436186c2 0x140441945838836)))) (q (q (q (w 0x21604288069067 0x201e2eb85070d11 0x7ba420c3eb0709 0x1bc09d41ef848a) (w 0x2a1e19d843e950b 0x2a261b284070719 0x115a509c6451425 0x4d2545c45507b2)) (q (w 0x10fa546c1c300d2 0x14aa547c43d076e 0x26ca548c6950352 0x221a549c41b08e6) (w 0x106c23a8a958206 0x2a6630d8666952f 0x2a6e084833b0885 0x150a4bec0f512f9))) (q (q (w 0x16d44f74a9d8a06 0x2a7e12f85f693df 0x15aa543c41f150d 0x192c24b4aa18aa6) (w 0x108422a4aa389fa 0x20e641c8674954b 0x2a9e20280810185 0x17ca554c3f10bf1)) (q (w 0x284a555c5fb07aa 0x176c2f94a138d2e 0x2abe272852a955b 0x1d6254dc4811535) (w 0xa7415f475981ea 0x15ac0f785669563 0x80410f41ef8c3e 0x2a1e07b8a869567))))) (q (q (q (q (w 0x15b255ac05b0279 0x34c09a4ab78b72 0x16d434b86629573 0xa6c15f4abb8c8a) (w 0x2afe152870c957b 0x10ea560c18d0279 0x1a644064ac3898e 0x8409d4ac5898e)) (q (w 0xe4524401b8036 0x1bc09e4ac7806e 0x273a565c4831593 0x55406849cf8a0e) (w 0xc6c1614155884a 0x2b3e0f288e4959b 0x283a21bc4370ad5 0x283e34d839b07ea))) (q (q (w 0x28224a6c3151299 0x282622c845506d6 0x2b460f282970561 0x17ca569c35b1251) (w 0x19ac47785d504fe 0x7f413f822095ab 0x8421c834c83fb 0xd5410683808873)) (q (w 0x18ec329420d90ce 0x194e314868f094e 0x15d42bc825703ed 0x2b662a9885295af) (w 0x282e253863b1415 0x278a466c1b91199 0x1aba4f1c22d11de 0x1aca56dc0dd01da)))) (q (q (q (w 0xb5c0af4add894e 0x2b86453892695bf 0x924571c2d10459 0x28aa572c6670cc6) (w 0x2b7c0c94a2b8842 0x18ec17888c695bf 0xfac0d3852e918f 0x2b9e23c8458834f)) (q (w 0x1cc256cc59915b1 0x210c22547318822 0x2382574c35510ce 0x4ba575c4ad05da) (w 0x5b405e4aed820a 0x4443c4416d8182 0x2bbe2818ae68f13 0x1e32578c32b0abd))) (q (q (w 0x2b1c09e478d820a 0x2bd62dd886095e7 0x247257bc6230569 0x17444934af983d6) (w 0x2bf606682da95f7 0xd1a4a7c94f0aed 0xfac2984aff8772 0x2c0e02c81349603)) (q (w 0x2aa2582c33b0881 0x120c4344aa98bae 0x4fe241813e90d3 0x4e409a806f0909) (w 0x2c261e9854c960f 0x1532585c3a5096d 0x1342586c40708fa 0x10042fd44d18086))))))) (q (q (q (q (q (q (w 0x11ec42a4b0f8b76 0x2c4e2ec89269623 0x2bea1dbc3b70871 0x120454344398d2e) (w 0x28ce23d8a32950f 0x1e52399c4830e65 0x16740fe47958d36 0x1c7e25f871e83fb)) (q (w 0x231a181c6450605 0x118439848c78c56 0x1ace31486b28e63 0x261a3b4c62d0ed1) (w 0x18c439f49878d22 0x237e34788de8e7f 0x1caa0d6c1ad13ed 0x119452c472b89c6))) (q (q (w 0x29662ce8ad493ef 0x147628e839f0a41 0x1cc2290c68f118d 0x18ac46f47318c5a) (w 0x6b623681ac918f 0x22395c6930e55 0x253a46fc7cf00ba 0x12941cc494f8c66)) (q (w 0x37c06a4ad58936 0xbf44bc888281ab 0x10ba06fc4d3021e 0x1a6446c4979957e) (w 0x29fe34d8a7e95f7 0x113a58ac5550c49 0xd5423484190232 0x101c24344198c6e)))) (q (q (q (w 0x252a243c5470a92 0x183c30a86571216 0x18dc3ee4b178c52 0x2c6e1aa85749633) (w 0x19aa58ec6450c49 0x150a58fc5bd05f6 0x87a590c40708fa 0x45a591c05903fe)) (q (w 0x236a08bc0070006 0x112408c8b2586b6 0xd542274a5f94be 0x108422d4b278c6e) (w 0x1a8436480ee9653 0x2cae07a813881df 0x112a596c3490881 0x7ec10d444b906e))) (q (q (w 0x2c265848546906f 0x1522597c50308b5 0x2b8a598c4010996 0x5cc0ba8269048e) (w 0x1f3a0b9c1950d96 0x1a644e04ac99592 0x14bc1d2852a95c7 0x1826304891e9667)) (q (w 0x2f422b803d0011 0x1efc3db806901ee 0x10ec53a89b10fae 0x106c3eb491f887a) (w 0x11d43eb491f923e 0x58c48f8b358f7e 0x12de24c8427096e 0x1f6c2bc85a3144d))))) (q (q (q (q (w 0x1a4195837906f6 0x1f543df87b7085e 0xfb42e787e3096e 0x1e0c3aa822f04f2) (w 0x1bbc363886f0e76 0x14bc59983e5078a 0x9c430585ff0a56 0x8c0f9437b84a6)) (q (w 0x88c1cb85b50b7a 0x221f6c5a70bea 0x7c0e984b781e6 0x884111840903fe) (w 0x4ec09e85a707da 0x149423587d300de 0x1bbe22e82710b8e 0x10f453a80f70011))) (q (q (w 0x27ac0ff84bf083a 0x1bc2d383ed0442 0x1640ff822087db 0xd2400485a30e77) (w 0x10f421d8a7501ee 0xf6428f839d097e 0x1f5c20d845708aa 0x14941f687d308ca)) (q (w 0x1bbc3ea83ed88ba 0x5f433687bf0fbe 0x19d413887eb0b8e 0x1e0e34984eb0616) (w 0xdea48fc95103e5 0x1d8438a83230f06 0x1c0c22888ad113a 0x1fc40d487010e0e)))) (q (q (q (w 0x190c32087eb0cea 0xc2c34984eb0ce6 0x156c1d5852c86f7 0x75c437832907d2) (w 0x1f4c3ed85c90b96 0x16742d385a30fba 0x1c5438d87f50ec2 0x1c0e2c686930646)) (q (w 0x13ac3498783034d 0x1f5454b87c48e0f 0xebc3eb843102d2 0x11442ad87e30756) (w 0x1d6c36e884b0fea 0xca438387650eba 0x1f743e987db12c6 0x9f42ce85a70b46))) (q (q (w 0x17fc32087f10352 0x1fac3ef87bf0c16 0x94c11286f90b1a 0x13ac33986430cea) (w 0x1c0c118830b0d26 0x190c30586410cea 0xb143e7837b055a 0x19cc2ff82c70542)) (q (w 0x1a4c0d484eb0c12 0x293c4aa43298616 0xc7c16b80d10266 0x1f8c3eb8423057a) (w 0xa74383875b08a2 0x243db87d30fba 0x1a403781f90402 0x9c4111821d00c6)))))) (q (q (q (q (q (w 0xc2c3f8817d0cda 0x1efc59184eb0d26 0xeb411b886e8267 0x1f4c1f5852d016a) (w 0x74a05ac04300de 0x11ac3ea813d152e 0x1f8c0d387d708ba 0xeae058852502fa)) (q (w 0xeb607980ff0011 0x10c609d813d03a6 0x14942184703912e 0x48400986a68e0f) (w 0x1134217872f0062 0x11744128b3311ce 0x2d41d587030e0e 0x14940be85c90b96))) (q (q (w 0x7543df8b2309d6 0x200415f40138162 0x88a1d5c201016b 0x4c3db80690512) (w 0x1b143b083ab0fba 0x1c6438d84511096 0x4cc19187130e2a 0x7543df87df0652)) (q (w 0xb143e7837b055a 0x1fc40d482a1058e 0x1fac33a85c70c12 0x19cc32185ff0c82) (w 0x4e185869309d6 0x12643ea887b0fad 0x14b422e846b08ca 0x1edc3e983eb034e)))) (q (q (q (w 0x1aba099c06900de 0x3640c181850056 0x61206cc0e702ca 0x2b6c0a581830056) (w 0x1d5406c8b0b01ba 0xf141cc86c70db2 0x1b7c295852f1666 0x39e38d87610e26)) (q (w 0x4cc073845d0275 0x39e069871b0ec2 0x1f542358a850fa5 0x6120b2c45d07da) (w 0x1b5c355814b0122 0x1d9437a86e30123 0x7243db81a704f2 0x6a409d8135112e))) (q (q (w 0x9e43db43298f8a 0x4d435381c90de6 0x1f14194844d0246 0x9e404886f486f7) (w 0x1a43b287b70dc6 0x374076837b0266 0x24606981a901d6 0xac2e787e3024d)) (q (w 0x1ab40c18185079a 0x1bdc37a81410f0e 0xa7420f827901a2 0x1edc3e986e3018a) (w 0x1a403787650012 0x6a4099806300b2 0x2282015c2530f7e 0x1f8c1a787dd0b3a))))) (q (q (q (q (w 0x4ec59a882511ce 0x59404887d50056 0x39c191827104a6 0xa8446787bf0fbe) (w 0x1fc40d4817d0cda 0x19043f586750b8e 0xb1c00980d30c86 0x1a4c18584eb0ce6)) (q (w 0xca409181828057 0x3740768adb0296 0x1d5436a80d91616 0xf1436386f10732) (w 0x4cc295852f1666 0xc8c12987bf0f06 0xac38b86e10ebe 0x19d40d482a1058e))) (q (q (w 0x19cc32186410fd6 0x34c185869309d6 0xb143e740138026 0xf64247851e8057) (w 0x24620d8455087a 0x1bd2009c0130055 0x1bb40fb40c58d56 0x31c01780d98d56)) (q (w 0x32401680d881cf 0x15c40738183030e 0x1ce413c886e8193 0x39e083800881b3) (w 0xafc048836b053a 0x1efc1008b351492 0x2463eb87dd0faa 0xac100879d057d)))) (q (q (q (w 0xc2c33a85c70fba 0x4c319869309d6 0x49e14782ac8027 0x4ec2b780391499) (w 0x106c048845708aa 0x2a143e984650fae 0x1f1425387d50206 0x19b4315852111a2)) (q (w 0x4ce22e87bf0a4a 0x115c22a856f1499 0x1f543eb841b0122 0x14943e9846b08ca) (w 0x3dc542409188ba 0xe5c22f89c90faa 0x11741af83d10fae 0xfcc218414b80de))) (q (q (w 0x1174292814b072a 0x33424b414b80de 0x109424c813b0a3a 0xe8429689550c8e) (w 0xe4c44683e51392 0x15ea0b2c525072a 0x18c415686ef0c26 0x7c00480f70faa)) (q (w 0x5941a7813b01a6 0x8043ee86330296 0x88c11081d503ea 0x4cc3ef809100de) (w 0x1a4c33682a108ba 0x4ce13887bf0e76 0x5b41dd82430119 0x4ec1cb80bd003e))))))))) (q (q (q (q (q (q (q (q (w 0xddc222847b0e06 0x10bc56d8398803f 0x24a42088ad306ba 0x20941928631134e) (w 0x1f5c1ba83950722 0x1efc29280af003e 0x7e3ee863306ee 0x15943ef89e30f89)) (q (w 0xd3425384a903c2 0xe4424088250046 0x1bc1bb8499072a 0x291409d40238f7e) (w 0x239c41186150c02 0xd3c1af87d71252 0x7e400f839b0046 0x88c11081d50402))) (q (q (w 0x1efc39d837700de 0x2341f080bc803f 0xe6c2da89e30bea 0x18ec4ea86548047) (w 0x19b43ef869f0c56 0x8e01181f28297 0x15442af83790af1 0x1ea43fa862f0b1e)) (q (w 0x17d20b2c7ab0ee2 0x16d4011816d8bbe 0x5943ed81e103ce 0x7e43ee86330296) (w 0x8840ea81f50402 0x69c3db80690446 0x12641f2801f0fa6 0x4cc295852f1666)))) (q (q (q (w 0x14940be866d0542 0x1fe442586b909d6 0x1eac3b888cf0f52 0xc8c13887ad0ec2) (w 0x14ec16387bf0056 0x6a418580130f5e 0x49c112401f8d26 0x9f42ba86f90192)) (q (w 0x157c11a832f06f2 0x15440b282510aba 0xfac2ce87dd0c66 0x1ebc35c86e309d6) (w 0x1eac3b887a90fea 0x168c3ed862f0b1a 0x8c2d387d28047 0x18fc0a482ce8047))) (q (q (w 0x156c38782250b66 0xde437c86fb0d4e 0x9442bc827d06b2 0x86c319855103ea) (w 0x1edc2ce80690fba 0x169c3e983eb07d2 0x754151823103b2 0x168c3ed862f0046)) (q (w 0x1eac3b887a90fea 0x7ca011c58d04e2 0x86c4a8843b0ac6 0x7fc3ea878f0582) (w 0x11ac003800300b2 0x11743df87d30122 0x14bc29684990b4e 0xac3df801f0046))))) (q (q (q (q (w 0xc8c13882c7058a 0x1ebc3d6853b0ec2 0x5f433682a10026 0x6a427586930616) (w 0x18740fc82be8027 0x8b200fc66913c6 0x187432482bf03f2 0x91411d85f48047)) (q (w 0x14435086be8123 0x724034813c80a3 0x1bcc37581f68193 0x1efc06487b6824f) (w 0x117c4d540c98f8a 0x126c503413389c6 0x16409e414989ba 0x29920a5c8c90012))) (q (q (w 0x108c22a41658aa2 0x88400c821c82fb 0x8c630e86628033 0x5ea11ac46f0fa9) (w 0x1622121c24b0492 0x118c3f642518e8a 0x28241b8845884a7 0x600081248547)) (q (w 0x496113822b0601 0x23f2077c0c701dd 0xca6160876703f2 0x2a421acc32711b5) (w 0x12042214379894e 0x11021bdc33d020e 0xe41b743ab8222 0x1fac277896286df)))) (q (q (q (w 0x3fc09a43bb8ce2 0xfb602987ce878b 0xfce01080cd0011 0x207a218c8b108a9) (w 0x5d2220c06f0906 0xb9437b418f831e 0x13be56a84dd85be 0x252c2598b170f15)) (q (w 0x1ac1ca451d85da 0x14b6175886e80d7 0x2592035c47b00d5 0xc6c4ad456386aa) (w 0x15c601f84568acb 0x158e22888ad0ac5 0x14aa2bac03f06e1 0x2c9a2bdc4a708be))) (q (q (w 0x1aac376458988a2 0x242c3b145b395ae 0x182601e83708b9f 0x156a317c0430441) (w 0x19ba0edc55f03b6 0x1df22adc4e70b92 0x47c35746418d4a 0xa3c16741198232)) (q (w 0xa3e2528530823f 0x26da167c06f0efd 0x18c1e246a59352 0x95412c85768d5b) (w 0x15de083813a84ab 0x1afe0fa81d50435 0x24ea362c32b108d 0x142c57146d588ea)))))) (q (q (q (q (q (w 0xec13282088daf 0x704566831b032e 0x1b7e34e88b68db3 0x1bae19889c50851) (w 0xf2e52f835b0795 0x1cba36cc50b0db1 0x114420886a70796 0x1a6c34443cb915a)) (q (w 0x1744285831b0ddf 0x1a3431c866e8de3 0x17ea31cc66b0cd2 0x236a337c5b50b42) (w 0x161a37ac32d06a2 0x12c446d46f7840e 0x273237cc0e90942 0x190c18646fb8b36))) (q (q (w 0x12bc24f872e861b 0x16d42d0856c8c87 0xc9c1ab86f48e07 0x1bd60e287c086af) (w 0x159a383c3db0be1 0x31c000470f8c32 0x1f0449287c68e2f 0x3be09180ee8e33)) (q (w 0x2c9a065c1430195 0x169c4b3471b905a 0x120c542474580de 0x259c1db85428eab) (w 0x26421dbc5a7080e 0x78455b47718bb2 0xc6c194477d8b46 0x212430e86868f07)))) (q (q (q (w 0x229c4d247878636 0x1e3e18e8a7a8f17 0xc74116479d91ba 0x1f1e36d888a863b) (w 0x152433585e115f5 0x20b417f89de905b 0x2a456f8196905b 0x21ee0ee8948908f)) (q (w 0xba432e488d8572 0x298c0ee88be9143 0x166455048c98b4e 0x242e0e5813e91fb) (w 0x2372167c483059d 0x120c3a2493b8bb2 0x256e2a8855e8e8b 0xb021dbc483076d))) (q (q (w 0x1bd43e14965862e 0x1e744e546f59152 0x229c194479d8d2e 0x244c4538a288653) (w 0x223614a888d05f2 0xc64453891310f1 0x22a61a782ce90f3 0x20b634c86451059)) (q (w 0x1a1c4c8c31915c9 0x9fc142822c934b 0x27360f28704938b 0x275618b83110459) (w 0x1d524efc29514e5 0x1b7a1dbc06f076e 0x3b438b4a098c3a 0xf641ed86828e2f))))) (q (q (q (q (w 0xf7c28d4a2786ea 0x203228dc911124e 0x9043354a298b7a 0x169c14285bd0446) (w 0x1e6c3f342418d2e 0x5340b9479b852a 0x3e4085800882e7 0xa544384a458f72)) (q (w 0x297e1928744949f 0x298e20385a70bf1 0x32a3cec50b0f39 0x90c40640cb8522) (w 0x17ca148c699099a 0x17ce2ce85d1050a 0x29cc310859d10a5 0x22a6454844894cb))) (q (q (w 0x167c539862110a5 0x4641e0839894f7 0x38c29789a91666 0x1572071c4e30256) (w 0x282415941198b56 0x23740fc89648257 0x157616d822c8783 0x26a646e89d51149)) (q (w 0x4b40fc827f0c5d 0x28264e282208c5f 0xd62542c4831569 0x23a44d4432d865a) (w 0x237444543599116 0x2a864ea82c09353 0x1fd442585510dd5 0x4ae17e812a8dd7)))) (q (q (q (w 0x34c07586f50269 0xe1c14d8a08956f 0x169c1008a7b14e6 0x1a741fa8548870f) (w 0x275435b822c9413 0x3b43538642959b 0x190e217842901ba 0x112248dc91b0459)) (q (w 0x1c3a3fbc3550fee 0x1c3e51d85a30b6a 0x223a569c8bb14f5 0x21fc591873b0622) (w 0x2b8e080890a95bf 0x2c2e26681cb1059 0x4e2148c2910651 0x27543f34b17838a))) (q (q (w 0x203c48982b903ba 0x2c9c4218866901f 0x19b43ff87c89087 0x1f1407087be8f93) (w 0x223644687e081c3 0xa5415986811225 0x2cde19283909667 0x203a59cc0d30ffd)) (q (w 0x244c0c7480f8382 0xe8426586810fce 0x704407850909fe 0x38c224418f8f92) (w 0x10443a887610fda 0x23a419440e38c6a 0x23a44a48b388f93 0x203e3e880d3052a))))))) (q (q (q (q (q (q (w 0x13d4021832b0fed 0x4fc0c781350fa6 0x1f6c31a84110396 0x2ce64ef87dd159e) (w 0x6f4099830b0f99 0x1f6458384a70336 0x1f7c22284271672 0x4743a64b399146)) (q (w 0xc24183852c9677 0x52409988e10956 0x6e425387dd06b6 0x1f644ef84e30642) (w 0x2ce43df8b3b031e 0x228c3ed87df0c76 0x63e4078411159e 0x42c183c8710011))) (q (q (w 0xa540c784ab81f2 0x1f4c5108164831f 0x2b3c3ed82950eaa 0x14b620889df0fba) (w 0x104453c84a91409 0x147631d851c90e3 0x154428e83590fbd 0x1f6c14a89df0fba)) (q (w 0x182c3c24359959e 0x266c1868675079a 0x1fd43d68323030e 0x754127853b0dc6) (w 0x1d4c3a5875105ba 0xacc15a88dd0942 0x4743ef895904a6 0x1f3427a830b00e6)))) (q (q (q (w 0x14b43df81ab06b2 0xa542088acf0fb6 0x1f1443887d90c6a 0xc1e07a830686b3) (w 0x14b614a851d820a 0x1e1631d82ed12b9 0x12c4198807910b5 0x1d24452855c90b7)) (q (w 0x4540ee80cd13aa 0x109c1e089190e0a 0x1e143ef852d052a 0x236a066c4110f8a) (w 0x3c0a183cd0052 0x60c0c3842f0cea 0x1b8c42587ad025a 0x1d4c3a587510da6))) (q (q (w 0x256412984b10942 0x1f3427a830b023a 0x14b43df81ab019a 0x18d40c787c506b2) (w 0x2232007c80f0822 0x3c014c2950956 0x147414a87c8819b 0xf2a0c7c2950307)) (q (w 0x50c1d7800d06ba 0x59c0b4844f0cba 0x13b436e84510f42 0x25643a3873d113a) (w 0x1044259894b1242 0x2274305885c801b 0x1f7c259894b001a 0x47420882dd11ba))))) (q (q (q (q (w 0x2c643ee87cd0562 0x277c424868103ba 0x63c3df81ab0652 0x3c3f080cd0f8a) (w 0x882006c295101e 0x24f4388400f86de 0x3600687d0819b 0x1f643e9852d0ea9)) (q (w 0x118c230845f0f7e 0x94e0e5813c831f 0x36006818f0fa1 0xd5427a88d31335) (w 0x277c1e087dd0f9a 0x97c160418f939a 0x7e40f285a5043a 0x63c51187e08563))) (q (q (w 0x23740fc82b10fa6 0xa543ef87db139a 0x18a42ff85fd0822 0xac446e418f8c5a) (w 0x1f7c3ed87d3139a 0x18a40c784610563 0x78448e418f8c5a 0x340c787d086b3)) (q (w 0x63e2ea8584801b 0x25321b7c4bd0741 0x2c021e5c22d1212 0x6a452043cd8376) (w 0x7ec11044ab89ca 0x14244f641fb84fe 0x237444844b18c8e 0x142427f80a10742)))) (q (q (q (w 0x2a0434e840b0eae 0x147622087d28143 0x121a2aec5090741 0xbf436f869d0962) (w 0x210a0e0c1c10fbe 0x7f43ee87310d7e 0x17e20fec27f0822 0x1f742ea82510ede)) (q (w 0xad40ea82190e62 0x164004829901ea 0xbd413f81fd00c6 0x9463e9844511ba) (w 0x22243c5091411 0x3d408282af106e 0x56451844b1826a 0xe8410c8b0e82b3))) (q (q (w 0xa6407a8159056a 0x12c403180590012 0x1a740e288dd04fe 0x16ec1d041598fbe) (w 0x564333866b0c8e 0x7143ef869d090e 0x2860e287df0142 0x198413f85db0bed)) (q (w 0x13340e0415991ba 0x12c602c80088383 0x1f12305c5110741 0x198624c84a91106) (w 0x88235fc6eb0eb9 0x1bc2d38a63059a 0x1a7446e825104fe 0x104438d876284a3)))))) (q (q (q (q (q (w 0x4d40318008859b 0x168c2b446df9606 0x16941ca46eb8b6a 0x1d5e48e822c8e37) (w 0x1bc16785a710f9 0xf641ce85228edf 0xb3c2038543069a 0xd323c2c69d0e8a)) (q (w 0x1e163a287850992 0x2374568898b0ead 0x97610f822304ba 0x1d5e0f2806f0b4a) (w 0xae22e7c5cf0cad 0x157a3e4c1011226 0x1d8a407c62d143a 0x20de2548a79109a))) (q (q (w 0x226212ec1e504b9 0xcc440748438c5a 0x15a40108afe8663 0x774116484d8ad6) (w 0x217615982b9052e 0x68e27281a31481 0x8b41d085db14c5 0x192432385bb138a)) (q (w 0x101c46086670cd6 0x223243ec69d0b4e 0x12cc3e281010d22 0x1ddc3d686789107) (w 0x1724224874f0ea2 0x1f1a1adc35b09e2 0xcb442144f18a5a 0x48409187d30df2)))) (q (q (q (w 0xd342a882510e8a 0x28dc2d585bb0fb6 0x1f343a48667146a 0x1f841ad80a1163e) (w 0x277c58c87dd09e2 0x28b43c687c50942 0x109c24c88830fbe 0x1f82050c68d0822)) (q (w 0x60e14a86910306 0x7542a8832b101d 0xa5456782b50fb6 0x1f7414a8411060e) (w 0x1e12128c78d13be 0x1f4c28e88290aae 0x1e3427882510562 0x1f6405081830fbe))) (q (q (w 0x1a3422284270f7e 0x229407a89a88143 0x60c3ef878d0012 0x1efc050830510fe) (w 0x293c00440a1801a 0x1f1459980f90216 0x21243e641838966 0x1f4a183c11d04a3)) (q (w 0x25644b484db1192 0x10c3cb8b190fba 0x1f1407081ab1242 0x1a443f083070052) (w 0x1a3420886290306 0x22da014c2950252 0x1b3a0c1cb1f0e92 0x167409687dd0b12))))) (q (q (q (q (w 0xc1e10d821d0086 0x8643ee854f031d 0xcac0fe81651136 0xc1c0ea81e50fb6) (w 0xbd446e89c503f2 0x1d24333418f8822 0x4741e087cc83fb 0x18b40f287da8433)) (q (w 0x2714208818f060e 0x86446e81f905ea 0x154439b86d0831f 0x10c2d587dd025a) (w 0x88453685d503aa 0x18b42d38a63043a 0x8640c782b10fa6 0xbd446e89c503f2))) (q (q (w 0x1f1407081ab03fa 0x4a43468b1f0306 0x154408c41838fbe 0x1d0c3ee86650eda) (w 0x18b421689df0e92 0x1c143ed81d503ba 0x56208cc0e1139a 0xe8408c815987ea)) (q (w 0x126426684bb0992 0x1f6401487df0306 0x284094868d0822 0xc0c5134029801a) (w 0x1e5c296887b1646 0x1a443f085a7059e 0x286571806f0d1a 0x1e3427887570f09)))) (q (q (q (w 0x1f4c28e80a10fbe 0x118434687bf0fb2 0x109c014845d08c6 0x22014c00d088a) (w 0x1a4c3f040a181ea 0x1a543ef84f10307 0xf2c28d418f8d1a 0x199c08c848f114e)) (q (w 0x1b6c4e989d70cc2 0x1a4c3f085910c8a 0x117c292868d0822 0x1a543ef818f052a) (w 0x360068029088a 0x168c12e80630961 0x133443e40298eb2 0x213208cc7df05fa))) (q (q (w 0xd543ee85530b32 0x132c1b7418f8fa6 0x16dc19b856c83fb 0x13f428383a084bb) (w 0xcde28c860a860f 0x25e21b7c00d0fa1 0x2c9c398874b1096 0xcac23086310822)) (q (w 0xa942af44f18aa2 0x212c3fa870d085e 0x2b6c0b242a58c62 0x86c28cc39903aa) (w 0xbc0218a1f03ea 0x1dcc1c0837d10ce 0x127c27882a50e46 0xd542e78551095e)))))))) (q (q (q (q (q (q (q (w 0x1f4c3ee84610656 0x10442d3859d0bda 0x14b6346836f0c62 0x287c0fa8519043d) (w 0xdf4433802f0086 0xa9439187730702 0x10442a884f106aa 0xcac230836f0c62)) (q (w 0x1cec00c8008805f 0x2a845398285053a 0xb1c3df44f18402 0xf6c4e2800e8a33) (w 0x29cc532829b1002 0x153e3ee800f8402 0x173c257849f005e 0x104422287d308c2))) (q (q (w 0x18ec296868d0c62 0xba434d88850fc2 0x110428c402f86de 0xa943d487110f9a) (w 0x18ec442836f0822 0x1462152c5510fc2 0xdbc15283250e8a 0x72c03987c4854b)) (q (w 0x12be2208acb0f9a 0x22ec14d89c50031 0x1f741008a7b14e6 0x1efa152c7db054a) (w 0xa942afc463095e 0xba43ed852d005e 0x1f8431d888506de 0x1bc129402f8d36)))) (q (q (q (w 0x94e3e98525104e 0xdd2017c02f0fbd 0xa961c9839707a2 0x2752296c1730dbd) (w 0x2443f8b2303c2 0x162629680f301fe 0x1eac00788cf12e9 0x18d422284f50e22)) (q (w 0x14dc2c445918fa6 0x2c5a29bc1cb0a7e 0x1f3429b814b01e6 0x25043e281cb0b22) (w 0x18ec34684110fa6 0xdba0a5c4af0b46 0x52c28c4537858e 0xbe3ef802f06de))) (q (q (w 0x2c0c03182171171 0x67c39f414b826a 0xbe01789828a7f 0x16261f783fb0741) (w 0x157e230855f0fa5 0x34c075890b0f89 0x1f7c2af89828b23 0x219c3ee402f805e)) (q (w 0xde22afc1f50402 0x157c42287cd09ca 0xcac56e875d0ee6 0x10944f5459988be) (w 0x19ec33e86250122 0x77c004829d057a 0x1e5c39d82230aaa 0x16643e9806f0b4e))))) (q (q (q (q (w 0x1f6c3468329050a 0x1efc174869f0c62 0x1f641b787df058e 0x16a43e94091805e) (w 0x2b74021806f0e46 0x1df40f083250446 0x201419487dd050a 0x244212c5a308be)) (q (w 0x1a7c16382e90f7e 0xdbc31887df0fb2 0x2382017c02f0d1a 0x23e43f640918c06) (w 0x16a625384e311a2 0xc43cf87170d69 0x1044190801311a2 0x16a425382e90c62))) (q (q (w 0x21c22d4c2e90c62 0x1f8a2f6c63101d6 0x180e208832b1076 0x1f722d8c6410b61) (w 0x16740ea87db02ca 0x2714110821b0b46 0x2443f81ff0622 0x18c409a8ab701e6)) (q (w 0x1f343ec81cb0d5a 0x9b43be89048c17 0x5cc36583470a7a 0x53407981cb1662) (w 0x14d412185fa82e7 0x8544ea81730a66 0x34445882bd0296 0xa74079814d0272)))) (q (q (q (w 0x182c02c80690012 0x72c35687d3084e 0x25043e287cd0fb2 0x1f6420884af0fa6) (w 0x52e3ef86910c76 0x11241a883570c85 0x1eac24f884b119e 0x205409081230f52)) (q (w 0x52c3a6871109ea 0x18c420884af0fa6 0xdbc3ef82e9005e 0x1e1a0a5c6350fb2) (w 0x5943ed41738a16 0x1cec10d85a303aa 0x34c079800903fe 0x1f140e586ad026a))) (q (q (w 0x10443cb87dd0a7e 0x59619482850c62 0x85619587210abd 0x1df42fd8401068d) (w 0xd5410a87db0b72 0x29cc15f87dd042e 0x18c02c8009053a 0x109c14281650086)) (q (w 0xddc0b987cd0652 0x52c3f087df06de 0xdd20b2c02f0fb2 0xb3c3cb82159552) (w 0x45c03782850b4e 0x1f4c12982438eaa 0x1114213832902ca 0x1f641b7802f0542)))))) (q (q (q (q (q (w 0x52e3df814b0fc2 0x101c16788bd0e89 0x94e18a86b682cb 0x9b644285a90fc1) (w 0x1a542cc84250fb5 0x9b41b782e90c62 0x27aa1a8c7bf06de 0x242fd829d0d62)) (q (w 0x88c39d81df048a 0x10943cb82850aaa 0x169c03787df0652 0xdbc174802f0c62) (w 0x9b43e987df0d2a 0x1f7c3df814b06a2 0x10041d0414b86de 0x151c58484ff04db))) (q (q (w 0x14dc0a543518a9a 0xd5453287dc8297 0x1cf42288449069e 0x11740e2816486af) (w 0x117c3ec84630f7e 0xca2212c4610fa6 0x1f1403987e10486 0x111421381650396)) (q (w 0x1f343ef87d90542 0x1174017836f084a 0x1efc23087d308be 0x2c92017c14b08c6) (w 0x227c539414b86ba 0x1a743ec41658d5a 0x13443fb4243805e 0x18d419584110c06)))) (q (q (q (w 0x16743ee442589c6 0x1a5c3f0449f884a 0x12143e9849f095f 0xbc21384450a4a) (w 0x127e1b782430c62 0x3a268c4f10fb9 0x10943ee850b888a 0x149424287d30c62)) (q (w 0x127c2578427088a 0x1efc017836f0486 0x6ec1f5892c8487 0x17b43ee80c90fc6) (w 0x1a3420885a309e2 0x1efc34e87d909c6 0x1eb44b186388193 0x21443a88499094a))) (q (q (w 0x142c3ee83550fc6 0xb7c4d385b50b46 0x4c18582dd05ca 0x1a3431a87d30352) (w 0x10963ec841109c6 0x1a7424280c90f9a 0x12bc21384450fa6 0x127e34e802e8193)) (q (w 0xdbc01780c90fb5 0x2b7c00440c98486 0x6f458386ad01e6 0xf1c12d89da8487) (w 0x1b8c3d681870cea 0x1fb41d287530ea2 0x138c208872b0956 0x18d418581a9134e))))) (q (q (q (q (w 0x21fc48f8b2284b7 0x1ab41d2c0f30012 0xd321e3c243160e 0x27141c8815302f2) (w 0x2c8c11180090bde 0xcc20bcc5a700de 0x7d44a78963094a 0x7540f989510582)) (q (w 0xcc62a885570cda 0x253c42884a512c5 0x87c0bc81f5069e 0x1bc20884270662) (w 0x269c2d384e30aae 0x5e62a886350d1a 0x2b541cc86bf0a55 0x4c40bc800b0d5e))) (q (q (w 0x10441c387dd06b6 0x6a44d384e30c62 0xb7c16e86350616 0x96c1e381210246) (w 0x90c3e6801305ca 0x17b43e285a70d1a 0x19b42ab849f0fb2 0x109c222836f0542)) (q (w 0x4ec07f83a482f3 0x1114213824302f2 0x1f142ab806f0542 0x169c1b787d90bda) (w 0x20f20bcc49f0cda 0x13d4198c34f064a 0x15043e68395072e 0x120c2c88acb0882)))) (q (q (q (w 0x18d403786310822 0x27ac59b434d8b4a 0xd6e24c84c30852 0x19a400f861906b1) (w 0x1d74425835a870f 0x12642958907069e 0x6a400982dd070e 0x111421382430f9a)) (q (w 0x169403786310822 0x17b43e285b509c6 0xd34346835b8fb2 0xbc1b781790fb6) (w 0x1efc01780c9095e 0xd3c56c87dc8193 0x3220bcc44f164e 0x1f72064c36f058e))) (q (q (w 0xaac3988b0302ca 0x3ac3e281cb01a6 0x13d429687cc869b 0x133426d882d0fc2) (w 0xd3441443878396 0x1f1426681cb0a8e 0x324017836f01d6 0xd363ec84db0f7e)) (q (w 0x1f741d2c59d001d 0x1cf42288b27093f 0x11143e9832b085e 0x136c2ab83b70822) (w 0x226c30982ac876f 0x18c41db44af8c62 0x1f643df80c906de 0xe1c3e2434d869a))))))) (q (q (q (q (q (q (w 0xdbc1c3c0d301d6 0xede3ec87bf005e 0x13c625d84c90741 0x152c25d83d50741) (w 0x1f4c414896b0a8e 0x2254257450b8fb2 0x1abc19981d9085e 0x13cc09181210732)) (q (w 0x1f34173885b09da 0x73c0e287c50f6e 0x18c4208819b0396 0x86c55e89c489e7) (w 0x1f1417384af03aa 0xf940218549099a 0x1c9c2af837d0702 0x1cf43a186b9115a))) (q (q (w 0x1f4c195842f0e8e 0x136c31884111596 0x1efc3ec8387088e 0x28bc25d83a0888f) (w 0x1f4c414896b0a8e 0xe1c27984468a5b 0xbc1b787d9069a 0x1f821a6c7bf0192)) (q (w 0x1f3401784e31382 0x111e26d80c909ca 0x1fdc3ee434d869a 0x29620b2c04302ca) (w 0x1cc42b087dd0b56 0x3ac3e286310556 0xcac3f6874b0fea 0x324442813f0fa6)))) (q (q (q (w 0x72c01784cd01a6 0x1f641b780eb0f8a 0xa460e582908557 0x34c07587c50556) (w 0xd343df802f06de 0x1d143e942ab8fb2 0x10bc279c3250656 0x22143f6874b1096)) (q (w 0x14ce1b786310822 0x142c2be898d1631 0x67c1828afb0c8a 0x1b5c3e68b0b0f8a) (w 0x14cc01780c91222 0x1efc1a687d90556 0x1fb42e88b188a17 0x216c3d386e1119e))) (q (q (w 0x8bc28581cf0f6e 0xc1445382e7033e 0x2c2c57d89110f8a 0x3241b786310822) (w 0x14cc01786d70f9a 0x1f643df834d0556 0x1f4c414896a8a17 0x8c453945378fb2)) (q (w 0x181458c88430b56 0x10bc39e84510fda 0x2aca29ec4110656 0x1fb40ea8b190b3e) (w 0x1cf435c8451095e 0x18c4208842f0e8e 0x167c08b83748a7f 0xc941cb838f0eaa))))) (q (q (q (q (w 0x72c3e282e70a7e 0x20a429b806f07f6 0xe84264853d0fa6 0x109c285850709fa) (w 0xdbc31882a1088a 0xaac29980c9005e 0xaae3df834d0fb2 0x221458181650269)) (q (w 0x72c069834d0822 0x1f4c19580eb0f8a 0xdbc3df87d90b22 0x34c07587c50522) (w 0x1f643df802f06de 0xcac1ab842e82cb 0x22a2148c8850822 0x1044217873d08a2))) (q (q (w 0x297c442836f0c62 0xdbc31882910fa6 0x28bc27f83a086af 0xd341ab87be871f) (w 0xe821abc1650fb2 0x203428384fd0b86 0xca426681cb105a 0x13244e783a087f7)) (q (w 0xb04572850b8976 0x10bc39e88ad0abe 0x104456587d30656 0x89c32281650c62) (w 0x3243df836f0652 0x14ce3ec8357005e 0xe840a383bf0731 0x126425d84c902ce)))) (q (q (q (w 0x14f657282c08733 0x52c0a384a102cd 0x80458c87dd0892 0x76435783990a7a) (w 0x1ae436e8451095e 0x104421787470e7a 0x324017836f0c62 0x73c3db885b09e6)) (q (w 0x1f14173819f0a66 0x89c091812107f6 0x104436b83290f9a 0x1efc064836f0c62) (w 0x59415587d9069a 0x59601783570c8a 0x19ac0ecc5bd0459 0x4c172825a8557))) (q (q (w 0xd5e2d383c684b7 0x6f43e682a90025 0x2c1c3f085ed0f8a 0x1114213839981a6) (w 0x12861b78525078f 0x12142ab82a106ad 0x3cc0048059027a 0x17b43e286ad160e)) (q (w 0x1114292836f0fc2 0x89c18f4357884e 0x18743248023057a 0xb744d584990cce) (w 0x6f43e680130616 0x1f1425083570336 0x18c43f085ed0d26 0xd5e064802f06de)))))) (q (q (q (w 0x1f1419482ff13a1 0x324017836f01d6 0x257c366448586ae 0x12642e381f5085a) (w 0x169c12088c30442 0x1f7430187d300de 0x16f414285f31632 0xdbc31884110652)) (q (w 0x12141ab80c9005e 0x5963df834d02ca 0x10b419284990e1d 0x9063a5884b085e) (w 0x5e6208888502f2 0x25a41d085dd0fb9 0x2b9424c84bb0992 0xca457d8911044e))) (q (q (w 0x2b2c3e981790c8a 0x1e40a5417989b6 0x1f740b4844f00ea 0x1b7406584511632) (w 0xe843a3873d0bba 0x126425d84c9085a 0x2bec488822715ca 0x13b43f086450652)) (q (w 0x1edc3e682e709ea 0x72c0e781c50f8a 0x18c420881790336 0x1f6c3df80c906de) (w 0xedc26d802f02ca 0x758fb2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1106912743459221716996),(6,6678482520200327110708),(7,1044962121505898665),(9,572010483016966175),(10,515044718053547161499015979150),(12,1044931881915957381),(13,118760477499525),(15,76473265944723369867157661),(17,139105066647721),(20,1139536611954204825),(21,1376309),(23,1135000021809946709),(25,124824173590529663033212935),(40,21762140573662811898560516),(41,1843241),(47,99517413433477),(48,62871559003799304453374097),(53,70125630574459423940616337),(57,4686035992510107738141),(58,3427984743563028609233971161792534),(66,4462669916623847844076646281920645),(72,21270183528423902203044975291021099040),(80,815235655193903236),(86,67102983767833649421090950),(90,130857454854310),(98,2140029502323630850052),(100,9482387619404246081621),(102,314474553264177512983009214495),(106,1823973793681547270),(108,222853690697250034379311685678),(111,1153060607123431581),(112,85772108210197),(113,71282447736861470996277413896626839573),(115,959350843269857414),(119,215417284015135404566960578564),(134,8117540287063193264261),(139,954862087519248519),(140,8301940156211544694908),(143,126035017979635242799374362),(146,103915929854108),(147,2140029502325107515398),(149,1139534412930850964),(151,1031423832416747653),(153,21270224085809726688531402263026204692),(159,8301940149613870915732),(164,21270000932260551491008913864999043092),(165,31133160660864922755940356),(170,986386185466314899),(172,633901772974235568542737408169),(178,51080953256397360933281816),(182,628944875140655635248625090734),(185,140754602959007),(190,122060287959187),(193,17046708321),(199,567040618440602569240857993287),(209,21270041497080061025804663764105240598),(211,871548476862227118710610714641),(214,2596462901099820161414716639649817),(224,5132006767426904622491227143733372),(236,139104127238318),(237,59156568563266547544185103954687098884),(247,70126147096801536703266948),(253,1044931332159897735),(254,123709890871453),(262,487338849888236706186831970438570788069413),(266,5192928278081047176273927941259398),(268,76471531775129604635959319),(274,216057927548972),(280,1153060608667254963),(282,116554205831193),(284,1148544913740734662),(288,56995843242603679995476577679877750804),(289,574471885970476186375071965337),(296,17114218526),(297,9408839379524223492253),(298,108203214755541699262930991),(301,2596462895357090445326703292309526),(302,1044961021390299300),(310,123709689569486),(313,222105241526313),(315,127558852821167),(325,12581251484149852373052),(327,871548476862200095464049188896),(328,42206416880626714056535264871691395092),(329,2324523968508660645906),(337,67103352950438944727679108),(338,574473699433001609407595872390),(341,9445872497403912208558),(344,815244449608925256),(358,255046176864330880180107681814),(359,1013420430365892761),(368,14020102025498824769595),(385,1148555905836744852),(387,140202833862860),(390,115457138711701986000461855),(398,1148522920823586975),(400,4686035998007800537158),(404,17114169513),(406,27203967239142594794635270),(408,33068542322030613306058537814301753364),(410,7969952819276588228756),(411,140202699489439),(418,8560320698775009263749),(424,9445746396616224669855),(428,9335097462319832473769),(429,2821356003484684471814758653689517204054908981),(432,8781695141208057831625),(439,761165517469425716),(444,106390084249006641569767455),(445,990909029500002437),(450,21269757543345609902387198359876403208),(451,5132006753824312048676795996086293),(454,8560262142083443769477),(455,633893310419688770197077098655),(460,2832499568775299476390751428704823838507442197),(466,127007955943593),(469,8117526774614708363397),(470,86321931657350),(477,4259616578595242576905648076708778081968816159),(480,1139514621721649311),(482,720662262310830213),(483,42207532544392275208994345731347619861),(485,77075957791451526288629917),(486,106390194929469984315351057),(487,124825649582289029129879566),(502,1843368),(505,108312298430598),(509,77380661434348271178064025),(524,12618036865012607426579),(530,2865990161820204197733897085084664053937643551),(533,12544200349672429617172),(536,122060287959206),(537,21270000932260853722454807573319385108),(539,70126147164367078200475797),(540,140204712976574),(544,1013420428419653785),(547,51080953238386810781622357),(549,13023824702788266934294),(552,3383639),(568,123709958054101),(579,9335065932173363380383),(591,117661167329382),(597,2596440612436530886939045869641750),(600,761192459464155268),(603,707149264137011332),(616,1044928032954064998),(622,224854221955118),(624,871548476862213607912533917727),(631,29319882602901320837275694),(632,139103322218702),(636,38084668604606074516504606),(645,1153061709319774429),(652,1245237),(653,633902378470176560832933511326),(654,1013402835562471496),(656,14020097521897922011165),(662,5192923324204974459304571400945688),(667,77380587431163455198527512),(669,3547457),(679,1044952774717284454),(685,945824880326280696911385862223),(686,1013432526336262303),(689,8376927351593283010995480424947750),(690,1153061709118447775),(696,972895731106242695),(698,1035941177416278183),(699,972894627769155717),(701,871548477895258300936702566432),(705,1148536116774953113),(708,123709689569481),(709,1040455769877504071),(728,4021840609816753848364),(729,59485346393230877836646678015892307972),(738,77380550686333686760472748),(743,174245343525695836867151463478174633500732),(758,38386973837479377619034141),(772,1035941177416278159),(779,129359564235807841105625138),(791,5679649146097436139124084848115732),(809,314474552895283167754157989920),(813,63140865368410444705342629295335899156),(823,9445872502353056833712),(826,14093889002892771967038),(827,13023977846617617973310),(832,1482927),(837,1148555359906676895),(848,213856219611140),(849,1482815),(850,3925105400617262915180220215613983744244154400),(851,218254266122244),(852,765085634516693075998571724820),(853,222652312633348),(857,1032480683002335215376782622780),(860,3547445),(861,124826092160020613624643610),(862,102762273731957281459183645),(865,3318031),(866,881448370657337257603008897060),(867,213861052039244),(869,8191070527389791625358),(873,3547417),(874,122060220833945),(876,77077507516114300250087581),(878,3547421),(881,3547423),(883,3252517),(885,1139536614974103716),(887,1148548761964495038),(888,140203236532383),(889,217707194990636),(890,725163659088871452),(891,1044962122311188615),(893,1148544912062988454),(895,222657145061452),(897,1139536613296603300),(898,12617949348),(899,9445795942808659026119),(900,8458230324885248585012813404741700),(902,126035018231867610875183154),(903,9445872502353862099113),(904,1720444885033213983),(908,815237302916988956),(909,69218973103236599478821000),(910,14130782455302707347488),(911,9445872496856035664072),(912,108504929629537204097810440),(914,3449161),(915,3481929),(916,3514697),(918,4422080338314117699579800034803847),(919,217709342736460),(921,1040455222470844551),(922,8449581680390435315848),(924,3320778767723590647824),(925,1044931881915850887),(927,2535556242401824443232662807896093),(928,6494006103054195196039),(930,1013420430231675033),(932,139105066721452),(936,3514711),(938,1013420428419604628),(939,9335083936124767641753),(944,3514721),(945,102762421323925919114084425),(947,17114218668),(948,1032474637598514425730978979908),(949,3449189),(950,3481957),(951,8301940149614139351175),(952,77380661326261882268811439),(954,1245225),(955,3481959),(959,8302007721203017785480),(960,4021840617514677665836),(961,140199276650655),(962,2832539043856275085585767484291417324775481476),(963,140754602934431),(964,959366238378991749),(965,140754602934444),(966,99517144965253),(967,1153061707238989983),(968,9445746397716005191887),(969,9335065929974743187604),(970,1148541614803321039),(973,17114243220),(974,9408979012007419617439),(978,3137889),(995,1153061709319413908),(996,815247201072816281),(1010,9335178530960542507061),(1011,1556661),(1012,846776247090651269),(1013,115457138711705835902058558),(1015,6383316631413488566420),(1016,14093889002891698135102),(1017,110511187443849),(1018,3416421),(1020,3416445),(1021,115154907121677145612091424),(1022,16040476847),(1023,17047134356),(1025,140203236540585),(1027,1153061707440578750),(1028,1130524467246309524),(1029,77380587570808037050065044),(1032,99516071190662),(1033,3383679),(1034,38388006981251043833643039),(1035,56826191963905616159858828),(1036,123709488226505),(1037,7969952822025367494789),(1038,119858781192347),(1039,1013428674085724296),(1040,108203214782563847118823494),(1041,119307279958088),(1042,119302649348120),(1044,119303454654488),(1045,8302025742199402438809),(1047,1482900),(1048,1153061709319807196),(1049,68010194893611054185111712),(1050,1148557008301686972),(1051,2576116112871395935128463233064989),(1052,2596462899286431431994423353262112),(1053,103669669072943054303297556),(1055,123705863905310),(1056,21269757543345609902355670411289698312),(1058,17114120351),(1059,549711271537550549223010877575),(1060,17114218655),(1061,3416405),(1062,70126147164364328548991125),(1063,8707894651363880632489),(1064,21270041497080665636292930020198367264),(1065,1044962122311188649),(1066,1040450275608510665),(1067,3449173),(1068,2793757),(1070,846776247426293908),(1071,8117540287063797637321),(1072,1153061709319864508),(1073,999917878962102407),(1074,9408812373322373521543),(1075,13208332683068834390054),(1076,9445746396615218036889),(1077,84122639433780),(1078,1153060608197492924),(1079,3320765255823988736044),(1080,314471832406320128971765948436),(1081,103366241001619),(1082,117110606307475),(1083,968384434159108228),(1084,9408699764637844086932),(1086,9335065932172960956585),(1087,12752068743),(1088,891805644482478215),(1090,17046626391),(1091,9335025395928627650708),(1092,88521223381022),(1093,12617949332),(1095,105015844151461),(1096,1153060607593390268),(1097,1153060606586618013),(1099,119307279974472),(1102,3514709),(1104,114852675792886373586534453),(1105,139100368904340),(1106,12752117929),(1107,17114325164),(1109,1013428677844189343),(1110,3383655),(1111,107900983300638041969311782),(1112,1728678),(1113,9335052421375286984858),(1114,77380587521269540660576461),(1116,11141169284),(1119,1044930232648499336),(1120,9445872504002324045993),(1122,3121509),(1123,314474553264218049226603929629),(1125,8560320698775009566884),(1126,86871619936289),(1127,3449175),(1128,14020097521899197399100),(1130,21269757543345609902387198360010915872),(1131,21269757543346214365297005674597974024),(1132,1153061709319880926),(1134,139100905971886),(1135,905303798645293096),(1136,21270183535851542438757256940415844384),(1137,21270183535851542438748247541600976928),(1138,12148048020),(1139,103367843486943064869191750),(1140,99517749108884),(1141,1139531116677685405),(1142,62871706505693199774892168),(1143,139100905914525),(1144,21270224100671354205007912149505785888),(1145,6567833611745679736967),(1146,109957136179225),(1147,137454121795771),(1149,139100368904339),(1150,1040457421158686884),(1151,139100368904325),(1152,21270183520993844115684454984462073888),(1153,1044961022799618244),(1155,2596462895357238023783994054197280),(1156,140204578291884),(1158,63145226135999178799854289615189409812),(1159,21270183535851542254262790756862754836),(1160,1153061709319749822),(1161,103915996954781),(1162,114852675792886372512718908),(1163,21270000932259644685932203904264806420),(1164,103366241173637),(1165,12752109740),(1168,19275672138467955724088101795205906440),(1169,841834289141892124979080306756),(1170,17114243231),(1171,1153061709319880894),(1172,12618144956902162473030),(1173,62870636653085369849487502),(1175,2596388618048038957796489825615894),(1176,7674624745369370738828),(1177,137454121820307),(1178,117108659953811),(1179,102762421323924269040902169),(1180,972864941223780500),(1181,1148557009240957109),(1183,1148541614534877394),(1184,316950433490317721422740758557),(1185,113260906135695),(1186,103367843513964111937658905),(1187,1482918),(1188,17114243244),(1189,102763306749625409193877524),(1192,139650795937950),(1193,2596457943597154669238087837810717),(1194,118761685827731),(1195,7221379649562506678158902086107156),(1196,2393611563733162676467502080507924),(1197,107598678058758090038738980),(1199,2941269),(1200,13356122247),(1201,38387490413869084560539692),(1202,11745411231),(1203,8560302678878136598664),(1204,287233222348656069942127542292),(1206,69521536635570077950345353),(1207,703177750965524787600768081940),(1208,9445746397715736682656),(1209,9445746394417134690464),(1211,118757994471557),(1213,127005539819679),(1214,968373436022988947),(1215,846786653983331405525146026057),(1216,109413353537668),(1218,1153060609606852796),(1219,38388006850629059836379167),(1220,7969952822025031950489),(1221,124807187701924),(1223,124806717800596),(1224,9445881522749269835967),(1225,11946500231),(1226,15503605895),(1227,8191210148874247463057),(1228,62870636594538024132477063),(1229,14093889002893577216031),(1230,1144019321397559454),(1231,115457138711705835902189630),(1232,968373436358566035),(1233,940873120095352198416231268381),(1234,9445881522749269852380),(1235,2596462901704283057712883156107296),(1237,174245675710953281637096638110207630901268),(1238,1148540514956067020),(1239,1153060607593251003),(1240,887303695062114436),(1241,9335025395928628043977),(1242,122609976574111),(1243,4575283472122610548780),(1244,871548477895258297638033424416),(1245,972895730905170079),(1246,1153061709319692447),(1247,140204713033950),(1248,1153061709319749791),(1249,107598678076773038438522948),(1250,12483698857),(1251,8781695141208057897161),(1252,108312969494662),(1253,140204712886460),(1254,125906699329705),(1255,1153061709319774415),(1256,1153061709319471277),(1258,12819202207),(1259,140204712566957),(1260,4219251282054889266484086431613062),(1262,972895731106521223),(1263,15503630505),(1264,139103053660317),(1265,9335115471767049961629),(1266,972895730703843487),(1267,139105066926284),(1268,8523368657784785150088),(1269,14631444681),(1271,1153060608197230779),(1272,9445872513896452366510),(1273,21270224108098389977810386484313161760),(1274,1824027674583752780),(1275,21270183488804078437557643516723036198),(1276,871548477895258300936567914521),(1277,981902929958609095),(1278,70125667467949770584162437),(1279,1040453574210543817),(1280,8560262138234951311495),(1281,7969952822025031950483),(1283,21270000932261458332952081026183856148),(1284,9335065933273747808416),(1285,21270224108098994920349051613742800928),(1286,115457138711705835902189662),(1287,9408974512256620175567),(1288,1153061709319676109),(1289,140204712517791),(1290,959366238379032733),(1291,53198639737299335484866695),(1292,102763306749625409193877529),(1293,1067478469435760772),(1298,871548476862200092715202641951),(1300,1153061709319733421),(1301,1148538315999994054),(1302,139100368904345),(1305,1040449724912705683),(1306,1139548160517742812),(1307,1139548160047980764),(1308,9335065929974743072916),(1309,1153060609606852828),(1310,15790989457674050715710),(1311,972885831676231813),(1312,21270041497080665636292930020198055958),(1313,174244180065786698759267905817051402936352),(1314,6678405983748827086872),(1315,1153060607593250989),(1316,118761685827750),(1317,905307647540011140),(1318,1035950523265114246),(1319,12148088967),(1320,1427417853497886287820331148575534319357132822),(1321,1044961022799421613),(1322,106390194929467785225043999),(1323,19608344260406572436277187413438677014),(1325,115457138711705834291388478),(1326,118761685950662),(1328,13208620914545437368393),(1329,9445804946159153053865),(1331,255046176716743414041964478484),(1332,1035925232349929606),(1333,9445872506202488479932),(1334,9445795942809799827632),(1335,1031423832416821381),(1336,102762421346446116274118676),(1338,990910679573217413),(1339,871548476862218111511825719321),(1340,12987079838376353505309),(1341,127007083511977),(1342,9445746397716005183689),(1343,9408852909568585629841),(1345,14315015698960621871108),(1346,1013420427815624839),(1347,1031441426146336915),(1348,70126220946839223790018693),(1349,118761685926095),(1350,761195758468890769),(1351,972894631594926228),(1352,106390084249006641838227487),(1353,1139528917520589001),(1354,9335025395928627650713),(1355,1139528917520195737),(1356,1153060607593439420),(1357,8449599694788474871961),(1358,77380661308244735987212496),(1359,9445804952206936891567),(1360,11544084639),(1361,9408852908469007302810),(1362,122060489294039),(1363,7563957791726800871560),(1365,1153051262549876912),(1366,9445795942808591663279),(1367,871548476862218111512295505951),(1368,1360019),(1370,972888031169290375),(1371,46246430547039911959314453),(1372,87971198992405),(1373,140204712960220),(1375,8458066897759923964227587458506773),(1376,8228220739408004063368),(1377,9335065929974743187652),(1378,1148557009039925461),(1379,118761685328007),(1380,972888031169290280),(1381,1013420428419661977),(1382,8191138089630942093469),(1383,125906229469332),(1385,127007083274372),(1386,1837521980522930254),(1387,7261830582517546880698291272876038),(1390,8458081755156015568616188358983740),(1392,1153061709319880876),(1394,9445872513898734149806),(1395,1013431976379072665),(1396,255046176938117856474140295190),(1397,2596457951153752739106110197465117),(1398,1031423832416788613),(1399,1148541614467629209),(1400,881448370657337264749968695332),(1401,972895727750684807),(1402,1153061709319610556),(1403,116010624778388),(1404,9335097462319832539309),(1405,1148557009174143198),(1406,75564874335441879278198931),(1410,8449599694789079015572),(1412,9445746396616225054880),(1413,9408979012007553638553),(1414,9445746396616023679136),(1415,9445872504003465158832),(1416,1040449725517078681),(1417,1153061709319487663),(1418,1126026365982359730),(1419,1013428674085724308),(1420,15436013655),(1421,886400735498763035597200875593),(1422,1148557008368713906),(1423,1153060607593193645),(1424,9445746397716005167305),(1425,1044928033289609351),(1427,103366958002694580072947734),(1428,122060489285830),(1429,972877036053012627),(1430,564567156693471053444235296900),(1431,1148541614467727558),(1434,119311306506264),(1437,38388006855147505152417817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749056,get4 s2749056 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749056 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c51b840113cd 0x65a065c7db0a92 0x23042f889d507c2 0xe842d185b507ea) (w 0x32c25d84c902f3 0x1f6c3f084f50f9a 0x216421640cb89b6 0x67c0bf849902ce)) (q (w 0x1f143e68ae505ce 0x2c2c0b98911044e 0x136c31886450652 0x32c27a883e844f) (w 0x10441c382270fc2 0x1efc0e2852c8197 0x32c03a42278fb2 0x5943df80c906de))) (q (q (w 0x1baa03ac7d9005e 0x8a065ca370c32 0x16d451a80cb03c2 0x11241aa87d2869b) (w 0x174c22882cf0fba 0x10b42f8873d07b6 0x1f141d080eb07ea 0x126426684bb0992)) (q (w 0x18d42d185b5069a 0x1c6a1abc6310822 0xd543e9882900de 0xf6c58c87dd0892) (w 0x114457d83d50bba 0x10b41d0873d0a0e 0x3ac24c84bb0992 0xfec2e087c50cc6)))) (q (q (q (w 0xd5c3f086450652 0x1f643df86310822 0x89c29b838e86af 0x1efc0e287d31052) (w 0x1d41ab42278fb2 0x5943ed80c906de 0xd5e2238075805e 0xe1e22285a30485)) (q (w 0x21b424c83990265 0x6a4009830b05ba 0x1a4c3e283870f9a 0x1114213866d0bda) (w 0x324017836f0c62 0x1d429281650fb6 0x188437541338f7e 0xe1e3c1884903c2))) (q (q (w 0x146a1c7c2ff0651 0x199c2e084c3114e 0xe1c322838f10c2 0xca64608328871f) (w 0x14a42d1839987ca 0x1af4254884b0eba 0x1f340d4838f0f8a 0x111409987e1070e)) (q (w 0x324017836f0822 0x1d429281650fb6 0x2714556402f86ae 0x2aaa03ac2f711de) (w 0x16d403a89ef138a 0x135426183a10b46 0xdbc163802e80eb 0x32644e86bc805f))))) (q (q (q (q (w 0x191434283df1221 0x23bc4538b128267 0x82415f416585fe 0xbfe31b8b1a85ef) (w 0xe82053c0a70459 0x12a43e24357891e 0xe3e03283c4870f 0xede19f81ed0ad5)) (q (w 0x804110806f001d 0x1d741cc8528801f 0x79c47e43999096 0x15b43ed43d5867e) (w 0xfee1f687d887c3 0x153a223c4070cdd 0x16341bb84450b1e 0xb4c16882ba890b))) (q (q (w 0xd640114487938a 0x9dc15540238c32 0xaae33386190c92 0x17c21b0c5d306c1) (w 0xd5c343448f8bb6 0x16ec57088a70bae 0x191443086670b7a 0xcdc4e043578d2e)) (q (w 0x12be0d587c28943 0xc72276c50b1061 0xac3e84315862a 0x5c61258170863b) (w 0x92e1f785090a85 0xc02279c63712fd 0x170c335450b85a2 0x246a294c8ef045a)))) (q (q (q (w 0x12540b0452d93aa 0x7600e89b082c3 0x2bb224ac50d1651 0x168412e4533852a) (w 0x14de34c89ce84bb 0x111a29ec69d161d 0x166c1b044478d3a 0x14fe319855a86c3)) (q (w 0x22821e5c9130795 0x47407745418c56 0xb3623082cc81df 0x2b720b2c69702c9) (w 0x18dc2b145478c52 0x156e22f88708a9f 0x282a2afc007108d 0x18dc52b45618d1e))) (q (q (w 0x52620b81488ac7 0x68a0acc69d02b1 0x163c10641a388ce 0x105e2418784841b) (w 0x5222afc39f0abd 0x4740d1414988be 0x19ac32481d88347 0x15b20ecc8ef0cce)) (q (w 0xc2451e456b868e 0x1a4c49482250ea2 0xd3c3bd85c709c6 0x214c2ca85850fc2) (w 0x82c2b782011006 0x13fc2ae42258b1a 0x157628c87d089ff 0x240ea8063117d)))))) (q (q (q (q (q (w 0x21fc146829d055a 0xc6c3c188490d72 0x1af417387e10e8e 0x1f6412187c50bda) (w 0x18c42088445084e 0xc74017858d0fa2 0x163c26842438aba 0x13fc0bc44d18b1a)) (q (w 0x28dc34e84bb0992 0x1f4c26887db0046 0x157412181c50882 0x8e18e802f0b1a) (w 0x1d655d869700e9 0x29ec112857f0169 0x5e63e9858d0402 0x10bc47383330295))) (q (q (w 0x1ea43d5884b119e 0x5e43ee89630cea 0xbc12d81210522 0xb7c17281490616) (w 0x6a450384a50026 0x1f8434984f50822 0x1f343e887d90c62 0x1d120a4c31d0046)) (q (w 0x5e620882cf0662 0x18c40a482910fa6 0x221418e855d0fa2 0x8c3e687e109ea) (w 0x21b41ad84248293 0x4c4d582dd0932 0x18c43ec81a90d26 0xc742ae830b09ea)))) (q (q (q (w 0x1f343f081490fb6 0x13ca112c7d10046 0x1f4c1d287dd0482 0x1044222869d02f2) (w 0x157427a88850c62 0x1f840a487db063a 0x8943e880230f9a 0x8960b283568293)) (q (w 0x1f1425483990d79 0x16343e88411044a 0x1f640d484e5005e 0x1a5c18e80230f9a) (w 0x163c24f40238292 0x101c19442418fa6 0x1f6c12082438d32 0x8c34c858d09da))) (q (q (w 0x111418e802f0292 0x204c35186728047 0x156c53c85ff0eb6 0x22140118a2d0f8a) (w 0x5263f0869309c6 0x7c11085eb03b1 0x240ee81ff03f6 0x1fa4439870511be)) (q (w 0x281c3e2849905fa 0xddc158862d0ab6 0x1a4c27184110c9e 0x1f3c017858d0046) (w 0x7663168290803f 0x63c17e8387120d 0x1f6c0f28acf139a 0x104421387d303b2))))) (q (q (q (q (w 0x6e43f0869309c6 0x7c01181490f7e 0x1efc3ba81b90f9e 0x7e3f087d90292) (w 0x7a0a4c64f0381 0x2bf408a418f87da 0x2294445891913e2 0xa5410c81158e92)) (q (w 0x18bc46e41c18f7e 0x12643a9887d0da6 0x8c2088959089a 0x27543e641d98b4e) (w 0x23040ec811d0382 0x193c0c785a70232 0x1a744428023084e 0x1efc316801f080e))) (q (q (w 0x1f340a487c48233 0x7063df81a10356 0x23044ea83c10229 0x1f340a4818f0b4e) (w 0x11140e0811909ea 0x8c14a87e1084e 0x45600f84070d3a 0xfb208cc05b0729)) (q (w 0x89c3e684f502f2 0x1f8431681150252 0xddc34e8525110a 0x186457c4115803e) (w 0x23744f78985045a 0x16d42d085f104c2 0x101c08a87db088e 0x45600f869d0046)))) (q (q (q (w 0x5262c789df0fb9 0x7c1f68023005e 0x13c208ac1150fa6 0x7944e680cb02b2) (w 0x8c08a87db031e 0x265c566401f803e 0x2ad405040cb93aa 0x120c0e28b1712ee)) (q (w 0x21740fd80088143 0x45617e87e910e6 0x1a5c1ab893b15c1 0x7c011815993ae) (w 0x8e0a88194803f 0x54600f845f07f5 0x89c3a2801b082d 0x1f6422e8427088a))) (q (q (w 0x11843e9815108be 0x155c00f84630f7e 0x7c22f87d90d3a 0x117c56587d882f3) (w 0x1efc23087d302a2 0x2b4a0c7c01f08c6 0x1c1c1ba41c187aa 0x16943bf84070b6a)) (q (w 0x1d5408b81c10d3a 0x5e43ed818f0396 0x1f6422e8427088a 0x1f4c0a8806f08be) (w 0x7c23187bf08c2 0x14743c6841682f3 0x109c22281790eae 0x117c3ec84630f7e))))))) (q (q (q (q (q (q (w 0x54400f84610fa6 0x5442d3824282f3 0x1f6423081790fa6 0x1ee200fc01f08be) (w 0x1f3a0a8c1b30372 0x9cc19141798eea 0x1aac185830d031f 0x14ec40980310002)) (q (w 0x1d943ad89071482 0x29e40d984a905ba 0x1f1415980e901b6 0x34c2088a2d052a) (w 0x117c34984e3003e 0x22140bc831d0252 0x63ec87cf0fc2 0xfb400081590639))) (q (q (w 0x13c427f89708003 0x7060e283510992 0x7c07582250f89 0x3941e387be83b3) (w 0x40ec81fb8fb2 0x1f1a0ecc01f0fa2 0x228c07042258d2e 0x882113c01f01a6)) (q (w 0xbd446e89c503f2 0x89c120c06f1116 0xbc2c6801f01a6 0x7660ec87d30002) (w 0x7ec03a84850fb5 0xbc00f80eb0f8a 0x12c203ac1d90002 0xbf408a88fb0fd2)))) (q (q (q (w 0x45441b87c4822b 0x104411380290fb6 0xbc2c6801f01a6 0x1f440ec87d90002) (w 0x8943f0411580ea 0x34c03a87d1022a 0xd343ed4075803e 0x13341d287dd0b1e)) (q (w 0x11140e5813f0fa6 0x1d407587c5005e 0x3943df80d30002 0x4aa072c7d1003e) (w 0x39403a801f01a6 0x45612087d280eb 0xbc069858d0292 0x38400080290fb6))) (q (q (w 0xa6072801f00ea 0x1f44006858d0229 0x4fc0e587c501d6 0x11843df87d90fa6) (w 0x4014846308be 0xaf2000c01f01a6 0xda4004400d8c42 0x23744d7822c803f)) (q (w 0x3ec20f88868053 0x1d636186ec805f 0x7ca072c81d0321 0x6610e8019048a) (w 0x3ee25f84cf0741 0xe8208ac25f0459 0x4ae30d86471366 0x29d41cb841d0b11))))) (q (q (q (q (w 0xd1209fc33d00ce 0xd220a4c55303ce 0xd041d041918762 0x79e0b2889283b3) (w 0x3c635086c901e1 0x1fc433a858b0891 0x89604d80ba83f7 0x8041558487001d)) (q (w 0x3e34e84c70b3a 0x1534584871f04d9 0x1a7423f84c710d2 0x111400783ec844f) (w 0x2b0a007c7d90aba 0x3c3ea42418692 0x5643e8400f8002 0x90e24b83a082b3))) (q (q (w 0x175c46c83d30bed 0x2b942de823d01f6 0x96e1ab8645114e 0xb4c58e425f8632) (w 0x2aec5148555045a 0x96c28d84bf083a 0xa842228165024a 0x96c12f843884b7)) (q (w 0x244212dc52506ae 0x128212fc64515ca 0x1a340c1825b1422 0xe4396425b82b2) (w 0x96e12d818284c3 0xf4c2de823d0bed 0x1c3c32381d88523 0xa4446c42ab9476)))) (q (q (q (w 0x1f62148c5d715c2 0xac61f6825b84b6 0x2ae05585090331 0xa0402b809d0179) (w 0x744d984ff03a2 0x2c8420384c70876 0x76263847d161a 0xd644e28aad0459)) (q (w 0x168c2da86190c92 0x276200854280af 0x56c00280fd1659 0x66620e8aa302b7) (w 0x10f407b876f0011 0xdec29181f3083a 0x17da140c47d038a 0x1e241a442d38ffa))) (q (q (w 0x20ac0848a390c46 0xdca17ac4c708fe 0x9a4130c3e304c2 0x1e743448a0903a2) (w 0xfd41cf839b0a0e 0x9a658f80290bb6 0x90217ec8ef03a1 0x1522120c4c714ea)) (q (w 0xc040b580190bce 0x37c0cc401985aa 0x1e3c34482630032 0x97c16a827f0bb2) (w 0xe8420e84fd1546 0x284456288351452 0x2741d04019898e 0x11fc0e0871f0a46)))))) (q (q (q (q (q (w 0x642ae809d898e 0x354096416b888a 0x7dc3db86ed0096 0x61c047802d002a) (w 0x2ba43a986d30dc6 0x82c2ce87dd128a 0x47418587c50356 0x23e1aa8562802b)) (q (w 0x17543ee85510b1e 0x14d400a85f90b8e 0x4741ce871f0a72 0x1f4c3ed87cd0a46) (w 0x2743df88f50fc2 0x93c06f84450032 0x5ac58f802904fe 0xac4346825b098e))) (q (q (w 0x8642b140d589b6 0x171c3ee855106aa 0x29ac2fb858d0b3a 0x13fc2dd84010a7a) (w 0x1f4c3ed84db01aa 0x6404e87bf11ea 0x2c7c014827f088a 0x1a3412d84c702d6)) (q (w 0x56c24b40d58562 0x56e1d08647083a 0x171c3ee8551011d 0x14f42fb858d0b3a) (w 0x4740ad85bb0802 0x1f4c3ed87cd09ea 0x9fc11580df11ea 0x23e2638b1f0052)))) (q (q (q (w 0x6240c581f904dd 0x191c1e0866682b7 0xeac0454189898e 0x1ca41c08325077a) (w 0xd5417f804b0ef2 0x71c3ee87b70aa2 0x16342ce861b0b8e 0x14f451a85f70a92)) (q (w 0x6241d085bb0802 0xa413f80d5011e 0x23d40b580df163e 0x643f0809d0f7e) (w 0x131c34684450fa6 0x66158825b0fb6 0x1c144806d13b1 0xa04092811303a2))) (q (q (w 0x22025c16f080e 0xa441580fd003a 0x10f40b7808d0096 0xe8427f841d09fa) (w 0x4fc4608a350b76 0x21f42d38b210256 0x6423e8407161a 0x96c263868d088a)) (q (w 0x142c15e40198562 0x188c51a86670b7a 0x89c0e582410c36 0xe6c28c84c708fe) (w 0x96c00c868d0fa2 0x26403a8ad6803b 0x1ddc0588187005a 0x1d4c3a781d10dc6))))) (q (q (q (q (w 0x4744a2801515d2 0x136c28487cd0616 0xfd41df839b0416 0x16343df87c50356) (w 0x1f741aa85511632 0x29413040158b3a 0x2aa016c39f0736 0xb40e8815b13aa)) (q (w 0x9a43f080151412 0x176c47a85f90b3a 0xa43df824f04fe 0x7406f8b1f05ea) (w 0x131c34684450fa6 0xfd41cd82b10fb6 0xbf200ac25b0032 0x298c167827f0512))) (q (q (w 0x2c8412583df07b2 0x5423e8b0d10fa 0x131c158868d0032 0x15c155401584b6) (w 0x131c00a8a3b0033 0x5634682b104b6 0x90200ec4811365 0x29ac33385bb0c36)) (q (w 0x5400087d48053 0xb62408118802b 0xaea025c1a9155d 0x1fc42794057840e) (w 0x1d6187867480db 0x120403785a5072d 0x204c036408b8676 0x7c1c9406d88a2)))) (q (q (q (w 0x12040378a870676 0x2a840e9401f8292 0x13d430684f2811b 0x23e40984511336) (w 0x16ca04cc10703dd 0x28da04ec3550832 0x6634e84c70032 0x2963ec84650fa5)) (q (w 0x27622888ad0139 0x15da055c5750581 0x44409740b180ca 0x37e1c6800881ab) (w 0x2382089c40f08b5 0x26421d411985e2 0x6ec29740998886 0x1f54203871e824b))) (q (q (w 0x455287d6827f 0x4fe25d8543027e 0x5260da81a10f65 0x114a0adc03f0585) (w 0x8d43e9416b86be 0xcac4e1416f884e 0x6261ed85f6830f 0x5ae280847702d5)) (q (w 0xd7c431817d01bd 0x666280847707de 0x1f7a0e0c4fb027d 0x19720e3c0150d1e) (w 0x147a0e8c6590bfe 0x7be22c84570926 0xd120fbc623151d 0x1ce210cc1ed131e)))))))) (q (q (q (q (q (q (q (w 0xa74068422b84ea 0x9061738012846b 0x1d6a125c2e90025 0x96e52a84e50a9e) (w 0x5b61cd83b102d9 0x78405b81030119 0x2c8c39d8ab50276 0x22c1c982a5007e)) (q (w 0x1bc2d2833b003e 0x11ec2b880de803f 0x115a01fc3651466 0x11d420d86d5149a) (w 0x2361a9837c8117 0x2de32286971309 0x64a06fc3c910dd 0x2b622c80ad07ba))) (q (q (w 0x116a0afc15f0325 0xf441b8419386e2 0x986281847084bf 0x157a131c4791155) (w 0x86a134c509038a 0x41c21f426f83fe 0xa9608482b28503 0xab43078615121d)) (q (w 0x12a155c6290d52 0x1b1421442b188be 0xb3e316884b0fea 0x12402386370139) (w 0x30c1eb80b8813b 0xbd62878aa485ab 0x2a9217ec41f1405 0xcf4140430189f6)))) (q (q (q (w 0xc36260843c8503 0x27ca151c5050545 0x26e2187c68f09c6 0x132c042431d88da) (w 0x9ac1164085873a 0xb442fd85f90492 0x18a42088a0684d7 0x1c743f54329894e)) (q (w 0xa7e14f80d08663 0x12602480470d4d 0x116219ec47b08a9 0x144c4df434193f6) (w 0xc9c491434d8bae 0x1a5c32289a4864f 0x139c1f3852686a3 0x129c20881a286af))) (q (q (w 0xd6e01c8a5c86b3 0xda621d83f3092d 0x28921b9c6971421 0x18ac08c437587ce) (w 0x46631d84ad0d1e 0x2121bdcb350879 0x160e5800501fe 0x216168823d0229)) (q (w 0xaca07fc1b315d5 0x33c3f3829505a2 0x189416c87e6819f 0x33e14a8553019e) (w 0x154c1028a530459 0x4ba067c947019e 0x4560f683b7109a 0x154c08a89950011))))) (q (q (q (q (w 0xe8208ac0cf052a 0x189420e81d91206 0xa542c082c305b2 0x154c13b8a53045a) (w 0x22097c5d3022a 0x7b400441d9868a 0x161c0ecc20703b2 0x4542a980cf025e)) (q (w 0x154c0ec8584825f 0x33e0978115019e 0x33a08ac36b0ded 0x6843e040cf8b2e) (w 0x1f5400087d6825f 0x7b605e81d283b3 0x15a2058c4810161 0x29fa102c5b50b42))) (q (q (w 0x141423841cd839a 0x8660888218840f 0x14a213bc69713a1 0x1a5c14842d989aa) (w 0x61e31681868523 0x9aa1a2c62d15e1 0x11ac193426b810a 0x32e0df80ca864f)) (q (w 0xca20b6c3b902d9 0xcac167432988be 0x3fe34a80fe859f 0xcc200fc481003d) (w 0x117c07143318d22 0x96e232825a81c7 0x362027c04f0139 0xa2c4a5409d8456)))) (q (q (q (w 0xa740aa40d98966 0x8ae1f4828e82ab 0x64a145c5bf0779 0xe41514193800e) (w 0x11e40e28977027a 0x14043c8428f84c6 0x14440de80228547 0x104441d8b268047)) (q (w 0x212c3fa895686d7 0xe1e23d89fe86fb 0x2e21ccc5ff11e1 0xec143807f006e) (w 0xe9601b82c0873b 0x2602035c36500d5 0xeae14a810501ea 0x10b420984150659))) (q (q (w 0x11ec55a432d8856 0x11e4211893e8773 0xc760dc831c877b 0x23c21dfc3430885) (w 0xf0618581a909d6 0xf1e1cd839f09ad 0xf26272844b0095 0xf4e1f3835311a9)) (q (w 0x29da1eac07f1261 0x20405f43d7895a 0xf761ee860887b7 0xae21efc5ff1355) (w 0x22d21f1c98b086e 0x144c4d643ef8d3a 0xefe26283be87e7 0x238a181c3030fa1)))))) (q (q (q (q (q (w 0x18a417886bd0c1a 0x129c298875d1096 0x103e253842c87f7 0x104e34784e30651) (w 0xb8c12c80310189 0x37407688f105de 0x18ec18785611482 0x138c2098635120e)) (q (w 0x129c20886310d1e 0x3162868aa48063 0xe3206ec5030f15 0xe8212cc59b06ca) (w 0x66623b81990602 0x11dc4aa830113f5 0x15a4124817085c7 0x6c408c41718fde))) (q (q (w 0x104422f840e8363 0x92600087df0c52 0xc32177c6290b9d 0xacc3e8430d883a) (w 0xe3631d83c08567 0x129c38482dd0a8d 0x105e0d98916882b 0x136220cc6770a55)) (q (w 0xe6c2a1854b0396 0x129c2144425873e 0x432214c41108be 0xda421e410d89a6) (w 0xcd21b4c647097e 0x24643e843358206 0x10be1af89ba885b 0x24ac05c803904bd)))) (q (q (q (w 0x26201cc3dd00fe 0x1f4204cc4810676 0x51435d40b9821e 0xfbe20083ee821f) (w 0x10de2ec8a9f0d09 0x1f42080c1010fa1 0x18cc1c6443b8fce 0xa6614c87d0871b)) (q (w 0x10fe31e849d11c1 0xefa220c84b064d 0x24321dfc47f020e 0x111e31487470f46) (w 0x12cc22386dd02d1 0xbe617c87d08897 0x1f420f4c1e90fa1 0xad43e841dd83ba))) (q (q (w 0x17e02f87d0856b 0x1f42084c1090fa1 0xae43e842b7856e 0x113640b87d08573) (w 0x1f42085c10b0fa1 0x3d43e840f981f2 0x3f607e87d081eb 0x1f42082c1050fa1)) (q (w 0x78c3e841118222 0xa5614a87d083c7 0x1f4214bc2970fa1 0x7943e842f385e6) (w 0x7ae0f587d083cb 0x1f420f9c2a103e5 0xbec3e842af855e 0x114e38287d085f7))))) (q (q (q (q (w 0x1f42232c8ff0fa1 0x23943e844719226 0x121e49287d0890b 0x1f42249c9890fa1) (w 0x23743e8449791d2 0x127e3ff87d0893b 0x1f42250c9490fa1 0x26843e844b18d02)) (q (w 0x130638487d0897f 0x1f42266c81b0fa1 0x2a6c3e844cf942a 0x13564be87d089a3) (w 0x1f4226bca6f0fa1 0x2cac3e844ed9022 0x45e15081168a13 0x1f42287c5330fa1))) (q (q (w 0x28b43e845118e92 0x14764a387d08a37 0x1f4228fca450fa1 0x21cc3e843cb8796) (w 0x149e4e687d08a47 0x1f42294c8790fa1 0x1f243e845338e32 0x28605087d08a6b)) (q (w 0x1f4229cc8fb0fa1 0xedc3e8453d8f36 0xa9615287d0876f 0x3a285c2a10a15) (w 0x8643e8400f8542 0x150e52787d08433 0x1f4217ec2fd0fa1 0x33c3e8454990ea)))) (q (q (q (w 0x153641787d0819f 0x1f4206ac0d50fa1 0xeac3e8455395ee 0xf8e1f187d08757) (w 0x26220ac4150fa1 0x45c09c40998542 0x17ec1d8856c822f 0x104450c42a18b6e)) (q (w 0x12440ae43b188c6 0x12b43fd85208923 0x231432d45578d1e 0x3fa2adc6271386) (w 0x217a2aec6010c1a 0x157e17184770836 0x2420d847714e9 0x157c23b841b13ba))) (q (q (w 0xeee31d83ba8abf 0x13141d0841b02d5 0x27ea0b5c55f0972 0x1a0a25cc4bb0992) (w 0x1f7a25dc64b0a1a 0xbc44d140018002 0x1db44ad44c58c52 0x158e182843a8abf)) (q (w 0x2a1c3f984810e69 0x2662d080988afb 0x15fe1d983f10741 0x26604c841d0afa) (w 0xe4c1da83d10741 0x120419d85a5109e 0x2a1c3f9841d0c3e 0x134204cc0990afa))))))) (q (q (q (q (q (q (w 0x10742be80990afe 0xe5e52583968133 0x2641408a870011 0x7c01543b58902) (w 0xed402d839306ce 0x16841cb84070926 0x2a1c24080990502 0xae28c801f8676)) (q (w 0x2661db861f0999 0x168404c86211301 0xa0619d802b05fa 0x188414089930725) (w 0xac17e80990012 0x5e204cc33b0b42 0xac04c88cb03ca 0xe8200fc5a1003e))) (q (q (w 0xdc1614099883a 0x7ac2b641798722 0x56c0bc42818b72 0x1a7c13583e282b7) (w 0xa0423e815b114e 0x188400f833b0c9e 0xad20adc5a11196 0x220bcc62101fa)) (q (w 0x232c0ad81790432 0x34c242415b8b42 0x158c52d412d825a 0x138c297875b1026) (w 0x5e641281b708ba 0x5e20dbc8a70d09 0x1edc0db87e1038e 0xf9420485e10bd2)))) (q (q (q (w 0x232c2b6861902b6 0x11f43ec842706ee 0xa0400f84730fae 0x20920adc33b0b42) (w 0x1f3c21383770592 0x56e00f815b03ca 0x5e658282af0cd1 0xacc32f848f0939)) (q (w 0x5e421a80fb07e2 0x159c30c86210c3e 0x56c3ef85b50e06 0x7e00f85a10676) (w 0x7a0adc2d10579 0x19fc4c8401f8056 0x1a6c403402b8c8a 0x4961f5812482f3))) (q (q (w 0x20dbc47908a9 0x18a406c407380e6 0x866013832c81b3 0x102157c42308b5) (w 0x132444840418152 0xbf627d83a08153 0xe820b7c16f0f7d 0xcee26383730f2a)) (q (w 0xa21c8c1c5044d 0x4242a64029898e 0x16d451f8a1a8727 0x131c34e880b0886) (w 0xddc05284690f7e 0xe5e22281d908ba 0x644a8850b0051 0x3dc00483ed10fe))))) (q (q (q (q (w 0xcec1c98397020e 0x1a74113871f0396 0x11a43df845d0722 0x11140ec8377014a) (w 0x163c2af87428033 0xa63168a710656 0x61a113c5270f9d 0x2540c241878b1e)) (q (w 0x88c3e7409589ee 0x88e31082b2830b 0xad20f2c1e50f9d 0x147214cc0f50532) (w 0x1424004433b806e 0x115a1c8c47b0772 0xfac219439790ee 0xed6316846b0656))) (q (q (w 0x214bc29705b5 0x1a3c47842db8852 0x139452143b78c76 0x16602c87ce87c7) (w 0x27ea10fc21f0f9d 0xd9c20d8a9306d2 0xfc6080854c86d3 0x233220ec66d0a66)) (q (w 0x6cc0d4841d090e 0xe8420183da883b 0x99437784fd0a0e 0x29a4104826584ce) (w 0xbda133c2950586 0x1ee414a82670632 0x114c11d88f284cf 0xa5445382f900fe)))) (q (q (q (w 0x102c47683a08477 0x8b414b815702f2 0x80c238839d1212 0x8ec16180370076) (w 0x66c3dc829504ce 0x1ec40cf841d0f7a 0x55e24387bb034a 0x1ee428f85290875)) (q (w 0xa0c0ee826e82f3 0x7fc02a82bb114e 0x6943d8815702f2 0xa5424387bb033e) (w 0x414031813482af 0x3d42a641798336 0x150c0bc80090407 0x121c3e6417982ae))) (q (q (w 0x4043e2423b833e 0x82401b813504cf 0x5e411d84b10a3a 0x1f020abc19b02ae) (w 0x55c0d581a1090e 0x29a418c826482f3 0x5240cd82bf0412 0x55c14a81790db2)) (q (w 0xfdc04f89308477 0x1fc25e84cb0742 0x5dc0b081cc813f 0xc4c17c807f013e) (w 0x1c14a86d9114e 0x1b640a4823b0876 0x5e40ab819b052a 0x17c07c8008800f)))))) (q (q (q (q (q (w 0xafc250852903fe 0xa540bc80070876 0x1c24387ca800f 0x1e0ab81a10372) (w 0x22604484010515 0x27e0d5819f0f75 0x27e04f812f0f71 0x23343e581a10f79)) (q (w 0x54425787bc825f 0x27e003809f0de2 0x1c37881a10f99 0x7a415b41498f7e) (w 0x1fc226800902a3 0x1ef428f81bb0f62 0x4bc1e5819b02c6 0x42c0a8415788e2))) (q (q (w 0x1ed403f844d0012 0x11c40ab81b50372 0xc6c02b897b0796 0xa5404f8149025e) (w 0x153202bc0070336 0x1c02b899509da 0x67c3e64007852a 0xbb406c40578f8a)) (q (w 0x26c44083ec813f 0xcec3e281af0f6e 0x2654542828f06da 0x15c0cd829504d2) (w 0x1edc54683ec81b3 0x36427687c5035e 0x15e3ec83f100ae 0x15c24f81b304cd)))) (q (q (q (w 0x6e43da4057800e 0x6ec3de40d98f62 0x223c3a04149836a 0x11c403f800908a6) (w 0x2754188810b01f2 0x10ec24f82bf0962 0x4bc003819b052a 0x36602b814901b2)) (q (w 0xfb2097c1b50f6d 0x127c15f851f03fe 0x15c0038295025e 0x1efa003c0d902c6) (w 0x204112412f80ae 0x275406583a509fe 0x206205809b07aa 0x11c402f85230011))) (q (q (w 0x20421d831713aa 0x1c09781a10f9a 0x1efa003c19b01b2 0x15c00387c50356) (w 0x15e34e80a8800f 0x1f3a040c69b1539 0x11ec21740a98b4e 0x3661d880008197)) (q (w 0x2097c3210001 0x250400041498826 0x55e2bd800082a3 0x8aa0b0c3290001) (w 0xd64000416388d6 0x5e6211819282ef 0x103a0c9c6950639 0x1a6c06e41a18c52))))) (q (q (q (q (w 0x6ae39f800081bb 0xf020dac46106d5 0x1a541c641cd8d26 0x8964fb800083d3) (w 0x2071c4e301c5 0x117c06440318062 0x1a3c26287a10822 0x2afa064c0010c76)) (q (w 0x18dc16681870ca2 0x8343e7836f0aa2 0x6d43a787770e4e 0x2c9c3a587f512b6) (w 0x18a42c7841108c2 0x1f3a0dac32b0002 0xa143e7420d8506 0x77e0ef87ce8457))) (q (q (w 0x1f3a0eec1dd0f9d 0x16743e7423b8b46 0x99e14487ce84cb 0x1f3a134c27f0f9d) (w 0x1bc3e7406980d2 0x18e03187ce80df 0x1f3a02ac0550f9d 0x78c3e7405d80ba)) (q (w 0x85e10b87ce83c7 0x1f3a0fcc1f90f9d 0x7843e742018402 0x19e03387ce83c3) (w 0x1f3a109c2130f9d 0x8743e741ff83fe 0x86e10d87ce843b 0x822110c2210f9d)))) (q (q (q (w 0x82c0f842098416 0x82e31983ba83e3 0xb02137c2950549 0x11dc49f427f8402) (w 0xa16037821e8507 0x25ba144c1ff0011 0x1162145c7c501c2 0x8ac0c2428f912e)) (q (w 0x8ac134822c852f 0x1f4c44b8340854b 0xade1cf839b088a 0x2922166c4a70a81) (w 0x4ec1d6836703fe 0xe5217bc06f08f6 0x22e2188c06f0152 0x85e0318059042e))) (q (q (w 0xc76259832b0ab5 0x79a17ec50105f9 0xd405f41e78d2e 0x18840fd40358186) (w 0x80416082bf060a 0x2205fc81308a2 0x2bcc25b40c380b2 0xb020fdc13912ee)) (q (w 0x2a2c055432183fe 0x4f2055c41b14ba 0x2b1c25b432980d2 0x82219dc13d0272) (w 0xa7455882bd0632 0x1bc02d80091466 0xa7a02dc13b00ca 0x80415f406582a6))))))))) (q (q (q (q (q (q (q (q (w 0x826431820882a7 0x2d62e882010169 0x2f214fc0630aed 0x74c1068083080a) (w 0x88414d82a48683 0x7fc15f4359857e 0xdb61ec857486d7 0xdbe08281e30571)) (q (w 0x8b21c6c19f0355 0x229c14d82c103f2 0xa74144429b8ece 0x14b21cac849108a) (w 0x29c004439b83f2 0x6540cb814d029e 0x426084849e814f 0x14720a7c1e50909))) (q (q (w 0x1a409a41958402 0xe760ff851c832f 0x285a05ac2650169 0x1741ac405580aa) (w 0x21410e405d83fe 0x172c4cf43b18576 0x95406f43bb8612 0x258c3388821141a)) (q (w 0x37e31d86330aa2 0x10da0c4c3d10311 0x2bd4331849d0766 0x125212ac6450b76) (w 0x1434210833d06e2 0x25541b6817c867b 0xdc61d5854c86db 0x17ea1e0ca470f15)))) (q (q (q (w 0xf2e11d85b90456 0x15b21e8c3f50849 0x13621eac23b03ca 0x21dc4b38339067a) (w 0x2a4188806f06ce 0x72c1de840708ee 0x5e00b80708673 0x932038c421036d)) (q (w 0x6de0f0807f041a 0x8362e081e10ad1 0x93602c80630011 0x8fe11f82450309) (w 0x91617d81dd08a5 0xe8217dc3ef0741 0x9341e240a38146 0x16e42b5433d8012))) (q (q (w 0xef606283a086cf 0xf021e2c47b0196 0x5941d0850d0986 0x79e34b834d03ce) (w 0xc441af84b90671 0x101c34d8a7d0a96 0xa2219cc4770a06 0x4d4160838f01e6)) (q (w 0xa260de806f0636 0xd7e24181cb1591 0xa5a0dbc5c1036d 0xdc4577429783ba) (w 0x1fe448a81a086e3 0x10c20d0c4a71096 0x12ec1d0438f88f2 0x9561a6869704aa))))) (q (q (q (q (w 0x1bfa1e0c503071d 0x58e270816306ea 0xbea1bac3a90b61 0x140c34d8537027e) (w 0x151c1708374827f 0xba43fc84a7059a 0x9542ec849c85f7 0x102403540b7816e)) (q (w 0x2ae23a80aa80d7 0x2aa12ac1f30435 0xd3c15740ab84fe 0x9fe021824d0706) (w 0x8041ac8ab10499 0x8ec0f942af84ca 0x2a9c05180c086eb 0x1a413380a3837e))) (q (q (w 0x28c1fc83a08707 0x23ac051c267154e 0xaf414e833c87b3 0x53412643218642) (w 0x1a41ec417582ea 0x258c03a886e867b 0xbde17b87be80eb 0x1f403f8315014d)) (q (w 0x29e0df80a280fb 0x6a43db833d0f99 0xc820dfc19b0376 0xc56182830b1112) (w 0x139c1f385c91071 0xf6630e8668867b 0x7fc1d681750269 0x23bc2de83d9057e)))) (q (q (q (w 0x6f4190831713aa 0x16d40db89e282eb 0xaa41be41b78fb6 0x1ea41f587b7036e) (w 0x258c03a824f1072 0xa9c17282df09ba 0x1f34275801305ba 0x1f7419e8ad502ea)) (q (w 0xb1c3df8315055e 0x1f4c23581e70fc2 0x1d624c849b094a 0x6de0dc81bf0f7d) (w 0x1d40dfc2c705ed 0x79c0c14075836e 0x1eda03ac075054f 0xaa61f283eb0706))) (q (q (w 0x1f3419e84ef0025 0xabc0ba83150fba 0xa9c0db82c70f7e 0x79c3f0846b0932) (w 0x278c30c820c854f 0x23bc3ed85b50cd2 0xb1c15787be85ef 0xbdc2c787dd0643)) (q (w 0x163424c82a7049e 0x6fc3e9407580ea 0xdcc1f9407580ea 0x2a5c28c424f86a2) (w 0x2cd203ac0750faa 0x2aa153c445058e 0x3dc12684551582 0xbde12087cd0836)))))) (q (q (q (q (q (w 0x106c153843d0a32 0xa9e3e2824f0fc2 0x2a4c4da836913c9 0x9043e682a708e6) (w 0x1f543e2824f0fc2 0x1d424c87c50952 0x22c4b08a5c80eb 0x11143ea8b350f7e)) (q (w 0x1efc081837a854f 0x1f5420d87c5088a 0x1f7c25384ad058e 0x1d6162849900ea) (w 0x34160820d0735 0x20cc180826c801b 0x11e428282630a8a 0x1419d420d8396))) (q (q (w 0x160e5847905fa 0xfd420080710741 0x72c23c80050a8a 0x1d43ec8519041a) (w 0x254428540058932 0x70415183a080e3 0xaf20e0c69d07de 0x15c03885bb0462)) (q (w 0x70434e850505fa 0x83633681c188f2 0x8320e7c1cf0651 0x1f6428c80050932) (w 0x9c412a423180ea 0x18cc1ac83310476 0x1f744b6857512a2 0x19b402982af0156)))) (q (q (q (w 0x1f34185816b0836 0x67c055c47914ba 0x141417e87cd077e 0x1d43ec84db0a02) (w 0x12cc3ea851905ce 0x143e282310fbe 0x12cc3ea85190daa 0x143e282310fbe)) (q (w 0x1e5420083bc800b 0x11e400287e10102 0x126403a87d90a32 0xf7412f80ba800b) (w 0x1b1c541816880eb 0x139c36e83e907d6 0x4643d188e309be 0x18ac34785210c76))) (q (q (w 0x3ec127408185e2 0x27244b340bb869a 0x2a40048067030a 0x8c614380bc833f) (w 0xa3a127c0f70499 0xada12ac44509b6 0x131c0e0425f8a26 0x70628c8479027e)) (q (w 0x1f841bd82c505ed 0x106c3e280bb01f6 0x111428c8129166a 0xb0c0e180e48177) (w 0xfac17a83050f6e 0x18cc2ab87cd118e 0x1f140d987d30482 0x136c52e803d0ae2))))) (q (q (q (q (w 0x2cd454580bb0fbe 0x1b5420d84450252 0x2ee3ee85190116 0x39609e83410535) (w 0x1f842c183f3058a 0x29741ad803d0176 0x111459a808b0daa 0xf63ec85190252)) (q (w 0x1d741f486a51385 0x212c21983d30eda 0xcac2c781d70e86 0x11ac318802914e2) (w 0x18c0b683468053 0x8ac0f081850ada 0x8ec006831713aa 0xa43ed408b8b6a))) (q (q (w 0x1f743e9864f0116 0x202014c7e10faa 0x112c15582370022 0x1f3416280290fbe) (w 0xb9c3f081830482 0x1f5423580eb0366 0x1a420640818fa6 0xf2c0f081850766)) (q (w 0x1a5c115823b1576 0x26dc1f3808c8177 0x5a44e18147075e 0x1b74393876d02ce) (w 0xcac2c787470e86 0x1f3405d87db14e2 0x193c34b834d137a 0x8bc3ec87d308d6)))) (q (q (q (w 0x1234363408d8536 0x1b7403d81670d82 0xfa41f383eb0022 0x112c1558953088e) (w 0x2343ef869507f6 0x1f74173829b045e 0x11ac07586310366 0xf404087d30faa)) (q (w 0x1428c87c50fb2 0x22bc0c34011858a 0x1f6c2d585510b1e 0xaf403889850cca) (w 0x186c311834f03ea 0x2a2c573838f038a 0x834278850112e6 0x7043f087d50c66))) (q (q (w 0x1f743e9869d027e 0xf628c801108f2 0x2a2c26d80ab0fc1 0x1b541038261053e) (w 0x1ee28c84790836 0x1a4418581450415 0x71408b80ac8103 0x1e404087cd0a0a)) (q (w 0x59c0b4814100ee 0x1e8c3cc86dd1026 0x11e4173800511a2 0x18ac3db81af0a32) (w 0x1de3e287d501d6 0x2bbc1e083d10ae9 0x1dc3f085030d36 0x6bc01e87df00f6))))))) (q (q (q (q (q (q (w 0x1f1417381cf0f6e 0x146400884790fba 0xf6278820c8023 0xb1428c82af0021) (w 0x16fc11585f48023 0xd640fc852d0bbe 0xb1406580a900de 0x32c17a89eb0742)) (q (w 0x11ec3f080130f9a 0x1f1417385190022 0xff44fe800880f7 0x145c43283c502fa) (w 0x20603780a908f6 0x3144a180e50741 0x1bc040835904be 0x4423d83770152))) (q (q (w 0xb143ec807b0a32 0x27ac3f989e880f7 0x206519847b05ea 0x2c440f7861f06c1) (w 0x1ec040836508f6 0xfa040c5190022 0x1bec515861f13d6 0x166c1b280810472)) (q (w 0x1464008847b00f6 0x146440c803c807f 0x1da01ec011007e 0x5ac28c847b039e) (w 0xf43ef8011007e 0xf63ee87e1058a 0x146401e80530671 0xf6008803f02d6)))) (q (q (q (w 0x28cc39982590011 0x11ec01f8407007a 0x1b2a008c5190022 0x108c0a6845b07ba) (w 0x34c10c83ac807b 0x4e4079824c807f 0xfcc36a4077827a 0x1f5408182a703ee)) (q (w 0x1ee00885190252 0x20629f87a506ad 0x145409a858f04fd 0x22c4f080d30fb6) (w 0x1d7c39281750052 0x6dc47582a90a62 0x60c3e987dd000a 0x440de847508ba))) (q (q (w 0xf412640298a32 0x1fac01f84db026a 0x1e7c18a881310ae 0x18ec46880810f32) (w 0x6f401487df05d2 0x60c3e98011000a 0x11743ee87e10c66 0x146423a87d50c62)) (q (w 0x172c220886e8053 0xb7c19e860d0eba 0x269c295841905ca 0x13ac009830b039a) (w 0xfe31886330352 0xfc3e682c50051 0x1422e84750faa 0x1f840c187d30a32))))) (q (q (q (q (w 0x24e43e640298fba 0x2a5c08187df0496 0x7ea040c0110a32 0x11ac01f87cd037a) (w 0x146400280810faa 0x60c01487d30022 0xe82014c7dd0fc2 0x1a5c4758a1305b2)) (q (w 0x15403a403f869a 0xa94051807d092a 0x68202ac51704a6 0x1edc1e6875d1572) (w 0x1f7c34a82e900aa 0x94c01e824d007e 0x4400281bd0a2e 0x18c422e80290fa6))) (q (q (w 0xf628c84750faa 0xf3a01fc1e70fbd 0x24c2e6835309d2 0xc9c3b182fb0f02) (w 0x1d6c306863d1096 0xf3447189010eba 0x1a540d4863107d6 0xb541d0405585d2)) (q (w 0xe403f8aa7092a 0x1543db80690392 0xfc14d822f0456 0x44002803d0f9a) (w 0x117401487d30fba 0xb1428c84750faa 0x14640de80768073 0x1a543ef403d8022)))) (q (q (q (w 0xa401c807a80eb 0x8bc02a87b680ef 0xfc0fd829b0392 0xf43e6807708d6) (w 0x1f740088519000a 0xb1401c80290fa6 0x6fc00840058fb2 0xef2002c005058a)) (q (w 0x72c0fd402984be 0x14008851908f2 0x272a002c2c50642 0x8fc536401182ca) (w 0x1a6c3c580a90456 0x102413380608073 0xfe1b18040807b 0x4d2020c09114a1))) (q (q (w 0x3dc0734055849a 0x30409a809b00c3 0x1edc1f281c300d2 0xc8c092852f04e2) (w 0x60c03687130eb6 0x2943e987e109c6 0x343ed40778a4a 0x22b42a788670b1a)) (q (w 0x4d2006c2c103ea 0x1edc0e1806900c2 0x7fc006875b024a 0x1f7403b83050582) (w 0x1f343ea87df055e 0xb9c12080c90232 0x1f8427181830366 0x143eb80a50fa6)))))) (q (q (q (q (q (w 0x152006c5190a4a 0x15608181bd126a 0x1de3db81c9032d 0x1f34047875b024a) (w 0x4bc3ea810300aa 0x1f84271818306aa 0x143eb80a50fa6 0x343e285190a4a)) (q (w 0x3415787dc801b 0x90a006c2c50a32 0x4ac0c6818b003a 0xfc07d82c11162) (w 0x6c400487df03fe 0x4f409d87c501ee 0x1f5441180550162 0x1f8427181bb0062))) (q (q (w 0x1bc1bb80050fae 0xf203dc519001a 0x208c06487c501e6 0x1edc0e18135027a) (w 0x1f8400287d700f6 0x1464006806f06ee 0x208c081813a807b 0x90401887c50faa)) (q (w 0x1bc01e87cd0352 0x1f8428c80050fae 0x4da018c00d06ee 0x208c49a81030fe6) (w 0xf60de83770faa 0xb2018c2c50061 0x22cc1d0402d8bca 0x231c3ef80fb003a)))) (q (q (q (w 0x22c4182818d0316 0x240ff803f0582 0xa7c09d813d01ee 0x34271888500de) (w 0xc422f87d508ba 0x9043e680050fae 0x7616285190fc2 0x1f941b189eb0059)) (q (w 0xc3440480990012 0x2a54017810d1532 0x4c3ef82dd09a6 0xcd408187cd0496) (w 0x1f5400e87c5007a 0x34018845d08be 0x146400287d70fc2 0x4e00a8074801b))) (q (q (w 0x1a2c11585e30309 0xaf430e829b0f0e 0xd0c012401d8636 0x89404387d5020e) (w 0x1f7400e84db066e 0x7d4100806303be 0xb642283950536 0x4c0068519058a)) (q (w 0xb9c00287d70fa6 0x12b42ae8850805f 0x175c07d40318366 0x1a5c32283510d06) (w 0x1a5c514829a807b 0x175c13b8ae0807f 0x1a5c01f80fb0522 0x6ac3ea80310fbe))))) (q (q (q (q (w 0x2d43ee8b1906aa 0x149405287d3001a 0xbc3e684e50366 0xbe00287d70026) (w 0x28a42aa88f70459 0x3ec04c85d91576 0x191421c8133124e 0xba018c3730d2e)) (q (w 0x1a4053402f858a 0x462698010807f 0x86c2c681f504b5 0xcbc4ad4075830a) (w 0xab43ed80f10b1e 0x146409481d503c2 0xc942c783e080f7 0x10c10b837f11ae))) (q (q (w 0x19542d5807b00ea 0x112411586150c1a 0x1fe422887250536 0x48409186b90fea) (w 0x1d943ae875b0ebe 0x4c1f581a7125e 0x18ac2138525014a 0x2c6400887df05d2)) (q (w 0x3405a87dd06aa 0x1543e684e50fa6 0x1f5c28c802f0f8a 0x1f140818077000a) (w 0x461628519005e 0x1f7458c83e30f99 0x3428c80b5005a 0x149405287d30026)))) (q (q (q (w 0x417484a70822 0x143eb80110faa 0xb1401f4011858a 0x1edc3e6831b0046) (w 0x1f1400881bb0352 0x460068519005e 0x182011c1b312a5 0x1bc054813b00ba)) (q (w 0xb628c80110902 0xac13b829101f5 0xae01e8031114e 0x1f32016c2c50059) (w 0x136c27281d5003a 0x3407580230556 0xba4253845f0026 0x1f5c01687d50002))) (q (q (w 0x1464008806f000a 0x1acc1d482cc803b 0x484076814b0ff2 0x58421f88510eba) (w 0x6a427283790956 0x743e282890f9a 0x146405a87dd1632 0x18c40088013001a)) (q (w 0xba4253845f0822 0x1f5c01687d50002 0x4f2006c2c5000a 0x11fc0e28b17049e) (w 0x8ec02b83488023 0xb041108ac300e2 0x4ec03081ff1162 0x4f40e58011053e)))))))) (q (q (q (q (q (q (q (w 0x1c4c191827108fe 0xc2c27a87dd00da 0xac00c87e1001e 0x1f3400287d7002a) (w 0x1f14173819b0022 0x1f6423f813d0396 0x3e3e98519001a 0x9c410d83750441)) (q (w 0x1f5c3f08951130e 0x43a00ac7cd000a 0x15e412b81270c7e 0xab438088ad05fe) (w 0x86c3ed81d50aa2 0x8ac146858d0476 0xa6c15f8359045e 0xd541608305002a))) (q (q (w 0x1f7458c802703fe 0x4ec15780d300c2 0x1f3400287d7053e 0x1f14173819b0022) (w 0x1f6423f813d0396 0x1f7c3158519001a 0x21ba007c7d3001e 0x9e43718095023e)) (q (w 0x1ea425184b504ea 0x205431d89870f5e 0x18ac0d2830b0e22 0x124421e401585d2) (w 0x543f0829b0452 0x1f7c0a081cb0f8a 0x1edc3c980d10272 0x1a407b841f053a)))) (q (q (q (w 0x443e6800f049a 0x1f6400287d708fe 0x1f6a007c519001a 0x7540f0801194ce) (w 0xb044ea822b0436 0x1f1409a83ad03fe 0x5443e686f5156e 0x34348863b019a)) (q (w 0x1f5423080010822 0x1f741aa8b19001e 0x143eb8519055e 0x75400840158fa6) (w 0x7fc1ac821b0476 0x72c09a80d3075a 0x1f34115838d0f8a 0x1f8434d81730536))) (q (q (w 0x1f6415787dd002a 0x11842088519001a 0x1f5c3e9800f0faa 0x1c844334011800a) (w 0x5c43ed832b0b1e 0x85c15e81f513aa 0xeb4068861f1162 0x1f3437a87c5029a)) (q (w 0x1a4431d80cd02a2 0x11840008411001a 0x164021800f0faa 0x1f741aa8b19053a) (w 0x1464008824d055e 0x563e980050fae 0xe8200cc2a106cd 0xd2c50781fd0112))))) (q (q (q (q (w 0x1f141d681550032 0x1f341158213071a 0x5cc14d8217057e 0x1f7400a87e10d36) (w 0x164031829d055e 0x1f540ec8011049a 0x143eb87d3001e 0x3e28c800d0fb2)) (q (w 0xa14160895103e5 0x1f5400f806103fe 0x143eb87e100e6 0x207c3e6835f0f8a) (w 0x120c4b3801b0276 0x343ec851900de 0x852008c00f0152 0x1a6c14d805d0456))) (q (q (w 0x2a400282af0022 0x3c24184070622 0x14c00687d90a32 0x2ba002c00d0fb2) (w 0x3603f892b006a 0x1f62007c04f0701 0x10141d0401188ce 0x660fc82ba802b)) (q (w 0xc7a00dc1150011 0x2ac403282bd03f2 0xe4a00ec29d0846 0x3f4004401f800a) (w 0xa541ce814f01aa 0x140844023800a 0x87c04283a48057 0x1efa016c1ff043a)))) (q (q (q (w 0x8a017c0050726 0xa2011c02f0592 0xe5a014c47b06ee 0x814381861f067e) (w 0xc6002847b0532 0x185a01ac6fd04f9 0xbac2b983090526 0xedc2b080d701c6)) (q (w 0x138c0a4830f025e 0x6e4314846d0c76 0xf600284110d2a 0xad201fc00505f1) (w 0x1402f404f800a 0x15e002843a80ab 0xae202cc0050565 0x1405c405d800a))) (q (q (w 0x18600280f480bf 0x412032c00501f9 0x14088406d800a 0x1d600282ca80e3) (w 0xbca03bc0050529 0x140f5407b800a 0x206002886a80fb 0x1192043c00508a5)) (q (w 0x142384089800a 0x23600284868117 0x1272047c005092d 0x142584091800a) (w 0x25600284be8127 0xc0a04cc0050981 0x14149409b800a 0x29600284ce8147)))))) (q (q (q (q (q (w 0x1352053c0050859 0x1426b40ab800a 0x2c60028508815b 0x144205cc0050a1d) (w 0x1428d40bb800a 0x316002851c8183 0x3ba064c005093d 0x1429a40cb800a)) (q (w 0x3460028158819b 0x14e2050c0050141 0x1429e40d5800a 0x38e002854881af) (w 0x76a072c0050a99 0x1406740e7800a 0x3ae0028552819f 0x3e2076c0050755))) (q (q (w 0x1427640ef800a 0x3ce002841481e3 0x42a07ac0050201 0x1409640f7800a) (w 0x3ee002828081f3 0xe4207ec00503c9 0x141114101800a 0x41600281e28207)) (q (w 0x1282003c005000d 0x140ee4107800a 0x42e00282988213 0x53a086c005044d) (w 0x14137410f800a 0x456002836e8223 0x91208bc0050405 0x1414b4119800a)))) (q (q (q (w 0x49600283d4823f 0x2da093c0050739 0x141b840b7800a 0x1600281948257) (w 0x8b2096c0f70011 0x1a6c1e582a50ee2 0x8ec1d8412f880e 0x1dc3ef809103f2)) (q (w 0x22099c10d01fa 0x1efc07e80b90216 0x9740cc410b824e 0x4e601187d4826f) (w 0x4da09fc30500ad 0x11b43e987d90b42 0x4e408580fd08de 0x1f341e5852c826f))) (q (q (w 0x193c33681e90d3e 0x3f411d83b103f2 0x33c3ee8077021a 0x12404e41418fb2) (w 0x5140a1832301f2 0x50427c818102fe 0xf0c1d3848d0e5e 0xf5c4fc816707ca)) (q (w 0x1c54368875d0dba 0x1a540d0844b088e 0xb743ec87c5094e 0x42c003810f01a6) (w 0x111409981390c52 0xec40fc808b026e 0x43403b80fd0476 0x3ec0ad822c8093))))) (q (q (q (q (w 0x1e7c42b842b064a 0x43c06982dd11a2 0x22c3e284b30c52 0x3f411d83b103f2) (w 0x5a04ec10d00ee 0xf2c08f812f0816 0x1f8434d80dd0452 0x4dc024823b013a)) (q (w 0x4a4099810f024e 0x1f6200bc1390216 0x16ac092404988da 0x1e841ca81d10042) (w 0x68c3f0889d0f9a 0x52425386950492 0x1f5c58c87d90822 0x34c08682dd019e))) (q (q (w 0x5c0998007021e 0x1f5a010c10b0272 0x3bc004409d88c6 0x2b60878077015a) (w 0x9ac183864d0d0d 0x3f4203825d025e 0x37634d823b021a 0x18640bf85650f99)) (q (w 0x1f4c426896909e6 0x114434d816701ba 0x1d1c39e87e10dba 0x1f1425980d9013e) (w 0x104411d802d015a 0x33c01187d70fba 0x34c08682dd01fa 0x4cc3148007021e)))) (q (q (q (w 0x4e400b809d0042 0x14b40e940178216 0x260403e83b91402 0x24c018847b0012) (w 0x1dc05c80c1022e 0xf7c0e640218b42 0x1f44ea87cd09d6 0x34c254808708d6)) (q (w 0x1f1418280910fa6 0x15c049802101ca 0x18cc09c80070182 0x1f640c180cf0fba) (w 0x5c3ef87750cda 0x1f7c05b87e08043 0x8600b80530042 0xcb2016c0f501c9))) (q (q (w 0x1fac29f825508d6 0x14c40988570fb2 0x12cc46887990f3e 0x34c07a87c505da) (w 0x3944c08305004e 0x2e402b81170012 0x4e4314801700ee 0x18cc010863b0d22)) (q (w 0x5c3ba80cf0fba 0x2f41fc8014804f 0x11740d08714802b 0x74c13d813d0646) (w 0x21412380150f6e 0xdc3e2808705da 0x3d403e84950076 0x2604062800901a6))))))) (q (q (q (w 0x45c06b8107011a 0x5c03b80b900ae 0x1f8409c8629000e 0x843ec8695004e) (w 0x14c09f80170eea 0x17f41cc4015802e 0x7643ef40219356 0x1f52013c0150046)) (q (w 0x1c443d6876102ae 0x1f5c27280070046 0xc600a87d90d2a 0x5843f080d301ad) (w 0x9c34a80310faa 0x1f6427280070046 0x5c02980150fae 0x9e34a81768047))) (q (w 0x1f4a00ac0150fad 0x117c3ec87cd0142 0x27c3e2403188c2 0x39406980f5006f) (w 0x276208800100fb 0x1f8404fc08d0f99 0x4e43df8031013a 0xac0150046))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(2,1892392),(3,33),(6,4219251282054889334046328387510417),(7,562200970610843167242080019362588047999001),(8,123151275712537),(9,8657838167),(10,1875992),(11,1876008),(12,104465551450152),(13,8560329705974398075012),(14,76774722357135710421671976),(15,1745049),(16,21270224038767098501326744444605825044),(19,37783285731455555479003161),(20,1148536116171317401),(21,17047396505),(22,1286297),(23,1744920),(25,124824173590529663033212935),(26,14905189913230779416592),(27,47152793000963597677510676),(28,9408852909567310364712),(30,2576175540340695633720517744828441),(31,12684992669),(32,174245343403954335408128412159541938225174),(36,123151275696153),(37,106390194929469984315465759),(39,11946721428),(40,21762140573662811898560516),(41,1843241),(42,11611119749),(43,190),(44,12617924756),(45,9408812373322373472404),(46,12617810068),(47,14295474325),(48,10268876947),(49,84121834528808),(50,14295408787),(51,110510113595432),(52,84122371432488),(53,8560329699926144655505),(54,10268876933),(55,110511187370024),(56,14295408773),(57,572004987136368669),(58,20938293272),(59,179),(61,12685107357),(62,5645275712433181859922),(64,10268876884),(66,12819341489),(67,1540260),(68,16979828869),(69,12685000861),(70,2089119),(71,11946795156),(72,16980091054),(73,175),(74,118208171581587),(76,1032498816114906718314473103428),(77,140204578144404),(79,2088990),(81,283754817158217746),(82,117109935161501),(83,12617924741),(84,15638011944),(85,118207836004499),(88,118757994471571),(90,17114652712),(93,16980598956),(95,8377207133296601962916512975740968),(97,689131016531509288),(98,166),(100,2080916),(101,3209873095808616931332),(102,95668518756505),(104,2089213),(106,16979828883),(108,1531271707766267929),(111,4259929638539003912007765164257674918099370028),(112,85772108210197),(113,14295728275),(114,148),(115,7221260810945623479514783197495300),(117,14161313940),(118,13355917461),(119,10537312403),(120,10268876934),(121,8458081755155572864777765843017796),(122,10537345173),(123,10537312389),(127,37783433390982036238041117),(128,968384431541919876),(129,15235252372),(130,11074052136),(131,2089132),(132,11611185192),(136,14295728281),(137,122060220710995),(138,103364361756712),(139,1253523),(140,16979959848),(147,1105960),(149,140202833797273),(150,86321663197318),(159,63),(164,4685909891720541372436),(165,31133160660864922755940356),(169,15503605800),(171,106390194929471083759968288),(175,549711270762787298127209709710),(176,38689205319404632676761620),(177,8215247437955788721794100349894687),(183,109961364054101),(188,8486502191234996043923),(190,122060287959187),(193,17046708321),(194,1044931881580167208),(196,1153051260872089776),(199,1000352270530802171488252534816),(200,1026935627428962436),(201,12987070831176964505625),(207,68010047252083025527226408),(208,8458081755156015568616188358918164),(214,2596462901099820161414716639649817),(218,3800484190580992712726),(227,70927023611991),(236,16980295892),(244,38388006922706997792669727),(246,4543774787472993519448473048547464),(248,1026915284114505769),(252,11745419304),(255,11208286248),(256,15503515688),(259,123709488275615),(260,569519521424225362647801192489),(261,63473233261633553055692186207239110687),(277,11879686184),(280,7674624737122832187528),(282,115459056894099),(284,1148544913740734662),(296,17114218526),(303,1148536116372250696),(306,15638257704),(307,11879456808),(308,11879702568),(313,222105241526313),(321,1148541614467727561),(325,5760590610671907195186558450008095),(333,17114169384),(338,12483698728),(344,106390194929469984248340511),(359,1032473428561973812063675949092),(361,9445795929612505972911),(365,12544308441011423191108),(368,14020102025498824769595),(369,1013428127350202515),(375,21270183535847008782439235897457713212),(391,2576175539736011340464121482543136),(398,20771378191899166632367094494142898196),(418,107598235323386772274618404),(431,1013420427614298152),(437,11946483752),(438,8486475169636828897427),(444,106390084249006641569767455),(450,21269757543345609902387198359876403208),(451,1040453574143320217),(458,140198403932200),(472,8560140528398481260584),(474,2596398522475195170491200480378897),(475,2576175540340474259280834415018016),(477,115457138711705835902132271),(483,1135030266232471759),(484,316941969902780279294882209814),(486,106390194929469984315351057),(523,2596435660676226157950708484382740),(524,2596462899286431431996622913388576),(549,2596457940876739407581917187571724),(552,3383639),(624,871548476862213607912533917727),(662,11678351519),(669,3547457),(688,2576175540340953888138649257287712),(738,77380550686333686760472748),(809,314474552895283167754157989920),(848,213856219611140),(853,222652312633348),(857,1032480683002335215376782622780),(867,213861052039244),(878,3547421),(883,3252517),(889,217707194990636),(902,126035018231867610875183154),(915,3481929),(924,3320778767723590647824),(945,102762421323925919114084425),(948,1032474637598514425730978979908),(949,3449189),(950,3481957),(1013,115457138711705835902058558),(1017,110511187443849),(1018,3416421),(1020,3416445),(1022,16040476847),(1033,3383679),(1039,1013428674085724296),(1056,21269757543345609902355670411289698312),(1061,3416405),(1066,1040450275608510665),(1067,3449173),(1075,13208332683068834390054),(1099,119307279974472),(1110,3383655),(1128,14020097521899197399100),(1136,21270183535851542438757256940415844384),(1137,21270183535851542438748247541600976928),(1168,19275672138467955724088101795205906440),(1177,137454121820307),(1179,102762421323924269040902169),(1183,1148541614534877394),(1185,113260906135695),(1192,139650795937950),(1194,118761685827731),(1196,2393611563733162676467502080507924),(1199,2941269),(1202,11745411231),(1211,118757994471557),(1228,62870636594538024132477063),(1230,1144019321397559454),(1251,8781695141208057897161),(1258,12819202207),(1274,1824027674583752780),(1276,871548477895258300936567914521),(1293,1067478469435760772),(1312,21270041497080665636292930020198055958),(1328,13208620914545437368393),(1348,70126220946839223790018693),(1352,106390084249006641838227487),(1368,1360019),(1418,1126026365982359730),(1420,15436013655),(1431,1148541614467727558),(1437,38388006855147505152417817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749056 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x52011c0e1006d 0x1aa00ac0170592 0x1c400440178b36 0x414027403180ca) (w 0x194072403780e2 0x13e09380370012 0x1f5401587bf0592 0x13a015c66d00ee)) (q (w 0x1ba4073404f80ee 0x1ae16e809880cb 0x1da4355855900c9 0x36c02287f5059e) (w 0xed41c2875d01d2 0x12a431683eb079a 0x116195846b0366 0x105c00483e51331))) (q (q (w 0x4d4069806100da 0x19613380690386 0x11ec03780f10275 0x4241164069824e) (w 0x184055805d05ae 0x31204cc1150012 0x24c23d83870412 0x4c4210815e813b)) (q (w 0x116c01d822912a2 0x21c00481f108b2 0x394048806d01da 0x15c04980c5022e) (w 0x1544ea403b802a 0x1dc04a82bd0012 0x2240044055824e 0x1943db408981aa)))) (q (q (q (w 0x163c3e2831f008a 0x22c168846b0656 0x1a404c87dd0fa6 0x1f6c3168127000a) (w 0x1efc04980570306 0xb43df4005802a 0x7c40c68950805b 0x24405380870202)) (q (w 0x24c02b80770fbe 0x11600a87bf013a 0x18cc3db80170fb9 0x204c19187eb04f6) (w 0x23443d187990a76 0x27426d804505da 0x15c18280070cda 0x34c01040178f7e))) (q (q (w 0x1f7c01d80e509b6 0xee02b83050cda 0xc8c3b5820f0689 0x234438a86110f3e) (w 0x18ec17680f305de 0x11ac19585930076 0x1f1425480170fa6 0x15c1828005005a)) (q (w 0x1f6c31680070f7e 0x1600a866d0306 0x1d8c13289c70fa5 0xb7442587dd0206) (w 0x7a430385c701a6 0x106401088e10eba 0xde431d84a7076e 0x1f343ef830b09d6))))) (q (q (q (q (w 0x18b400380550112 0x5e00a81270fb6 0xeec4fa80b30069 0x1c543d483a70646) (w 0xbb40d0844b11c6 0x1f743ef86330c76 0x2754100822f0232 0x13ac3e682bd018a)) (q (w 0x384254813f035a 0x12416480170f8a 0x18b40c180050252 0x1dc3ed87d9000e) (w 0x1f5c00a802b0cda 0x1c4082805c800b 0x4b200bc0e30012 0x7fc018402181de))) (q (q (w 0x1ac359402b857e 0xd60498090805b 0x1efc3ea803b8222 0x11600287df0002) (w 0x172c2d780a30e19 0xedc52080c70eba 0x5240ab85610ca6 0x1f5420884a708be)) (q (w 0x138c31a8551003e 0x189c3df863b038e 0x7e00a80070fb6 0x1dc00f81530fb9) (w 0x259200fc005008a 0x24400b404583f2 0x1dc15f81f903fe 0x1422287df03b2)))) (q (q (q (w 0x2a43fe85c4802f 0x9a403b808f0c9e 0x6441694065802a 0x19424484431436) (w 0x9a416e830f0932 0xdc02f80a500b2 0x5403b8005088a 0x1d6c05f87dc80b3)) (q (w 0x1f5425389f9007a 0x6e407f87c500b2 0x18ec34f87db0c4e 0x4a400880170c9e) (w 0x18d433681c7003e 0x4600a800509c6 0xb243ef803b0f7d 0x1400087d50022))) (q (q (w 0x1efc04080e4802f 0x44164802e803f 0x104422f807c805f 0xb2400287d50f7e) (w 0x1f640088017005e 0x1dc01580c8800b 0x5e00a87da8023 0x2c409e89770185)) (q (w 0x2c52015c479038a 0x108c55880bb0402 0x49c08c80a70012 0x172017c01500ee) (w 0x24152810500f6 0x8400e8021033e 0x255430f801a8077 0x166c544836510aa)))))) (q (q (q (q (q (w 0x19b401d401b88ee 0xee0028477024e 0x49c010801d0011 0x174049808a803b) (w 0x19b400e810501ee 0x26201ec00500a6 0x49c02b8093133a 0x14c33687bf00b3)) (q (w 0xd4017405f800a 0xe8c06f40358fbe 0x6c0cf87dd05c6 0x8cc0a287d308ee) (w 0x5a40b3893704e2 0x204c42b83230516 0x1e7c29d86dd115a 0x12cc32b87a30f32))) (q (q (w 0x18b4070869105da 0x4a4027830b0faa 0x18ec09387c5033a 0x1f340028053006a) (w 0xf600b803d00be 0xd3c3e9847708b1 0x22b442b8579126e 0x1e643cf86330aa2)) (q (w 0x7d410088d10fba 0x1f1431384b305da 0x15401a87d5057e 0xac3df8077040e) (w 0x14c00b803d0a0a 0x16201ec7d7000a 0x14c33687bf0056 0x8041d8402b800a)))) (q (q (q (w 0x4142c7805d0fba 0xec00e80210fa6 0x19b403b8055024e 0x762c6800500a6) (w 0xb8c3ee83a30415 0x1f4c23b819f0036 0x24dc1388233028a 0x215c191816902ce)) (q (w 0x1e7c29d86dd1026 0x12cc46887a30f32 0xbb418587d501c2 0x674094804f0d22) (w 0xd431381270f8a 0x743e6800500a6 0x11dc0be819e8037 0x1f74115858f0fa6))) (q (q (w 0xafc02282010a5a 0x6c2828077024e 0x1402980170056 0x8200bc7d7007a) (w 0x42401f805d06d6 0x4200dc05713aa 0x4600280530cda 0x207c3ea80730f99)) (q (w 0xd7c241806f0f8a 0x440028053002e 0x43ea401d8f7e 0x104403e402b802e) (w 0xac3e987d508c2 0x4400b87bf003a 0x2cec00d87cc803b 0x420884630046))))) (q (q (q (q (w 0x4400e81290faa 0x1dc0028053002e 0x2404d8932800b 0x1dc18c80188023) (w 0xdac0188010802f 0x5c03b8037014a 0x66048802e8023 0x1d740b1870b00e9)) (q (w 0x11ac253832b0d66 0x1f643e982dd0d2a 0x15c09580690132 0x1f543ed80070f7e) (w 0x49c2b785550022 0x643ef808d0f9a 0x5400287e1002e 0x1f84084829a8037))) (q (q (w 0x22c02e401d800a 0x24fc02440218042 0x2cc39c402388ba 0x13840c984e9074e) (w 0x1c543ae832306f2 0xbb434a81a10896 0xac14187d88057 0x5e2011c02306ee)) (q (w 0x2cbc34d822b0312 0xc7424585ab0a06 0x8c3e9836d0b1e 0x15c0838423060a) (w 0x18b40038009018a 0x38404687cd0fb6 0x1f14176801b0252 0x1f7c093801d0042)))) (q (q (q (w 0x1f5400b87d70032 0x15bc2aa87e10022 0xe2011c015000a 0x124033802f8a06) (w 0x1f5c00d812902de 0x15bc2aa80110faa 0x5400287e10046 0xac01787d88063)) (q (w 0x18b4003837700ce 0x38404687cd0fb6 0x1f1400d81290faa 0x1f7c093801d0042) (w 0x155400887d70032 0xc1401180170ade 0x1401887e100ae 0x11c019402b802a))) (q (q (w 0x1a8404b83530236 0x1b9437386f30d8e 0x59c0738143028a 0x16b436e876d0516) (w 0xc743a3873d0e86 0x1f4c2c7832b126e 0x41c0fa822f0056 0x18b42a88007018a)) (q (w 0x38404687cd0fb6 0x12cc176801b0252 0x49c00e80210f8a 0x5c3eb80190fbe) (w 0x15543f080110faa 0x14011800b0ade 0xe2c0f64019802a 0x4ec09a81850906))))))) (q (q (q (q (q (w 0x257c3b1401b80de 0x6c3e9846110ce 0x91c0ae839f015e 0x3ac11a84b3047a) (w 0x33403087c500ba 0x7d40ff81090012 0x15c06281070626 0x104400080170fb6)) (q (w 0x15bc2aa80110faa 0x5400287e1011a 0x6141c480248013 0x41c09d8085048e) (w 0x454031806d00ae 0x643df8009020a 0x298200dc0050fc2 0x1d8c39e80c5115a))) (q (q (w 0x12cc00d87d308c2 0x2408a808b0f8a 0x400b87db0f7e 0x443ea80190822) (w 0x142b785550fc2 0x7fc0104009802a 0x1dc08382bf0212 0x6e00287e1002e)) (q (w 0x248426d80430071 0x1f1407084b312b2 0x1f640da87d30036 0xe543e68027023a) (w 0x2c643ed862d000e 0x118c09484110002 0x1f8400887d50012 0x1400c856f0aaa)))) (q (q (q (w 0x1e4028401b802a 0x2484227814b06ba 0x18b408e828b0286 0x10442b78b190fb6) (w 0x59c39e845108c6 0x3643a386dd02d2 0x38400087c50966 0xddc12880150252)) (q (w 0xbb4005800700ee 0x41401087c50002 0x1f5400b801b0006 0x15bc2aa87e10022) (w 0x5400280090032 0xd54195800e8017 0x1c9c00587d30b1e 0x1f1406c873d0e86))) (q (q (w 0x6c00181050042 0x1f5400c800908c6 0x1f842a880170022 0x142b785550fb6) (w 0x2d43ee4003802a 0xe00280030fc2 0x2600182c9003d 0x22005c2c90005)) (q (w 0x143f0400f884e 0x11ac0268840800b 0x8c2008c0090006 0x1fcc0e9808307fe) (w 0x1b403089430202 0x314014825f01ea 0x225c046810700b6 0x1f4c3eb800b0f7e))))) (q (q (q (q (w 0x40c11c4017800a 0x29041a782dd1632 0x1f6c31683c90082 0x4253841108be) (w 0x24272816101a6 0xc140c74019802a 0x48402b82ed0d56 0xccc00c81230196)) (q (w 0x212c3fc82db05c2 0x5843b2875d0a76 0x2343e684e50096 0x117c00387db0c5a) (w 0x240018001094e 0x1f6400b87d3002a 0x1f6400b8013000a 0x5ec1e3800c8027))) (q (q (w 0x3d40e4808b00fe 0x44c177400d801e 0x9cc1c0863f069e 0x1f1417683230422) (w 0xa1c26d83e5001a 0x1edc54881630a62 0x4438a87230eba 0x3443ef84a7005a)) (q (w 0x1f6c2c9832b000e 0x41c04987d908d6 0x15c182808d0f9a 0x243eb800b0f7e) (w 0x1400980150006 0x1d74158809e800f 0x416d84a71096 0x1f6c195862d000e)))) (q (w 0x2400287d90026 0x3443ef4001802a 0x143ec80010d2a 0x300a6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h60 h75 h81 h91 h96 h120 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2749056 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z971 91),(R u120 Z2051 120),(R u57 Z2917 57)⟩,⟨Z288,(R u120 Z1218 120),Z2264,Z3257⟩,⟨Z497,(R Z1547 u96 96),Z2413,Z3563⟩,⟨Z740,Z1842,Z2639,Z3816⟩⟩,⟨⟨(R u65 Z70 65),(R Z1040 u92 92),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨Z334,Z1288,Z2336,Z3317⟩,⟨Z525,(R u32 Z1609 32),Z2433,Z3652⟩,⟨(R u32 Z783 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2685 120),Z3878⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1107 85),(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨Z404,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2362,Z3372⟩,⟨Z618,Z1755,Z2481,Z3710⟩,⟨Z807,(R u37 Z1959 37),Z2797,Z3940⟩⟩,⟨⟨Z180,(R u85 Z1159 85),Z2225,Z3204⟩,⟨Z472,(R u32 Z1504 32),Z2386,Z3463⟩,⟨(R Z670 u69 69),Z1797,Z2567,Z3762⟩,⟨Z922,(R u101 Z2000 101),(R u120 Z2888 120),(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z985 u81 81),(R u120 Z2056 120),(R u57 Z2922 57)⟩,⟨Z293,(R u120 Z1227 120),(R Z2274 u124 124),(R Z3262 u123 123)⟩,⟨Z501,(R u32 Z1562 32),Z2417,Z3570⟩,⟨Z752,Z1858,(R Z2645 u123 123),Z3830⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1062 85),Z2138,(R u57 Z2952 57)⟩,⟨Z344,(R u28 Z1300 28),Z2342,Z3322⟩,⟨Z565,Z1724,Z2457,Z3658⟩,⟨(R u32 Z787 32),(R u37 Z1911 37),(R Z2697 u124 124),Z3882⟩⟩,⟨⟨Z156,(R u85 Z1111 85),Z2191,(R u121 Z3138 121)⟩,⟨(R u1 Z411 1),(R u32 (R u28 Z1411 28) 32),Z2369,Z3412⟩,⟨Z630,(R Z1761 u97 97),Z2485,Z3716⟩,⟨Z814,(R u37 Z1969 37),Z2823,Z3964⟩⟩,⟨⟨Z184,(R u85 Z1169 85),Z2232,(R Z3209 u122 122)⟩,⟨Z477,(R u32 Z1513 32),Z2391,Z3495⟩,⟨Z697,Z1801,(R Z2589 u122 122),Z3776⟩,⟨Z926,Z2022,(R u120 Z2899 120),Z926⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u28 Z1006 28),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨Z305,(R u57 Z1245 57),(R u101 Z2311 101),(R u32 Z3268 32)⟩,⟨Z505,(R u91 Z1591 91),Z2424,Z3613⟩,⟨(R Z771 u75 75),Z1867,Z2657,Z3854⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1077 21),Z2142,(R u57 Z2956 57)⟩,⟨Z353,(R (R Z1336 u92 92) u122 122),Z2347,Z3328⟩,⟨Z604,Z1729,Z2461,Z3666⟩,⟨Z792,(R u101 Z1932 101),(R (R Z2776 u53 53) u56 56),Z3895⟩⟩,⟨⟨Z164,(R u21 Z1130 21),Z2195,Z3166⟩,⟨(R Z455 u75 75),(R u85 Z1475 85),Z2373,Z3433⟩,⟨Z648,Z1770,(R u57 Z2490 57),Z3722⟩,⟨(R Z824 u96 96),(R u101 Z1985 101),(R u120 Z2837 120),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z189,Z1182,Z2250,Z3233⟩,⟨Z481,Z1519,Z2399,Z3519⟩,⟨Z718,(R Z1814 u97 97),Z2601,Z3784⟩,⟨(R Z932 u81 81),(R u120 Z2043 120),(R u120 Z2906 120),(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1031,(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),Z2329,Z3293⟩,⟨Z516,(R u91 Z1597 91),Z2428,Z3617⟩,⟨(R Z776 u75 75),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2677,Z3873⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1083 21),Z2161,Z3105⟩,⟨Z400,(R (R Z1340 u92 92) u122 122),Z2356,Z3339⟩,⟨(R (R Z614 u75 75) u92 92),Z1751,Z2468,Z3689⟩,⟨(R u32 Z796 32),(R u101 Z1937 101),(R u120 Z2792 120),Z3918⟩⟩,⟨⟨Z175,(R u21 Z1144 21),(R (R Z2221 u75 75) u123 123),Z3182⟩,⟨Z465,(R u85 Z1488 85),Z2380,Z3449⟩,⟨Z657,Z1775,Z2548,Z3756⟩,⟨Z903,(R u101 Z1995 101),(R u120 Z2841 120),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z262,(R u32 Z1196 32),Z2256,Z3237⟩,⟨Z491,Z1543,Z2408,Z3546⟩,⟨Z722,Z1819,Z2618,Z3791⟩,⟨(R u91 Z967 91),(R u120 Z2047 120),(R u120 Z2910 120),(R u91 Z967 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z979 91),Z2052,(R u57 Z2919 57)⟩,⟨Z289,Z1220,Z2267,(R Z3258 u123 123)⟩,⟨Z498,(R Z1550 u96 96),Z2414,Z3564⟩,⟨Z747,Z1843,(R Z2641 u123 123),Z3820⟩⟩,⟨⟨(R u65 Z71 65),(R Z1041 u92 92),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨Z335,(R u28 Z1290 28),Z2339,Z3318⟩,⟨Z530,(R u32 Z1630 32),Z2434,Z3653⟩,⟨Z784,Z1905,(R u120 Z2686 120),Z3879⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨Z405,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2365,Z3388⟩,⟨Z619,Z1756,Z2482,Z3712⟩,⟨Z808,(R u37 Z1960 37),Z2799,Z3952⟩⟩,⟨⟨Z181,(R u85 Z1166 85),Z2227,(R Z3205 u122 122)⟩,⟨Z474,Z1507,Z2388,Z3467⟩,⟨Z671,Z1798,Z2583,Z3763⟩,⟨Z923,Z2009,(R u120 Z2890 120),Z923⟩⟩⟩,⟨⟨⟨Z35,Z989,(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨(R Z294 u69 69),(R Z1229 u96 96),(R Z2275 u124 124),(R Z3263 u123 123)⟩,⟨Z502,(R u32 Z1563 32),Z2418,Z3586⟩,⟨Z753,Z1861,(R Z2646 u123 123),Z3833⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1066 85),Z2139,(R u57 Z2953 57)⟩,⟨Z346,(R u28 Z1302 28),Z2343,Z3325⟩,⟨Z566,Z1726,Z2458,Z3661⟩,⟨(R u32 Z789 32),(R u37 Z1913 37),Z2753,Z3883⟩⟩,⟨⟨Z159,(R u85 Z1112 85),Z2192,(R u121 Z3143 121)⟩,⟨Z429,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2370,Z3424⟩,⟨(R Z643 u5 5),(R Z1762 u97 97),Z2486,Z3718⟩,⟨Z816,(R u37 Z1972 37),Z2824,Z3972⟩⟩,⟨⟨Z185,(R u85 Z1170 85),Z2234,(R Z3210 u122 122)⟩,⟨Z478,(R u32 Z1515 32),Z2392,Z3501⟩,⟨Z700,Z1811,(R Z2591 u122 122),Z3778⟩,⟨Z927,Z2029,(R u120 Z2900 120),Z927⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1018,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨Z308,(R (R Z1256 u17 17) u27 27),(R u101 Z2313 101),(R u32 Z3274 32)⟩,⟨Z506,(R u91 Z1592 91),Z2425,Z3614⟩,⟨(R Z772 u75 75),Z1868,Z2663,Z3861⟩⟩,⟨⟨Z113,(R u21 Z1079 21),Z2143,(R u57 Z3010 57)⟩,⟨Z369,(R (R Z1337 u92 92) u122 122),Z2348,Z3331⟩,⟨Z606,Z1732,Z2462,Z3668⟩,⟨(R u32 Z793 32),(R u101 Z1933 101),(R (R Z2777 u53 53) u56 56),Z3897⟩⟩,⟨⟨Z172,(R u21 Z1133 21),(R Z2217 u123 123),Z3179⟩,⟨Z459,(R u85 Z1478 85),Z2374,Z3439⟩,⟨Z650,Z1771,(R u121 Z2516 121),Z3724⟩,⟨(R Z827 u96 96),(R u101 Z1986 101),(R u120 Z2838 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z190,(R u32 Z1187 32),Z2251,Z3234⟩,⟨Z486,Z1532,Z2400,Z3521⟩,⟨Z719,(R Z1815 u97 97),Z2606,Z3786⟩,⟨(R Z934 u81 81),Z2044,(R u120 Z2907 120),(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1036 u92 92),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨Z331,(R u121 (R u91 Z1274 91) 121),Z2330,(R u120 Z3298 120)⟩,⟨Z517,(R u91 Z1598 91),Z2430,Z3618⟩,⟨Z777,(R u101 Z1889 101),(R u120 Z2679 120),Z3874⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),(R Z2164 u122 122),(R u57 Z3106 57)⟩,⟨Z401,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2358,Z3340⟩,⟨(R (R Z615 u75 75) u92 92),Z1752,Z2471,Z3690⟩,⟨(R u32 Z797 32),(R u101 Z1938 101),(R u120 Z2793 120),Z3919⟩⟩,⟨⟨Z176,(R u21 Z1145 21),(R (R Z2222 u75 75) u123 123),Z3183⟩,⟨Z466,Z1496,Z2382,Z3454⟩,⟨(R Z665 u69 69),Z1782,Z2562,Z3758⟩,⟨(R Z904 u17 17),(R u101 Z1996 101),(R u120 Z2842 120),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1199 32),Z2258,Z3241⟩,⟨Z492,Z1544,Z2409,Z3547⟩,⟨Z723,Z1830,Z2620,Z3794⟩,⟨Z968,Z2048,(R u120 Z2911 120),Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z980 91),(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨Z291,(R u120 Z1221 120),(R Z2270 u124 124),(R Z3259 u123 123)⟩,⟨Z499,Z1553,Z2415,Z3566⟩,⟨Z748,Z1844,(R Z2642 u123 123),Z3823⟩⟩,⟨⟨Z87,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z336,Z1296,Z2340,Z3319⟩,⟨(R Z533 u27 27),Z1712,Z2435,Z3654⟩,⟨(R u32 Z785 32),(R u37 Z1907 37),Z2689,Z3880⟩⟩,⟨⟨Z148,(R u85 Z1109 85),Z2170,(R u121 Z3132 121)⟩,⟨Z406,(R u32 (R u28 Z1405 28) 32),Z2366,Z3395⟩,⟨Z621,Z1758,Z2483,Z3713⟩,⟨Z810,(R u37 Z1961 37),(R Z2804 u117 117),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z182,(R u85 Z1167 85),Z2228,(R Z3206 u122 122)⟩,⟨Z475,(R u32 Z1511 32),Z2389,Z3488⟩,⟨Z678,Z1799,Z2586,Z3764⟩,⟨Z924,Z2011,(R u120 Z2896 120),Z924⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z992,Z2059,(R u57 Z2924 57)⟩,⟨(R Z298 u69 69),Z1235,(R u37 Z2291 37),Z3264⟩,⟨Z503,Z1569,Z2420,Z3589⟩,⟨Z760,Z1865,Z2647,Z3835⟩⟩,⟨⟨(R u1 Z100 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2140,(R u57 Z2954 57)⟩,⟨(R Z349 u69 69),Z1313,Z2345,Z3326⟩,⟨Z587,Z1727,Z2459,Z3663⟩,⟨Z790,(R u37 Z1914 37),Z2770,Z3885⟩⟩,⟨⟨Z160,Z1128,Z2193,(R u121 Z3144 121)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2371,Z3428⟩,⟨Z645,(R Z1763 u97 97),Z2487,Z3719⟩,⟨Z818,(R u37 Z1974 37),Z2825,(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨Z186,(R u85 Z1171 85),Z2236,Z3211⟩,⟨Z479,(R u32 Z1516 32),Z2395,Z3505⟩,⟨Z708,(R Z1812 u97 97),(R Z2593 u122 122),Z3780⟩,⟨Z929,(R Z2034 u56 56),(R u120 Z2903 120),Z929⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1021,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨Z309,(R u121 (R u91 Z1265 91) 121),(R u101 Z2317 101),(R u32 Z3280 32)⟩,⟨Z507,Z1595,Z2426,Z3615⟩,⟨(R Z773 u75 75),Z1869,(R (R Z2672 u56 56) u60 60),Z3866⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1080 21),Z2156,(R u57 Z3011 57)⟩,⟨Z379,(R (R Z1338 u92 92) u122 122),Z2349,Z3333⟩,⟨(R (R Z612 u75 75) u92 92),Z1749,Z2466,Z3670⟩,⟨(R u32 Z794 32),(R u101 Z1934 101),(R u120 Z2790 120),Z3909⟩⟩,⟨⟨Z173,(R u21 Z1140 21),(R (R Z2219 u75 75) u123 123),Z3180⟩,⟨Z460,(R u85 Z1481 85),Z2375,Z3446⟩,⟨Z651,Z1773,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3742⟩,⟨Z883,(R u101 Z1987 101),(R u120 Z2839 120),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨Z258,(R u32 Z1190 32),Z2253,Z3235⟩,⟨Z488,Z1533,Z2401,Z3524⟩,⟨Z720,(R Z1817 u97 97),Z2615,Z3787⟩,⟨Z936,(R u120 Z2045 120),(R u120 Z2908 120),Z936⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1037 u92 92),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨Z332,(R u121 (R u91 Z1277 91) 121),Z2332,(R u120 Z3304 120)⟩,⟨Z519,Z1599,Z2431,Z3619⟩,⟨Z778,(R u101 Z1891 101),(R u120 Z2680 120),Z3875⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1104 85),(R Z2166 u122 122),(R u57 Z3111 57)⟩,⟨Z402,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2359,Z3341⟩,⟨(R (R Z616 u75 75) u92 92),Z1753,Z2472,Z3707⟩,⟨Z804,Z1957,(R u120 Z2794 120),Z3931⟩⟩,⟨⟨Z177,(R u85 Z1156 85),Z2223,Z3184⟩,⟨Z469,Z1500,Z2383,Z3458⟩,⟨(R Z668 u69 69),Z1785,Z2563,Z3759⟩,⟨Z920,(R u101 Z1997 101),Z2849,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z284,(R Z1205 u56 56),Z2260,Z3246⟩,⟨Z495,Z1545,Z2411,Z3550⟩,⟨Z724,Z1839,Z2627,Z3810⟩,⟨Z969,(R u120 Z2049 120),(R u57 Z2914 57),Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z982 91),(R u120 Z2054 120),(R u57 Z2921 57)⟩,⟨Z292,(R u120 Z1224 120),(R Z2273 u124 124),(R Z3260 u123 123)⟩,⟨Z500,(R u32 Z1557 32),Z2416,Z3569⟩,⟨Z749,Z1853,(R Z2644 u123 123),Z3825⟩⟩,⟨⟨Z88,(R u85 Z1060 85),Z2117,(R u57 Z2951 57)⟩,⟨Z343,(R u28 Z1299 28),Z2341,Z3321⟩,⟨(R Z536 u27 27),Z1723,Z2456,Z3656⟩,⟨Z786,(R u37 Z1909 37),(R u120 Z2692 120),Z3881⟩⟩,⟨⟨Z150,(R u85 Z1110 85),Z2188,(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),(R u32 (R u28 Z1406 28) 32),Z2367,Z3410⟩,⟨Z622,(R Z1760 u97 97),Z2484,Z3715⟩,⟨Z812,(R u37 Z1962 37),Z2806,Z3960⟩⟩,⟨⟨Z183,(R u85 Z1168 85),Z2230,(R Z3207 u122 122)⟩,⟨Z476,(R u32 Z1512 32),Z2390,Z3491⟩,⟨Z694,Z1800,(R Z2588 u122 122),Z3775⟩,⟨Z925,Z2016,(R u120 Z2897 120),Z925⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u28 Z1000 28),Z2064,(R u57 Z2925 57)⟩,⟨Z300,(R u57 Z1242 57),(R u101 Z2304 101),Z3267⟩,⟨Z504,Z1573,Z2421,Z3591⟩,⟨Z766,Z1866,Z2650,Z3840⟩⟩,⟨⟨(R u1 Z102 1),Z1076,Z2141,(R u57 Z2955 57)⟩,⟨(R Z352 u69 69),Z1331,Z2346,Z3327⟩,⟨Z602,Z1728,Z2460,Z3665⟩,⟨(R u32 Z791 32),(R u37 Z1915 37),Z2771,Z3886⟩⟩,⟨⟨Z161,Z1129,Z2194,Z3158⟩,⟨(R u65 Z441 65),Z1470,Z2372,Z3432⟩,⟨Z647,Z1765,Z2488,Z3721⟩,⟨Z821,Z1983,(R (R Z2829 u53 53) u56 56),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z187,Z1180,Z2238,Z3232⟩,⟨Z480,Z1518,Z2398,Z3517⟩,⟨Z709,(R Z1813 u97 97),Z2594,Z3782⟩,⟨(R Z930 u81 81),Z2042,(R u120 Z2905 120),(R Z930 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1025,(R u57 Z2076 57),(R u57 Z2929 57)⟩,⟨Z320,(R u121 Z1268 121),Z2325,(R u120 Z3292 120)⟩,⟨Z510,(R u91 Z1596 91),Z2427,Z3616⟩,⟨(R Z775 u75 75),Z1870,(R u120 Z2674 120),Z3868⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1082 21),Z2158,(R u57 Z3013 57)⟩,⟨Z399,(R Z1339 u122 122),Z2354,Z3337⟩,⟨(R Z613 u75 75),Z1750,Z2467,Z3680⟩,⟨Z795,(R u101 Z1936 101),(R u120 Z2791 120),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z174,(R u21 Z1142 21),(R (R Z2220 u75 75) u123 123),Z3181⟩,⟨Z463,(R u85 Z1487 85),Z2376,Z3447⟩,⟨Z654,Z1774,Z2541,Z3752⟩,⟨Z901,(R u101 Z1988 101),(R u120 Z2840 120),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z261,(R u32 Z1193 32),Z2254,Z3236⟩,⟨Z489,Z1536,Z2402,Z3525⟩,⟨Z721,Z1818,Z2616,Z3789⟩,⟨(R (R Z957 u17 17) u27 27),Z2046,(R u120 Z2909 120),(R (R Z957 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1039 u92 92),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨Z333,(R u121 Z1280 121),Z2335,(R (R Z3313 u96 96) u124 124)⟩,⟨Z521,(R Z1603 u96 96),Z2432,Z3620⟩,⟨(R u32 Z780 32),(R u101 Z1895 101),Z2683,Z3876⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R Z2167 u122 122),(R u57 Z3112 57)⟩,⟨Z403,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2361,Z3351⟩,⟨(R Z617 u92 92),Z1754,Z2473,Z3708⟩,⟨Z805,Z1958,(R u120 Z2795 120),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z178,(R u85 Z1157 85),Z2224,Z3200⟩,⟨Z470,(R u32 Z1501 32),Z2385,Z3460⟩,⟨(R Z669 u69 69),Z1796,Z2565,Z3760⟩,⟨Z921,(R u101 Z1998 101),(R Z2858 u117 117),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z287,(R u120 Z1215 120),Z2262,Z3247⟩,⟨Z496,Z1546,Z2412,Z3557⟩,⟨Z737,Z1840,Z2632,Z3811⟩,⟨(R u91 Z970 91),Z2050,(R u57 Z2915 57),(R u91 Z970 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
