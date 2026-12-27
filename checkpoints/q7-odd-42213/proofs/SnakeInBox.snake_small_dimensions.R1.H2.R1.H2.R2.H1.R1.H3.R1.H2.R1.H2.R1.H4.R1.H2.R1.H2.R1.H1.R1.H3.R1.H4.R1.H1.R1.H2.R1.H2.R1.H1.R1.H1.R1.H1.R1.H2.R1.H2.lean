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
private def s1977853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436513382) (lf 57349) (lf 57349)) (lf 97318524493969) (lf 6510288969) (lf 8523800663)) (node (lf 918828892453707908) (lf 1056829) (lf 9298167940976811278492) (lf 3227907)) (node (lf 10404369013426501148690) (lf 110514274869385) (lf 1859683) (lf 3178845)) (node (lf 125906229436549) (lf 12396576851988690042896) (lf 15906676909) (lf 1376408))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 103366241173668) (lf 8255168603) (lf 9372081034554964132026)) (node (lf 7674638256168252850316) (lf 46734143692805) (lf 52232641437727) (lf 3326235)) (node (lf 103914654638229) (lf 12175328519692063703106) (lf 1044961022799544484) (lf 3424615)) (node (lf 97318121824421) (lf 5839167571) (lf 17114718415) (lf 12080873500))) (node (node (node (lf 2617434119) (lf 123159530176596) (lf 2617434119) (lf 2617434119)) (lf 9224227824150620029082) (lf 51133398294557) (lf 69826438225983)) (node (lf 1243008891726479364) (lf 8412634141899923931268) (lf 122609976598687) (lf 3522881)) (node (lf 999903581619609754) (lf 7315628109) (lf 1908841) (lf 3424633)) (node (lf 128655344124076) (lf 102762974708232082422267924) (lf 1153052362329948336) (lf 117658348077086))) (node (node (node (lf 92919001325701) (lf 15772450916) (lf 92919001325701) (lf 92919001325701)) (lf 1564735) (lf 139103053766869) (lf 8658083965)) (node (lf 117110136283269) (lf 118210990497927) (lf 123710025212065) (lf 3342667)) (node (lf 123705863905425) (lf 5302181903) (lf 893035) (lf 3506559)) (node (lf 1433647) (lf 122610110881991) (lf 2056403) (lf 14228455508)))) (node (node (node (node (lf 548871) (lf 17047126142) (lf 548871) (lf 548871)) (lf 11879686313) (lf 123709622509721) (lf 2056315)) (node (lf 96217938927759) (lf 565315) (lf 53332690034775) (lf 3416479)) (node (lf 837756402579759250) (lf 128106595147913) (lf 1876069) (lf 3244383)) (node (lf 1368103) (lf 14027448465) (lf 139104127590605) (lf 13423018056))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 103366241058964) (lf 14832853203) (lf 114852675792889672658288700)) (node (lf 1543675923) (lf 97926681079912863791333380) (lf 140202833862875) (lf 3211559)) (node (lf 8117414157133615939732) (lf 1695939) (lf 61029942616135) (lf 3309933)) (node (lf 1044931881915957412) (lf 5839151123) (lf 9372022478413690945710) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 4094009373) (lf 53332555767837) (lf 115457138711704186097745982)) (node (lf 99516339626131) (lf 47834058006599) (lf 9371954918371161129118) (lf 3211591)) (node (lf 53328528793629) (lf 15906513101) (lf 7047258185) (lf 3539321)) (node (lf 7315234853) (lf 990910679573217428) (lf 958563) (lf 10604077086))) (node (node (node (lf 110511187435657) (lf 15772467302) (lf 110511187435657) (lf 110511187435657)) (lf 69823216705567) (lf 139103322218709) (lf 8658067553)) (node (lf 47830836371475) (lf 127008023044231) (lf 141302345490593) (lf 3391829)) (node (lf 319523) (lf 16040730831) (lf 1941739) (lf 11275468816)) (node (lf 7449600047) (lf 122060287959238) (lf 1728691) (lf 15436415078)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (lf 1378133375235407890) (lf 119311307448473) (lf 8523833435)) (node (lf 927837191354310790) (lf 1614019) (lf 69825498701911) (lf 3326221)) (node (lf 33537319477275) (lf 7969930299079227113608) (lf 107598678058756990325784612) (lf 3440993)) (node (lf 127005338443943) (lf 15101206733) (lf 69826438291535) (lf 15302066276))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 1556646) (lf 16846151899) (lf 139104127525053)) (node (lf 3422740499) (lf 112713432342661) (lf 123710025162911) (lf 3162411)) (node (lf 52229017165847) (lf 1925339) (lf 108203214755541699262988326) (lf 3285391)) (node (lf 1044931881915941000) (lf 14698602707) (lf 17248919785) (lf 15771861020))) (node (node (node (lf 40133315338245) (lf 125359358771296) (lf 40133315338245) (lf 40133315338245)) (lf 139100906021045) (lf 51132995575837) (lf 1153061709118554334)) (node (lf 99516339658901) (lf 56630687948871) (lf 53332689952801) (lf 3424585)) (node (lf 6509830173) (lf 15906611405) (lf 15638257833) (lf 3391869)) (node (lf 11879686309) (lf 1761367) (lf 974931) (lf 1376291))) (node (node (node (lf 15944059559941) (lf 16913358972) (lf 15944059559941) (lf 15944059559941)) (lf 12819226783) (lf 139103322218653) (lf 17249067261)) (node (lf 87971199090824) (lf 8486466154191170060422) (lf 141302345441441) (lf 3539285)) (node (lf 99517413531813) (lf 16040845519) (lf 1941613) (lf 109960827043856)) (node (lf 12819226791) (lf 48934106603593) (lf 958549) (lf 17047027838)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 1008925627771322520) (lf 16980598971)) (node (lf 114910844690577) (lf 1613893) (lf 69825498701855) (lf 3227927)) (node (lf 85837127663781805736280076) (lf 8560262142083443753096) (lf 130307766132901) (lf 3391845)) (node (lf 11745419399) (lf 14027399313) (lf 13503584176538449985582) (lf 16912679036))) (node (node (node (lf 13221798021) (lf 13422649416) (lf 13221798021) (lf 13221798021)) (lf 12685107379) (lf 53332555817045) (lf 1139548160517701820)) (node (lf 945853788618653843) (lf 125908377247941) (lf 140202699612375) (lf 3326251)) (node (lf 86441664369572614550798350) (lf 6241787981) (lf 1071984270166999206) (lf 3391859)) (node (lf 1925293) (lf 51132995510293) (lf 17248690353) (lf 12080889886))) (node (node (node (lf 110511187370119) (lf 138553498501216) (lf 110511187370119) (lf 110511187370119)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 1148555359906676926)) (node (lf 117110136316053) (lf 118211393167559) (lf 106390194929471084095471648) (lf 3195211)) (node (lf 88521357598865) (lf 6376005711) (lf 128108474212521) (lf 3359103)) (node (lf 11611185293) (lf 103366625961301253300994070) (lf 1007667) (lf 1474728))) (node (node (lf 95118293082253) (lf 1144019321196232862) (lf 139103053652125) (lf 141304291885280)) (node (lf 118757994471560) (lf 99135754527527676485877828) (lf 9445746397716005191840) (lf 3473751)) (node (lf 125906229469349) (lf 1712209) (lf 13429720636300764741676) (lf 139647641436176)) (node (lf 16040583343) (lf 5973401673) (lf 1040503) (lf 14228553812))))) (node (node (node (node (node (lf 155653) (lf 1474667) (lf 155653) (lf 155653)) (lf 11879702697) (lf 119311441764553) (lf 7986798679)) (node (lf 17043571204103) (lf 1056801) (lf 9298154428528259072156) (lf 3252619)) (node (lf 87421711769747) (lf 119311039013063) (lf 6913040483) (lf 3195229)) (node (lf 810742502202318980) (lf 123709085573321) (lf 16980484301) (lf 1474712))) (node (node (node (lf 1409392645) (lf 1925187) (lf 1409392645) (lf 1409392645)) (lf 103366241173652) (lf 6376087579) (lf 2072701)) (node (lf 7674638256168252850312) (lf 55530236715013) (lf 69825364418591) (lf 3522845)) (node (lf 121506840682645) (lf 1695949) (lf 1062975421309026468) (lf 3457383)) (node (lf 92919941079177) (lf 6107603027) (lf 17114718383) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 125358553464916) (lf 4764917767) (lf 4764917767)) (lf 1548349) (lf 68725718605853) (lf 115457138711704186634747998)) (node (lf 86321931657363) (lf 8412670170696942895236) (lf 140202699579551) (lf 3547567)) (node (lf 999903581619609742) (lf 7315496973) (lf 7047274597) (lf 3449251)) (node (lf 1417261) (lf 102762974726248130400518164) (lf 1153052362061512880) (lf 123155906297886))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 8523341883) (lf 121510733455517) (lf 8658083937)) (node (lf 6641530511650192507012) (lf 127007083520135) (lf 123710025179345) (lf 3178833)) (node (lf 725166411895472272) (lf 7449862223) (lf 909419) (lf 3539327)) (node (lf 3288719399) (lf 999917878962176198) (lf 2056371) (lf 14362673238)))) (node (node (node (node (lf 548883) (lf 13422362691) (lf 548883) (lf 548883)) (lf 11879653521) (lf 119311441666201) (lf 8523849851)) (node (lf 113810124972175) (lf 581699) (lf 69825498701915) (lf 3449251)) (node (lf 981871590655615122) (lf 128107668906181) (lf 59930162520133) (lf 3318163)) (node (lf 1324083581831888902) (lf 123709085556937) (lf 139104127590573) (lf 14228324436))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (lf 12752142502) (lf 16846135515) (lf 114852675792889672121417788)) (node (lf 1812111379) (lf 97926681115943859833552900) (lf 123710025195679) (lf 3227943)) (node (lf 8117414155484147122316) (lf 1794255) (lf 61029808365639) (lf 3342701)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 17248936173) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 8389107757) (lf 53332555702301) (lf 115457138711701987074490430)) (node (lf 117108525670547) (lf 56630151028807) (lf 9371950412022486253726) (lf 3227975)) (node (lf 53328528793617) (lf 14832738501) (lf 15638257893) (lf 3187075)) (node (lf 7315365933) (lf 972894631594852500) (lf 958547) (lf 15771877406))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 12819325087) (lf 123709890928797) (lf 1056893)) (node (lf 47830836371463) (lf 8486466157489772093634) (lf 123709890961617) (lf 3424597)) (node (lf 417827) (lf 14966972615) (lf 1958123) (lf 12080775184)) (node (lf 11879702695) (lf 122060220809414) (lf 137454121795762) (lf 1376363)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 1482931) (lf 123709622395033) (lf 8523833403)) (node (lf 44533509398543) (lf 1630403) (lf 53332690001951) (lf 3178773)) (node (lf 51129237069845) (lf 8560226109437932765320) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 11342766215) (lf 14027432081) (lf 69826438291503) (lf 15436284006))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 12752142502) (lf 14967070875) (lf 1153060609606910172)) (node (lf 10403094675) (lf 125908377215173) (lf 140202833862863) (lf 3195179)) (node (lf 52231030431767) (lf 1053962173398220994) (lf 108203214782563847118569510) (lf 3309935)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 15906709713) (lf 138548935098396))) (node (node (node (lf 1188959098322862084) (lf 126458870415456) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 139100906021021) (lf 68725718556701) (lf 1153061709118554302)) (node (lf 117108525703317) (lf 56630687883271) (lf 106390194929471084095537232) (lf 3457353)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 128108608430249) (lf 3416479)) (node (lf 12685025453) (lf 52232641470535) (lf 974899) (lf 1474595))) (node (node (node (lf 42333143965709) (lf 17046683755) (lf 42333143965709) (lf 42333143965709)) (lf 17114325167) (lf 139103053717709) (lf 141304359002337)) (node (lf 972865490711117960) (lf 8486466157489704943750) (lf 141302345375905) (lf 3359063)) (node (lf 95119098552453) (lf 14966972559) (lf 68726792429645) (lf 125353990062096)) (node (lf 11745419407) (lf 5973401685) (lf 8389566565) (lf 1474627)))) (node (node (node (node (lf 106662426886276) (lf 15301640259) (lf 106662426886276) (lf 106662426886276)) (lf 1466515) (lf 1794139) (lf 17114816731)) (node (lf 6493974569610265067656) (lf 46734412161093) (lf 69825364451415) (lf 3277079)) (node (lf 85837127663780156267462668) (lf 745549) (lf 130307497435301) (lf 3457381)) (node (lf 15503581351) (lf 15101206673) (lf 17114718439) (lf 17046896766))) (node (node (node (lf 1105927) (lf 15772221512) (lf 1105927) (lf 1105927)) (lf 12819325107) (lf 68725987057755) (lf 1153060608667254972)) (node (lf 1220629) (lf 125907840311429) (lf 122610245099679) (lf 3522861)) (node (lf 122608365609119) (lf 7315529805) (lf 1044962122311188646) (lf 3252619)) (node (lf 1532079) (lf 102762974726248130400632900) (lf 1153052362330144976) (lf 10603749406))) (node (node (node (lf 110512261111943) (lf 139653010145376) (lf 110512261111943) (lf 110512261111943)) (lf 139100905906333) (lf 123709890978005) (lf 2105473)) (node (lf 99516339626117) (lf 127007486189767) (lf 106390194929471083827036192) (lf 3244363)) (node (lf 123705863954585) (lf 7449747535) (lf 15638012073) (lf 3383707)) (node (lf 15906218149) (lf 103367511432038939215151126) (lf 811091) (lf 1376323))) (node (node (lf 112710479126669) (lf 4228358177) (lf 9298167940976811344076) (lf 3162371)) (node (lf 972865490711117960) (lf 99135754527523827993837576) (lf 9445746397716005126304) (lf 3490135)) (node (lf 125905424130181) (lf 53331750412361) (lf 13429788191944845393964) (lf 10470227996)) (node (lf 16040452239) (lf 53332287332425) (lf 974951) (lf 14362771542))))) (node (node (node (node (node (lf 548869) (lf 1925300) (lf 548869) (lf 548869)) (lf 11879702673) (lf 119311441764505) (lf 1056873)) (node (lf 87420906365063) (lf 11806492702015303843872) (lf 9298167940976408625308) (lf 3326211)) (node (lf 102815008792731) (lf 114912455614601) (lf 15504023779) (lf 3277149)) (node (lf 1026915284316102788) (lf 14027448521) (lf 16980484269) (lf 1245251))) (node (node (node (lf 2483134469) (lf 1925315) (lf 2483134469) (lf 2483134469)) (lf 99517749035156) (lf 104576584825608357357961242) (lf 114852675792889672658419804)) (node (lf 7674638256168252833928) (lf 55531042086981) (lf 105785658228184424664121374) (lf 3522847)) (node (lf 6936696433977169445004) (lf 1679555) (lf 1062977070777794724) (lf 3506535)) (node (lf 128104984289445) (lf 5704933395) (lf 16040714415) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 15772319828) (lf 11208302727) (lf 11208302727)) (lf 8389107771) (lf 53332555767885) (lf 115457138711704186634747966)) (node (lf 99516071190675) (lf 8412670172895966150788) (lf 140202699514015) (lf 3178821)) (node (lf 1318945) (lf 14027432133) (lf 57731273498697) (lf 3473785)) (node (lf 7315267629) (lf 121510330671253) (lf 1153051262549885104) (lf 125354929586206))) (node (node (node (lf 110512261111941) (lf 139653278580836) (lf 110512261111941) (lf 110512261111941)) (lf 8523341871) (lf 139103053766813) (lf 1056895)) (node (lf 7822122132367603810436) (lf 127008023109831) (lf 123710025179297) (lf 3211601)) (node (lf 1008894837821505680) (lf 14027448519) (lf 876643) (lf 85771570872336)) (node (lf 7449485359) (lf 122060287959250) (lf 1859795) (lf 15033761888)))) (node (node (node (node (lf 9518817198302440767492) (lf 13423370312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 797232803100295312) (lf 123709622493385) (lf 8389615707)) (node (lf 927837190414786694) (lf 680003) (lf 53332690034719) (lf 3383707)) (node (lf 981886983952629915) (lf 119310502109321) (lf 107598678076773038304280644) (lf 3375457)) (node (lf 11745435815) (lf 14027432137) (lf 9298226494919463764140) (lf 14362542166))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 1556658) (lf 14832853147) (lf 114852675792886373586534460)) (node (lf 3422724115) (lf 117111747322053) (lf 123710025162959) (lf 3309863)) (node (lf 8117414157133615890572) (lf 1925327) (lf 108203214782563847118798918) (lf 3211631)) (node (lf 1044928033423917192) (lf 14698586323) (lf 16040960209) (lf 125354795368476))) (node (node (node (lf 891803995215036551) (lf 138552827412566) (lf 891803995215036551) (lf 891803995215036551)) (lf 8389107741) (lf 68725987057693) (lf 140204578693311)) (node (lf 117110136283283) (lf 56630687899719) (lf 1843297) (lf 3375433)) (node (lf 6509830175) (lf 15906480325) (lf 128108608659625) (lf 3219847)) (node (lf 7315234829) (lf 990909030104334484) (lf 1007735) (lf 138549069316126))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 17114325179) (lf 139103322218701) (lf 8658067553)) (node (lf 1252017190627065862) (lf 7896134315035445444742) (lf 141302345474257) (lf 3473749)) (node (lf 1351717) (lf 16040714439) (lf 1925347) (lf 9664225296)) (node (lf 12819243183) (lf 1777753) (lf 1024117) (lf 1925288)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 1008925627905638600) (lf 17114833147)) (node (lf 44533509398537) (lf 1728707) (lf 69825498701903) (lf 3326229)) (node (lf 51129505521685) (lf 8560262138234951729288) (lf 130307497681061) (lf 3514795)) (node (lf 15503532199) (lf 15101206729) (lf 69826438094895) (lf 1245291))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (lf 4228341811) (lf 9224371956933029675162) (lf 1153060609606910140)) (node (lf 12013707411) (lf 117111478853765) (lf 123710025097375) (lf 3244331)) (node (lf 86440483642843358226989070) (lf 1679437) (lf 131407143297191) (lf 3482023)) (node (lf 1433773) (lf 8043744303020015894674) (lf 17248919761) (lf 139648446742556))) (node (node (node (lf 84122371432583) (lf 15033262176) (lf 84122371432583) (lf 84122371432583)) (lf 103915996946589) (lf 68725718491165) (lf 1153061709118423230)) (node (lf 99516071190661) (lf 98531217785703672605851654) (lf 106389051217826615441096736) (lf 3490121)) (node (lf 88521357631641) (lf 1695823) (lf 15638241481) (lf 3441021)) (node (lf 15906250925) (lf 52232641372183) (lf 1007715) (lf 1597475))) (node (node (node (lf 9887797121270329483268) (lf 17047576702) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 17114325151) (lf 121510330736797) (lf 17249067233)) (node (lf 118757994471572) (lf 1646665) (lf 9445746397716005191888) (lf 3408215)) (node (lf 125905692598437) (lf 16040714383) (lf 68726792429613) (lf 126453501706256)) (node (lf 16040452263) (lf 53332287348809) (lf 8389566549) (lf 1597620)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 103915996995749) (lf 6376104027) (lf 17114816699)) (node (lf 7674566190327676371080) (lf 55530505183301) (lf 52232909938719) (lf 3326231)) (node (lf 85837127663781805736230924) (lf 647235) (lf 1062977070778040516) (lf 3359079)) (node (lf 15503515783) (lf 8265082710607389065360) (lf 16040911055) (lf 86871887822876))) (node (node (node (lf 1543577607) (lf 138551887888456) (lf 1543577607) (lf 1543577607)) (lf 12819325083) (lf 53332555816989) (lf 2089087)) (node (lf 46731190509587) (lf 125908377182341) (lf 140202699612319) (lf 3309875)) (node (lf 122608365592719) (lf 6241755205) (lf 1071984270166769830) (lf 3375481)) (node (lf 1925295) (lf 102762089264516544363790356) (lf 1153052362330144944) (lf 13087522846))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 851282596235411612) (lf 139103322218715) (lf 8658083965)) (node (lf 117108525670533) (lf 113812943986823) (lf 106390194929469984315408416) (lf 3260747)) (node (lf 88521223381137) (lf 6375989319) (lf 1049465172316979368) (lf 3408255)) (node (lf 12684992653) (lf 103367511405016791359471638) (lf 111830139851395718072385586) (lf 1597608))) (node (node (lf 112710479093893) (lf 516129) (lf 8265136760400524181660) (lf 3187075)) (node (lf 17044376608787) (lf 99135754527527676485877768) (lf 9445746397715736690848) (lf 3539287)) (node (lf 99517413499013) (lf 53331750395977) (lf 16980484325) (lf 10604445726)) (node (lf 1450033) (lf 6510288981) (lf 974935) (lf 15033860192))))) (node (node (node (node (node (lf 155655) (lf 16912908412) (lf 155655) (lf 155655)) (lf 97318390276241) (lf 123709622509769) (lf 13872528069060857757784)) (node (lf 113809185431687) (lf 1597507) (lf 1826911) (lf 3350935)) (node (lf 120407194837147) (lf 119310502125705) (lf 1053968771944571074) (lf 3211615)) (node (lf 1026919682631049348) (lf 15101206735) (lf 15906480301) (lf 1597592))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 846776247694688404) (lf 14967087323) (lf 114852675792889672658419772)) (node (lf 1204243) (lf 55531042021381) (lf 123710025195735) (lf 3326245)) (node (lf 8117288054694580748428) (lf 1794253) (lf 1892455) (lf 3178861)) (node (lf 792726454291169416) (lf 6107619411) (lf 140203773452463) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 68723570860061) (lf 68725987057749) (lf 115457138711704186634616894)) (node (lf 117108257235091) (lf 1630279) (lf 8265145767599913156766) (lf 3227973)) (node (lf 2214846493) (lf 14832771277) (lf 7047274569) (lf 3506553)) (node (lf 4094009381) (lf 990910679573217476) (lf 1007733) (lf 126454441230366))) (node (node (node (lf 92919001391241) (lf 15435915366) (lf 92919001391241) (lf 92919001391241)) (lf 8523341855) (lf 123709890928845) (lf 8658083937)) (node (lf 7822230220957683957892) (lf 118211393151111) (lf 123710025113761) (lf 3375445)) (node (lf 303139) (lf 14966989007) (lf 1007723) (lf 86871082516496)) (node (lf 7449468967) (lf 118761685926086) (lf 1859763) (lf 15302197348)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 123709622493337) (lf 8389615675)) (node (lf 927837191354318991) (lf 811075) (lf 53332690001999) (lf 3293449)) (node (lf 1286173) (lf 8560262142083443769540) (lf 107598678076773038304280612) (lf 3408225)) (node (lf 96218610196615) (lf 114912724066449) (lf 1957999) (lf 15033630816))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 1458342) (lf 14967070931) (lf 141304224522429)) (node (lf 1812127763) (lf 125907840344261) (lf 140202833862871) (lf 3326247)) (node (lf 1302559) (lf 1794243) (lf 108203214782563847118798886) (lf 3260783)) (node (lf 1044931881915957384) (lf 14295916691) (lf 17248936145) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 103916399665309) (lf 68725718556749) (lf 140203773386943)) (node (lf 86321931657349) (lf 47833655336967) (lf 53332690051153) (lf 3408201)) (node (lf 53328528777233) (lf 13758931085) (lf 15638257865) (lf 3375485)) (node (lf 90673421238059478307602444) (lf 990910679573102740) (lf 974947) (lf 139648580960286))) (node (node (node (lf 1155085) (lf 16912449643) (lf 1155085) (lf 1155085)) (lf 140200551866527) (lf 123709890863261) (lf 1056865)) (node (lf 88520954912905) (lf 8486430125394151096454) (lf 123709890896033) (lf 3490133)) (node (lf 1315075282931302404) (lf 13893165199) (lf 2056427) (lf 13087408144)) (node (lf 16040468655) (lf 53332287348821) (lf 958565) (lf 16912810108)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 1008925627905638552) (lf 16980599003)) (node (lf 114908697059469) (lf 1859779) (lf 53332689936415) (lf 3211543)) (node (lf 85837127663781805736280084) (lf 8560262142083443769480) (lf 125909316706469) (lf 3375461)) (node (lf 127004935774343) (lf 123709085524113) (lf 13503516619794991923246) (lf 1925272))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (lf 12819341499) (lf 1810525) (lf 1153060609606779068)) (node (lf 14161191059) (lf 125907571875973) (lf 140202833862815) (lf 3309867)) (node (lf 86441664234464075638292494) (lf 5436448837) (lf 1071984270166999238) (lf 3359091)) (node (lf 1532077) (lf 1744981) (lf 15906513073) (lf 11275583518))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 139100905971885) (lf 105181121531399715726917660) (lf 1153061708313116862)) (node (lf 117108257235077) (lf 98531217821735768159698950) (lf 106390194929471084095537184) (lf 3162443)) (node (lf 123705863954589) (lf 5436465223) (lf 15638241449) (lf 3506557)) (node (lf 12684992677) (lf 103367511432038939215151174) (lf 1007699) (lf 1925155))) (node (node (node (lf 86321394720901) (lf 139654889193596) (lf 86321394720901) (lf 86321394720901)) (lf 140200551768223) (lf 139103053717661) (lf 17249050849)) (node (lf 118757524668552) (lf 44535120453701) (lf 8302034753247350751392) (lf 3424599)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 13429788191944845590604) (lf 15771762704)) (node (lf 12819226767) (lf 6510288983) (lf 7852564565) (lf 13423247432)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 103915996881045) (lf 8255152219) (lf 16846119099)) (node (lf 7674638247921714299016) (lf 55531042054213) (lf 69825364418639) (lf 3277083)) (node (lf 88521223397525) (lf 745539) (lf 1062977070778040484) (lf 3408231)) (node (lf 1035923583082487942) (lf 1728595) (lf 16040911023) (lf 11275567132))) (node (node (node (lf 2617319431) (lf 139651399532616) (lf 2617319431) (lf 2617319431)) (lf 16845889723) (lf 68725718605909) (lf 69827243663423)) (node (lf 46731190509573) (lf 7822338331541218279556) (lf 140202699579599) (lf 3350935)) (node (lf 999887088878043278) (lf 7315497029) (lf 1071983720075411622) (lf 3408249)) (node (lf 1925307) (lf 102762974726248130400632852) (lf 1071986469257216176) (lf 109961766567966))) (node (node (node (lf 92918464454789) (lf 15301697636) (lf 92918464454789) (lf 92918464454789)) (lf 1135011022429847708) (lf 123709890977949) (lf 70927023841377)) (node (lf 117110136348821) (lf 127008023060679) (lf 123710025212121) (lf 3293515)) (node (lf 123705863938201) (lf 7449731143) (lf 1925227) (lf 3441023)) (node (lf 15906349229) (lf 103367511432038939215052822) (lf 2056419) (lf 13423149128))) (node (node (lf 918828891648401540) (lf 1056831) (lf 9298167940976811344028) (lf 3195139)) (node (lf 10404369013426366930962) (lf 99135754527527676485861384) (lf 9445746396616225063072) (lf 3440987)) (node (lf 125906229502117) (lf 53331750363153) (lf 15906676941) (lf 1245219)) (node (lf 3288702993) (lf 5973385289) (lf 8523800679) (lf 15302295652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e616683f507ad 0x21ee168848f07ad 0x36c0be82550451 0x21f6109822c82fb) (w 0x21fe06d81770451 0xf6a440c60b0c8d 0x175c32348838742 0x1d4c38c48858ba2)) (q (w 0xf7c2e883d8910f 0xf7e3ad86f287b3 0x1d4c3a846cd8d9a 0x8ca445c70f1113) (w 0x9cc329888d83ea 0x7ee0fd808c911f 0x27a448c5e70a71 0x21e1998081010e))) (q (q (w 0xb0204fc5e10ca1 0xf1c1e4857d006e 0x224e1d686170c66 0x47e08f80b30211) (w 0x225625a84ab0665 0x225e31985e10791 0x1d6244cc6150c65 0x191c3a7889b8eb6)) (q (w 0x182c30084a30c52 0x12b416c83e8913b 0x38415a83ca913f 0x201c2be87fe9143) (w 0x22960ad80f89147 0x1fe2453c5030a59 0x1cf2454c7f70822 0xf22455c7590eb6)))) (q (q (q (w 0x1d6c37348ad81b2 0x2262458c6f3115f 0xe5427a48b38afa 0x1f8420787e4916b) (w 0x22e630a8636916f 0x1d6445dc75b0e19 0xf5c45883c0917b 0x22fe1d085f107e6)) (q (w 0x1cde34687370bb9 0x230633783f709b5 0x18da461c6650c8d 0x2316339861504ae) (w 0x231e41984111081 0x231c209840f105d 0x232626183e4918f 0x1ee43fc88090756))) (q (q (w 0x9d411848cb8ff6 0x233e0ce87e8919b 0x8b2468c5db0a21 0x1d4c37448d384ea) (w 0x147246bc70f11ab 0x234c3cd48d98afa 0x22ec37948db8efa 0x14ea46ec3d71177)) (q (w 0x1c5438948df832a 0x238616f83e68e27 0xf92375c7430dd5 0x150418b48e38962) (w 0xf0c46b84d491cb 0xf1a26ac5f107fa 0x104c42d48e7855a 0x185431a48e9907e))))) (q (q (q (q (w 0x23b617083e891d7 0x5c40bc88610381 0x22fe2fe88be91df 0x22e2478c4af11d9) (w 0x150c42848b98ce6 0x23d61ca831691e7 0x1ea234bc69701d9 0xf3a3d4c7a101b2)) (q (w 0x55409f48f7855a 0x23ee1ca84fe91f3 0x23f63d384130f55 0x23fe3f080d90fb1) (w 0x240641780d90fed 0x3da481c5d50a21 0x364423490581b2 0x1c2c36f49079012))) (q (q (w 0x1ade0d983210d6e 0x88a484c193045d 0x8a2485c0cd042e 0x172c1e1490d82e2) (w 0x1a1c35c43bd877a 0xeac1e443c38366 0x243e02581ac8d73 0x8b2488c1930461)) (q (w 0x64c02649138436 0x245e12c8636922b 0x3ca48cc6190381 0x1cec34c491b82aa) (w 0x34406987f8923b 0x11dc1e447a98f52 0x24861098222923f 0x248e18a8345062d)))) (q (q (q (w 0x1a6634c873b0e11 0x70234ec6870d39 0x160c31d470983a2 0x1cd4376492588f2) (w 0x86c00d49278e36 0x24ae0ca853c9253 0x8c2496c2590445 0x9b40e0492f831a)) (q (w 0x1bbe38a86ee9263 0x1f0a499c4e90c6d 0x1d0249ac15f02aa 0x235439f49378e86) (w 0x24ee25388ec9273 0xfa249ec15f01e5 0x1d6c38e493f8962 0x1d6e30886468e3b))) (q (q (w 0x10d24a0c5e9045d 0x12dc27e49438c2e 0x65c0d7494582b6 0x11c448b49478aa6) (w 0x252e1b685a89293 0x8ba4a6c34d0b75 0x24a60ca82e31252 0x6c24a7c9390c0d)) (q (w 0x8242e249518412 0x6a4aac58512a7 0x84c49647bd8f7a 0x255e3a18754925b) (w 0x3da4acc5cd0c51 0x33c07d495b8176 0x257e159852092bb 0xc6230fc61f0bd5)))))) (q (q (q (q (q (w 0x1d0c37b4961871a 0x25961eb875f12c7 0x1b4638887430da1 0x1a024b3c6150ca1) (w 0x3435a89698e76 0x94412b81c092d7 0x1b6a4b7c22312db 0x25a6190800d12d2)) (q (w 0x18a24b8c5e30cb1 0x1cec36d488b9116 0x25d6109822492e7 0x18044bbc49107ad) (w 0x1ba43a986ce92f3 0x119421a46cf85f2 0x162428e497b820e 0x94c12d81c092fb))) (q (q (w 0x25fe45e864684a7 0x1432342c6870d09 0x1ba438c83bb0bb6 0x75c0e046878d12) (w 0x21f4112822304d6 0x1c5437d47198426 0x2606064892c8df7 0x22024c1c2190381)) (q (w 0x1d7c26b862904f6 0x1a34345870d0e9e 0x18041eb86f30dee 0x111c2fa860b0742) (w 0x1a2e46e84d684f7 0xefa346c57f0a39 0x222c26b46f38742 0x170c0ea85ba8def)))) (q (q (q (w 0x22ee45d84d69117 0x16362dd888b0b19 0x1b5246ec61d0381 0xa7c1dd46d58e2a) (w 0x1bae37587548e2b 0x1a0634186810019 0x18041df88b112ed 0xec430f46838742)) (q (w 0x1fdc14f87fe8c3f 0x22c619f86248eab 0x25de0cd89830459 0x8824c2c0390585) (w 0xdfc3b549878426 0x262e0c881c09313 0x6ca4c6c2610c89 0x5fc4c3496b92d6))) (q (q (w 0x1ad635a81b2931f 0x8a236dc6db0641 0x7024c8c51102da 0x18a2127c255049e) (w 0x1ba43a883bb0bae 0x176c4c846898d12 0x12f408384348ea3 0xd411144bd8c36)) (q (w 0x264e0eb82229323 0x1b4a4cac02b0361 0x162c28f46d38e6a 0x26662ec8646932f) (w 0x324cdc4450775 0x135a33dc67d0cf6 0x124413d467d8892 0x23762b788dc84f7))))) (q (q (q (q (w 0x1edc4cec27510f9 0x25e24d0c7f1133f 0x194a45dc4911176 0xe844bc49a38c2a) (w 0x25be109896e934b 0x19624d3c2bd0a41 0x12443f849a984ea 0x86c2f549ab8fc6)) (q (w 0x40c05c49ad875e 0x32e1d7821b0196 0x1bda4d7c0670145 0xeac1f249b1829a) (w 0x26d602780f09367 0x234a4dbc06d01f5 0x97a4b8c27512e2 0x82c4d749b983ae))) (q (q (w 0x26ee25884f6935f 0x191a4dec3b30bd5 0x18a24dfc4a304ce 0x84c11746eb8dd6) (w 0x270e04480a29383 0x9e24e2c453077d 0x261a4e3c1b5036e 0x129c1f149919322)) (q (w 0xecc1f349c98762 0x27362fb83c09397 0x6dc10a81850441 0x27463a9871e939f) (w 0x1ada4e9c04b045d 0x14c24eac5910b26 0xe5418c49d78bb6 0x276e01c818493b3)))) (q (q (q (w 0x67a366c6cd05f5 0x250411689dd83e2 0x274c4ee49df8bd2 0x27761f3822f045a) (w 0x35407d802d0449 0x278e2c7853293c3 0x1ee23acc8af0eb1 0x22563fa8805112a)) (q (w 0x1ba2391c7350e45 0x12b427e46e993a2 0x18c4ae48af870e 0x21dc25187cc92bb) (w 0x1cd438d484d909a 0x3e401580f48e37 0x88c11b89b88e6b 0x178c11149b9844a))) (q (q (w 0x10dc05d863713a3 0x1d024f2c3bb0782 0x1d06303862912ae 0x255e2f6860b0cba) (w 0xf644f3c3df0e79 0x27a61fc82cd0c0e 0xf6a455c8ab0c0d 0xfcc1d0860713ce)) (q (w 0x1974455888093cf 0xa6428848ab8bf2 0xac016822893d7 0x181c49c83be93db) (w 0x27be2be86349273 0x279a384c1ed0e11 0x3641e549e78bfa 0x27ce2be818493e3))))))) (q (q (q (q (q (q (w 0x19424fac5e70441 0x179c11249f78b36 0x27ee1d589f093f3 0xfa2342c6850019) (w 0x75429149fd895e 0x280630089be93ff 0x2272501c23704f1 0x24c244ec66104ce)) (q (w 0xb40c2493184e6 0x281e0c08224940b 0x1bae30586610dd5 0x8ba447c615111d) (w 0x2826109887d03e2 0x95c1288a0b8382 0x282e30c8a0a941b 0x27ce31a81db13e5))) (q (q (w 0x280a507c5030a5d 0x2712501c87d1412 0x17c41d083f3129e 0x264e4c982249423) (w 0xf92509c4a913ed 0x1cfc3034a15895e 0x28661308230942f 0x17f45084a1b8312)) (q (w 0x114c2fa889c9423 0x93444e4a1d849a 0x1b0c3604a1f88a6 0x1d8e3b182850d83) (w 0x9c411881f30285 0x2886498887c83e7 0x25b411088eb03b6 0x84c511c673111e)))) (q (q (q (w 0x289e2818530944b 0x1c645014a29859a 0x28ae10982231412 0x18a2514c6031451) (w 0x25b2516c60b0cc2 0x612517c213111e 0x28c611283cb0566 0x279a390c7430e41)) (q (w 0x17b445547438be2 0x279e28285369157 0xf5a519c02f0795 0x1b0c3524a35859a) (w 0x26fe30589be8d4b 0x195c32a85a311b9 0xc844b986c6946f 0x9bc32a46c78552))) (q (q (w 0x218a137c8dd0382 0x22024b9c83d053e 0x7640c24a398946 0xdd40fd4a3b8062) (w 0x18862b7862083f7 0xbca2d4c56b0b51 0xa4c17542f38526 0xbbe14982ee85d7)) (q (w 0xbb2283c2970a0d 0xa541da42ed8526 0xb1614882c4876b 0xb0215fc291057d) (w 0xa4416142c18522 0x227e203889e8587 0x252a178c29305e1 0xa444c2494b8ad6))))) (q (q (q (q (w 0x27ee20289fa930b 0x15ea2bbc5610aed 0x15842bc457b8ac2 0x5a60b4818a8af3) (w 0xaaa0b5c16b0421 0xa24154418b8512 0xaa614582d68423 0x5ba155c28b05a9)) (q (w 0x158c2cc416782ce 0xb562b1859682df 0x251a16bc40711e1 0xfbc4d2459780b6) (w 0x23c62a28a288b33 0x21ea43cc60310f1 0x17e4461487b8c06 0x251e2fa89c49187))) (q (q (w 0x255a4d2c601137d 0x180451c49578bf2 0x1a0e1f78682937f 0x224a13dc3ef04f5) (w 0xa4c4944893865e 0x271630189e89253 0x1c624eac56313a9 0x5c04347199412)) (q (w 0x3633f800c810f 0x6ca33fc6b10365 0x1aec0e741b38d66 0x5ae35e816a839f) (w 0xc82358c6d70641 0x1b7419046b38db2 0x1af636f83208d77 0x1092190c6e10641)))) (q (q (q (w 0x1ce42ee44258dfe 0x1b0c35145dd8ea6 0x73e36181ce8d47 0x1ac233fc74b0cfd) (w 0x1d3438146b18e96 0x363a6800c8d87 0x1aca0d9c74d0365 0x1cec35546b38e9a)) (q (w 0x1b2e39d86ca8d57 0x1aea36bc7310e5d 0x1c2c34746bb8e62 0x1af638586bc8d1f) (w 0x1a82353c6bf0d4d 0x1afc35746a18d7e 0x1a5635f86948d5f 0x6a348c6bf0d21))) (q (q (w 0xca400d46bf904a 0xa5614a801a8653 0x6a148c2910035 0xa1c00d46d98faa) (w 0xa4e149801a850f 0x6a14bc2970035 0xcbc00d4325864a 0x1b763ee801a865f)) (q (w 0x6a36fc81d0035 0x204400d46e1901a 0x1c0e414801a8dff 0x6a385c82d0035) (w 0x208400d472f902a 0x1ce63c3801a8e63 0x6a39dc8190035 0x1dbc00d474b8fea)))))) (q (q (q (q (q (w 0x6e3d2801a8e9b 0xcca00cc0190665 0x5c19940138026 0xcce33089a4802f) (w 0x8c213dc66704f5 0xc9c449466192ee 0x1dbe2a389c48ea7 0xa52043c00f010d)) (q (w 0x16843c3c0170026 0x148a04fc3af013e 0x12cc3c347a58ae2 0xeb42b48583013e) (w 0x11a41e48897075e 0xebc15a8294813f 0x1e1e23483c9079e 0xe542aa82b30631))) (q (q (w 0x8944c98a048fab 0xe5415b83188fbb 0x82412e47f58aaa 0x18ec31985c50c32) (w 0x16ea406c5570afa 0x5a408c57f0722 0x61a40ac4a90966 0x154c2cb81ad03a2)) (q (w 0x97c1114597832e 0x18762f1861d1326 0x20660bc82170449 0xc5a40ec9310459) (w 0x210a410c3950ab6 0x1ada412c5f10bde 0x14442b081c5067e 0xb3440041c58a1e)))) (q (q (q (w 0x166c2de48298fee 0x19ac403482d8aa2 0xb3c34048438c0e 0x224e1ed83d90752) (w 0x25de250849d0d79 0x2696432829f107d 0x84c4e2c1770449 0x1f142a487be93d3)) (q (w 0x19ac3328876940b 0x28e612687a09453 0x28f64a081930529 0x28fe259838709e9) (w 0xf3c45683af0521 0x290e2f787fe9483 0x29163fb85490ffd 0x6b4115826d0e11))) (q (q (w 0x166c2a88891035e 0x15444484a47832a 0x14e2525c59b1493 0x293e2cd8a4d832a) (w 0xf32528c5570a0a 0xd41104a538532 0x4b24e7c9cf042a 0x25a251dc2291476)) (q (w 0x1d421d2c3a50746 0x17dc1de83bb0176 0xfaa3a8c8d5110e 0x75448c4969890e) (w 0x19520eac63b0c6e 0x273c11149198c2a 0x122c3ad49cf842a 0x29562f083e68eb7))))) (q (q (q (q (w 0x11f252bc48d09ad 0x121c328435186a2 0xec44bd447d8b1e 0x2e24bdc6170976) (w 0x32408182170766 0x296e21c83ba94b3 0x295a245c48b09ad 0x22141df4a578872)) (q (w 0x1c3c38688d51136 0x186431b4a5d89ae 0x122e21e848a94bf 0x239a040c34f0101) (w 0x1dc0524a6188e6 0x4c00b870a94c7 0x9a43234a6590ea 0x299e20183c884d3))) (q (q (w 0x91c534c60f0c51 0xa3414483ba848f 0x1ac4393857a94d7 0x1ac43714a6d8ac2) (w 0xb7c1f146e38702 0x29c6338896694df 0x19c4539c2751231 0x29de2b2850e94eb)) (q (w 0x1a1a53cc5030bb9 0x29a253dc573054a 0x10c2984a69848a 0x7940f18a0e94fb) (w 0xd741b1852c83c7 0x29f60208a7c83cb 0x143253fc59b0b85 0xeac5334a818a06)))) (q (q (q (w 0x159c2b1864294cf 0x98c30988c29507 0xd061a0850c950b 0x2a1e2fd850314f9) (w 0x289a544c3990625 0x158453b4a278bf6 0x29de01c82908ac3 0x1b7a545c5030e6d)) (q (w 0x2a360098019002e 0x2a3e30a86710c6d 0x14f2548c6d50e8d 0x9843234a938b36) (w 0x2a5e24383e8952b 0x1a1a289c16d0a25 0x259a54cc3370676 0x1c8c3a24a9b8b42))) (q (q (w 0x95c2c288ea8e8b 0x26362c7898c953b 0xa4a54fc1890465 0x92c4b54aa18032) (w 0x167c0cd853892d7 0x2a9612c8a8e9547 0x1cba553c6711539 0x212c00c8013002e)) (q (w 0x136c36882fe9553 0x19242ff82d48da3 0x264c5184aab8c8e 0x28c64508217019a) (w 0x1952556c2e107cd 0x18543388a9d1262 0x98c3098aaa955f 0x98e35986b70e5a)))))))) (q (q (q (q (q (q (q (w 0x1922555c26b0381 0x18e2324c64b0b9a 0xeac537464b8c32 0xb7c18b4a6f8806) (w 0xd2c1604ab18a9e 0x9ba559c3c90796 0x2a7448c896703f2 0x2ad62cf853c84df)) (q (w 0x7044b685850c69 0x2ae630586f6956f 0xb0255dc01714ed 0xe8c52d4abd8026) (w 0x21d400c8a648747 0x299622684d694b7 0x15ac2b7865110e9 0x2b063048652957f))) (q (q (w 0x1a22561c2e907cd 0x2a823a8c7510486 0xc62550c2d905c2 0xb1418a4ac58562) (w 0x15b42834ac79246 0xc5c017830e8a0f 0x2b2e162830e9593 0x135c46bc8d7077d)) (q (w 0x2b3e1d98294959b 0x22f626b88bd0c85 0x1632568c60b0c85 0x11cc44c4ad38b42) (w 0x2240504ad58b06 0x93c1114ad7840a 0x29ac4074ad981be 0x7960f284da95b7)))) (q (q (q (w 0x2b761ad83570a59 0x1cb40b741e583ca 0x2b860b6822495bf 0xa2c14482f91015) (w 0x1d462f9875095c7 0x8aa24bc49709b5 0x15c43164ae5831a 0x2ba60e4816695cf)) (q (w 0x2bae2cd854f0a6d 0x14ba527c551149d 0x18242ea86590b1e 0x1cf4444871d0c52) (w 0x2bb62fd86070e7e 0x1d062e885d70e81 0x1734577c9370c0d 0x173626b86f70e22))) (q (q (w 0x11fe242832708fd 0x24b2242c7130e8d 0x1a6c0764af181a2 0x19f61fe867c95e7) (w 0x6241184af582a2 0x12d41c184fc95ef 0x4fc0fb808c95f3 0xdac179408d8282)) (q (w 0xfcc1d0893895f7 0x31402c86dc9273 0x3ea57ec0f501f2 0x2bf457fc06301aa) (w 0x3d257ec4130fb2 0x23844ee4b018826 0x28442a088f49607 0x1b744e982d70fc6))))) (q (q (q (q (w 0x3bc47f80c501aa 0x1fb440e89930176 0x1e7c33587d90426 0x230a47ac41302be) (w 0x1d3c476889b090e 0x287c36e8a2d0fc6 0x23fc06280d508a6 0x1fc4133860b1456)) (q (w 0x1fb42f6824d11ea 0x56c3db815f0f3e 0x24ca3a7c7d90826 0x146418c48f589c2) (w 0x18dc31c84f30a36 0x13bc472893889e7 0xfa43f184f3086e 0x273c11f89d311ea))) (q (q (w 0x9e44c385f10dba 0x3bc47f80c501aa 0x28241168a030176 0x1f6410987ed1456) (w 0x17e431e874f0fde 0x13ce209815b0cca 0x15f428cc6770c65 0x13cc51187f091cb)) (q (w 0x1f64109874f0fde 0x23aa279c7ed15fa 0x19cc40e874f83b6 0x8b2475c9870426) (w 0x84c30c8a0904f2 0x23d433b89f291eb 0x1fb44c3899111d6 0x1fb4506815b0426)))) (q (q (q (w 0x24ce2a3860691d7 0x117428a83b50bd5 0x18d431b80c5139e 0x280c5158279130e) (w 0x84c3f68a09045a 0x4bc1db867711ea 0x23fc07a43b587a2 0x11436e4515916e)) (q (w 0x28ac4f080f9018a 0x84c3f68409045e 0x50c0bf8aaa916f 0xf5c51384870fce) (w 0x181c39e83df0e3a 0xb3433285f10a8e 0x1244b687e9130e 0x27040c48199033a))) (q (q (w 0x1fb406280d50dba 0x23ac28a83f10742 0xed43db8719099a 0x22dc3f187f10fda) (w 0x1f7c26688eb0a2a 0x22dc3f1860109e6 0x1fb451287f111d6 0x66623483ce8093)) (q (w 0x185c1dac57d0c65 0x12602487d887e3 0x1bbc303875712b1 0x207228ac8d50e7e) (w 0x251c05d88b79326 0x1d044ab87f10a2a 0xffc22985f50fda 0x26e443e48eb8426)))))) (q (q (q (q (q (w 0x151c46748f58426 0x23ac36e822f119f 0x256647f80c501aa 0x3441118a09049d) (w 0x273e3ec82130fda 0x1e7c126895911e9 0x19ac3ec8213139e 0x1243f784f30fbe)) (q (w 0x13ce1ff86068093 0x1712471c40911c5 0x11407b49598afe 0xf9c3f149cf845e) (w 0x124c1f287e293c3 0x17a411649f3890e 0x288e2428606943f 0x12c0fa8535033d))) (q (q (w 0x2aae2248a5c944b 0xa5257ec94107cd 0x126437b4b0580b2 0x90c22387f10c16) (w 0x264c11187ef1442 0xff42f88213125a 0x3d40aa87b70cde 0x1243f287ed02a6)) (q (w 0x2c1e3ec80d10fc2 0x2c1c3b4815d01e9 0x1f8a583c7d901a2 0x2c2624989f30766) (w 0x3d2585c36b05dd 0x17407b4b0d82b2 0x2c3e39a80d502ca 0xecc38c80d50db9)))) (q (q (q (w 0x1fb424389ab07ca 0x22043f74719933a 0x1c3405d889b12de 0x98438c867d14ba) (w 0xff43f6822d1412 0x17e422482130be2 0x26aa38cc99d0fe2 0x2ec09d8a5d07d2)) (q (w 0x11402589cf01f2 0x8b4117871904c2 0x17c41fe899d0fe2 0xfa238cc4490426) (w 0x2c243f1829513a6 0x2c26243849313e6 0xefc1cf83a113c1 0x27864e789d30176))) (q (q (w 0x1b74062896f11e9 0x19f438788d513c2 0x5443f68a091612 0x1edc10985f107fa) (w 0x1f943cf8449161e 0x5443f087d90e32 0x2c1c3cf80490fca 0x1c6602487e50cde)) (q (w 0x2b9a4b7ca230cf9 0x179c114851f0486 0x278606a8a070302 0x28363ec87ed1419) (w 0x27c40ed851b13b5 0x8a42f185e90c6a 0x1c6406c8a0d0446 0x36449049db8fb2))))) (q (q (q (q (w 0x29da573c7d90e32 0x17a41d78225139e 0x18bc583c8ad079e 0x1c6406c89db15ce) (w 0x288433c462f8fb2 0x1243f682131326 0x18bc3ec871901b2 0x17ac28b818493b7)) (q (w 0x14b228bc2251326 0x11f6166887908fa 0x2c2646489f30f6d 0x1edc584814d0b99) (w 0x11f43f183ab1192 0x1c7431486090baa 0x1cfc39e888907be 0x17ec2a387410c0e))) (q (q (w 0x10042f686690fd2 0x15c410e851e88fb 0x2784282862d0a2e 0x1c3c30487e71112) (w 0x135c37b85410a92 0x10042f686690b9a 0x1edc0a689f30486 0x3641d589fb1192)) (q (w 0x1fbc4ed824308fa 0x1f943ec87190c5e 0x124c4cf421d8092 0x1f6402487e50a2f) (w 0x267e4ce87d89193 0x166c28282c70a6d 0x175c3f383df07ae 0x1bdc2a085490e1a)))) (q (q (q (w 0x1edc0a685cd09ae 0x1f8c2fe88c9133e 0x17b4334847d043a 0x276c200862f0fde) (w 0x90c02487e50e32 0x182c24c89b0843b 0x13740a280f488fb 0x1edc586876906fe)) (q (w 0x18a43ab871308fa 0x90c10e87f10c16 0x1fbc2f6866901b2 0x1f6438c84010c5e) (w 0x2c1a10ec0490fca 0x1f6438c80d9086e 0x11f410e8ae688fb 0x11f602c80f6843b))) (q (q (w 0x3644508a310dba 0x8743ef87d90e32 0x1b7401680f68c5f 0x17a41d7822508fa) (w 0x36410e87df0c5e 0x26aa10ec7d90e32 0x27e4290447d8a2e 0x18be1bc83128a2f)) (q (w 0x84633d86c50421 0x1f8a0fdc1fb0cb1 0x1fb445b447d88fa 0x22863f68a2b0426) (w 0x19bc0a8847d09ad 0x11241df88d50e1e 0x1243f280d10f3e 0x102c3f183a10be2))))))) (q (q (q (q (q (q (w 0x228405d84110fc2 0x1f8e3ec821d07da 0x7ea450c87d0fb1 0x121426941fb8bc6) (w 0x23262fe84930c0e 0x21e24cfc8910455 0x1c740c489ab93ae 0x98439e823107be)) (q (w 0x17f42f688ab0c0e 0x147a4d8c2cd0a8e 0x7024ebc58102fe 0x297450487f10e9e) (w 0x1e7c2f8844902a2 0x88c05d80d111fe 0x19bc3ec8213130e 0xfb402487e50fda))) (q (q (w 0x29723a7c261043a 0x23fc0a684370be2 0x1edc3f886370176 0x1f64135826d0446) (w 0xfb402487e50cde 0x8ec11f8261043a 0x1f6211dc8a10e9e 0xd4431b426d9242)) (q (w 0xfac2f083b10c6a 0x84c23e86dd13a6 0x34406280d901aa 0x8ec243826d0fb2) (w 0x25a211dc0490fca 0x1c4c1df84d7073e 0x181c39f874711aa 0x6743f485fb0a8e)))) (q (q (q (w 0x11240a889d3045e 0x1e7c2f884150dba 0x23fc06c80d50426 0x1f6405d80d1018a) (w 0xfb402487e504da 0x196c3f187df043a 0x124c26d421d8476 0x17dc38a423b829a)) (q (w 0x876506821c84db 0x1fa41a8c5050a3d 0x15042a485470fce 0x70447581df03ae) (w 0x90c12782370f3e 0x233c475447d8fda 0x3143cf86dd049a 0x84c111899101a2))) (q (q (w 0x26e223ec66d08fa 0x11f43f088ff15b2 0x1fb4504887d045e 0x1f7c3ec82130fde) (w 0x1243f2821d0fc6 0x11f63008880843b 0xf9a38ac1f91119 0x180c441474f8756)) (q (w 0x87610e87808fbf 0x1f862b883790b81 0x23c23f1c97f09ad 0x72453647e795ee) (w 0x1434446c5110fd3 0x233e1d583c69143 0x195c32a871511b9 0xacc1e348eb9262))))) (q (q (q (q (w 0xe542e248ff881a 0x276e1d58aac92ff 0xef24c7c255131d 0x13f21fdc3fb053e) (w 0x8ba4f0c407072a 0x27e640f89f3832a 0x28361e380370791 0x28c622385f514d5)) (q (w 0x8a4111821714ed 0x54426b4217879a 0xfbc24886670892 0x2b662d1865694bb) (w 0xf3a456c40f1159 0x1fd206ec0dd056a 0xb6c29b47f580c6 0x2c1e0bc822895cf))) (q (q (w 0xfe440788f71015 0xbea584c3ed07e6 0x12cc32b4a919522 0x43400c823d0b42) (w 0x19d4238846d0216 0x6400982868217 0x2c360ed8182821b 0x3da587c57d104d)) (q (w 0xacc1e54b1180da 0x207c470880a9627 0x2b265648aca962b 0x2b2e1f2836b07cd) (w 0x2c5e0ac806701e1 0x2c661e4834b0795 0x135a58dc20b0149 0x258258ec66d029a)))) (q (q (q (w 0xb9c1f44b1f8562 0x2c8e1c884fe9643 0x203a592c0d90fe5 0x100c5304b27917e) (w 0x34c48f4b298756 0x23b248fc3ab080a 0x3645934b2b8962 0xe2c27b4b278176)) (q (w 0xe2c1578310965b 0x2cc61e0880e965f 0x2cce06c82b3079d 0x24ee44f893b002d) (w 0x43641180170219 0x24ea59ac38b0621 0x2cbe02c82e1165e 0x24ea59bc3af1625))) (q (q (w 0xa1c02c82e1166a 0x24ee41180d5018a 0xa241458a910c0d 0x129c256810c9523) (w 0x12a430d8434966b 0x2cee03683169673 0x2cf6237815709ed 0xa1a59fc3b107c9)) (q (w 0x28341e48b41818e 0x2d025a1c45b075a 0x1b43ee4b4181ae 0x9be338826e8fbb) (w 0xe142aa82b3061d 0x16942de4b4585b2 0x2d2602c8328968f 0x2d2e02b8061050d)))))) (q (q (q (q (q (w 0x5245a6c49309ad 0x2cce2088b32969f 0x233a4a7c94f0775 0x2d2418a48cf8566) (w 0x208c550810d1396 0x238403689dc9693 0xc641bc84d496a3 0x203c224814916a2)) (q (w 0x2ec06180c70f46 0x205c3dd821b0172 0x10cc59a84bb050e 0xec41f28aad090e) (w 0x10ce4b082891692 0xa1c10d83b31605 0x10ce219806d00b2 0xe2c0868b35167d))) (q (q (w 0x4342438b3e92c3 0x1494224834909aa 0x35c01a87a3101e 0x3dc0a280bb019e) (w 0xd944b0881701f2 0x18c18c831506f2 0x2cc21a4c2890866 0x5ec4ef443381b2)) (q (w 0xb9c1728521050e 0xf941f485e50766 0x2354518882685cf 0x1356303873f0afa) (w 0x203c40f85f10a8e 0x17941d5851d0a6e 0xf9c20086630bf2 0xdc41b588171056)))) (q (q (q (w 0x202c1738b35097e 0x5743b642e78692 0xbe433e837f0f46 0x181c3a386d50e26) (w 0x17c420082890516 0x864384476d828a 0x6b40d7822f0462 0x207c3ed819512c3)) (q (w 0x3e24efc8230a8e 0xf1c407476d8eda 0x20ac33185f90eda 0x2cd421384b9102e) (w 0x4341d883e5090e 0xd2440589df05ce 0x2c0e4fd87f285cf 0x15fc598c5e50a39))) (q (q (w 0x203c3b6848707ca 0x202c4ef82e71606 0x16a23b6c66f0692 0x179428281ef142a) (w 0xe44408851d0b8a 0x204632d83230afe 0x1cfc46a895b0781 0x1db440b88110c0e)) (q (w 0xffc2f88289051a 0x277c1738b03101e 0x1fca173c3491016 0x1c640ca83499382) (w 0x1db62fd8719903e 0x2062173cb0305ce 0x1fcc5a58811818a 0x86c11748198fb6))))) (q (q (q (q (w 0x207c3ed81951696 0x2064173495b8a8e 0x1484586851c85cf 0xe0c18c4b0d8bca) (w 0xfdc1fc88171016 0x20ac4ce87ba966b 0x8925a4c4910926 0x2d243ed8179164e)) (q (w 0xa2414587f30426 0x2c9e40b82e71026 0x1b9c1e08b25101d 0x2c9605d8289051a) (w 0x88451081df0a49 0x1243f9821302f2 0xf5c251882b1046 0x22943dd8b2507be))) (q (q (w 0x17f4146828b01ee 0x2c9659382e71026 0xa2414680bb0865 0x2c9640c8b248867) (w 0x2c325a5c1950359 0x2ccc1d780d7147a 0xca2599c8ff079e 0x18c0778059166e)) (q (w 0x116c2338319021a 0xca2077cb3309de 0x18c02c80f5018e 0xfe440580ef166a) (w 0x204c59283f3101e 0x2cda599cb2705ce 0x16407c4b35818e 0x35c2338b08966f)))) (q (q (q (w 0x2cdc5a18287021a 0x202c0778b33166a 0x2c941f983f9101e 0x3be1738813164e) (w 0x27c41e786311661 0x1fcc10980d90446 0x17b42f88827101e 0x17c427940ef81de)) (q (w 0x3bc2ab87da85cf 0x13ce209880a81df 0x2c2641189310cc1 0x1492592c1750fb5) (w 0x2c245928b278b02 0x207c2fc882b1613 0x17ec40f854b0bf6 0x129434c80ec964b))) (q (q (w 0xc7c0058009063a 0xc762a58b088017 0x1bec3b0847d161d 0xa3414589790922) (w 0x20644ef84d4863f 0x102c407880b0be2 0x19bc18f8813080a 0x20ac59280ef07da)) (q (w 0x2ec078431f863a 0x23543dd83c102b6 0x22ac39f804f0946 0xa2414686071522) (w 0x277a26ac65d0be2 0x1354587469992b6 0x204c407880b0d32 0x205c204840f0826))))))))) (q (q (q (q (q (q (q (q (w 0x208c3308261063e 0x20ac59280ef07da 0x147429081db063a 0x1ab218ec54b0a0a) (w 0x2540b480530d1e 0x1fca002c009000a 0x155c004c1ad02f2 0x1c7429881890fb6)) (q (w 0xb9c548873d009e 0x17c42a3828f0516 0x168408640538cca 0x137c236845d0ca2) (w 0x209c30a857d0c66 0x196c33788170cd6 0x90c58387f2812b 0x4cc09882850092))) (q (q (w 0x204c1ee83d70016 0xa3414584cd0812 0x2e415809507da 0x18542be86710c65) (w 0x43651888270093 0x14086800b102d 0x2b8c21b80bb03ce 0x2b6c1e085310a5a)) (q (w 0x23541ef871d0daa 0x1cfc39e87470d82 0x2541738a910e92 0xedc2f880531056) (w 0xa3c144828d0516 0x162a382f507da 0x1c8c29881890691 0x2e147828b0df2)))) (q (q (q (w 0x2c1eb8b490fe5 0x204c2a3828d0516 0x203c2078405102e 0x1eea002c3ed000a) (w 0x163c30a865904ea 0x209c41584870926 0x28c44bc83d70a5a 0x1cf446a83df0e3a)) (q (w 0xa3414586070e7e 0x1472005c5f1051e 0x179c32a86590b56 0x1eec13a88d30bc6) (w 0xf5c41584870926 0x14e146828b12f2 0x209c3d1892d0fe5 0xf0451884490176))) (q (q (w 0x1bd446a809595b6 0x17c4005854100a6 0x205c409880f0cde 0x202c209840b0822) (w 0xfb4144828d000a 0xc7440f8b2501de 0x1eec2cd8970800b 0x121c24884931056)) (q (w 0x14e10c822e8017 0x1f6c0ca806d12c1 0x181c2a085491016 0xf5c1ef873d0cde) (w 0x208c145881f0016 0xfdc2f785fd051a 0x62446687ba8017 0xf5c513882b0926))))) (q (q (q (q (w 0xa2c1ef871d12f2 0x150c1fb85fd051a 0x1cf4337860681df 0x2c2a180ef021b) (w 0x2e2fe85ef07ee 0xf2a077c0051036 0x202c1d58aad1682 0xfb41fe8401101e)) (q (w 0x204a098c0ef1026 0x2c52099c0ef1606 0x181a18ec5490a86 0x235439f866f0eda) (w 0xa24146831d012a 0x1e8a04ac80f0bde 0x209c2b8863904a6 0x28c428684370892))) (q (q (w 0x208c46a888715b6 0xa36407828f0512 0xa3438f8a270e31 0x1f6a146c5ef0516) (w 0xa342a1881f032a 0x2504116818903e2 0x25604a85e10bd2 0x17ec51387450c0d)) (q (w 0xa2c3ed8195103e 0xd240c485490bde 0x102c40581f18cde 0x204c0988133012a) (w 0x3be002881b01de 0xe54098c06d0631 0x206c2a4880b0fb6 0x4ce0778817000a)))) (q (q (q (w 0x4ca146c06d0fb5 0x11a41e341338a82 0x12a40858240863b 0x2abc55b8931151e) (w 0x26744478a9d145e 0x209c332882b0c2a 0x205c411865b0cd6 0x42e3f9821301de)) (q (w 0x221c2198ae10a21 0x17bc147828911aa 0x1fcc10980051036 0x84c2fd89f88483) (w 0x90450b428f8fe6 0x42c002881b0bde 0x892085c7db051e 0x24ec588424181b2))) (q (q (w 0xfcc1ff88131016 0xfb43f980ef102e 0x5dc4e78286851f 0x3644f883af0482) (w 0x84c1f6828f101e 0x13cc099428f8fe6 0x205c002881b0a92 0x1f6a002c10b01de)) (q (w 0x28aa002c005051e 0x3644c980ef9442 0x4ce10988230217 0x3dc53b83011395) (w 0x271c0c2428f939e 0x2cbc16b8b2b0326 0xe414780c514ee 0x8bc43e80051046)))))) (q (q (q (q (q (w 0x280c110428f8426 0xb5e10982d71656 0xc7e017803701ed 0x272c062830101ed) (w 0xa3c16b831f050e 0xfcc1ff88131016 0xfb40028133101e 0x2d0407b41338fe6)) (q (w 0xeac1f38aad0602 0x1004409880f1016 0x4cc40b83f707fa 0x42a099c3ed000a) (w 0x42e41187f30426 0x1f6a005c00b1025 0x8921a4c81f148e 0x86c3f98179018a))) (q (q (w 0x1b407c44d5850e 0x1f6a2d5c41309e7 0x25d43f944d589aa 0xe600280370072) (w 0x13540c980570011 0x1f6c2ab87db0072 0x10240f888168013 0x1417a82c3063e)) (q (w 0x2440d810b0266 0x205a01cc5fd1026 0x102c16f809513fa 0x20ac40f80391016) (w 0x17f42fc85fb1026 0x2440d810b0266 0x4cc20580948073 0x2c004881b0216)))) (q (q (q (w 0x3da005c0091036 0x128c41540958fba 0x22fc24384f50ce6 0xb5a0f8c2890516) (w 0x1eec0f88813051e 0x3141438059114a 0xd2c40780950176 0x104c18f82c5068a)) (q (w 0x24085800b102e 0x20aa0f8c213000a 0x181c51685430692 0x1d5c229866b049a) (w 0x1bbc3d180590e7e 0x10cc068828711aa 0x17c40998823018a 0x2440d810b101e))) (q (q (w 0x205c209831f0072 0x7c441380050016 0xe414680f68073 0x1fcc00588170826) (w 0xdc4c289748017 0x42c004800b0586 0x1942002c7f3000a 0x12cc54d4009895e)) (q (w 0xe62c0851e8017 0x25d2085c2750465 0xe1c569413382f2 0x1bfa0f8c6750646) (w 0x211400b80130032 0xf941748ace850f 0x854110428d87d2 0xb442cc422182f2))))) (q (q (q (q (w 0x64410181ae851f 0xdc1e282c48587 0x6c40f581ac85af 0x14c40f381688693) (w 0x141446f44338a5a 0x111c30588bc89ab 0x704129864a8b33 0x5c00c87388c97)) (q (w 0x268a347c7970026 0x8dc0e046999262 0x18dc31981df0e33 0x19bc1fb84d68e8b) (w 0xd401581a68edb 0x1b420880fa8f47 0xdfc0a584da81f7 0x1f6e06a89928f77))) (q (q (w 0x3c407a80690829 0x202e20483e88fbb 0x239a26ac54d09a9 0x93437b480f88ce) (w 0x65411546f7889a 0x205e06a8a069027 0x202a40cc0e11389 0xa7c288480b895e)) (q (w 0x207e06a89e89037 0x1f5c4ba817101dd 0x31406a86d881df 0x84c117819301de) (w 0xe542df40ef8efe 0x3be07787d08db3 0x2c4a270c4e101e9 0x268a3bfc3ab0806)))) (q (q (q (w 0xcfc17c47d18b36 0x209e1a682be8faf 0x223e32c85e107d5 0x189a473c2c712d1) (w 0x111c379493b8af2 0x1d4439f82e68de7 0x13724adc29f0a92 0x64455a496186fe)) (q (w 0x25a602b80f08323 0x6c2077c0ef0fa5 0xb1c26a47d382e6 0x23ee20988fa92e3) (w 0x10524bac413136d 0x261607a80f100da 0x270a493c92704d9 0xd9c27f42018402))) (q (q (w 0x116619c8458936f 0x270e1ca840d09fd 0x27162c183910b89 0x28f24efc40b11c1) (w 0xe6c27e49e98766 0x168c4d149f982c2 0x16002878493fb 0x1f4216bc34b05ad)) (q (w 0x100c467434b8ce2 0x1f462088b348f0b 0x28fa3eac40d0fa9 0x150c51348cf8cea) (w 0x285e2a18a869407 0xb0a3fac4130fe9 0x100c5a242c38aa2 0x6462a88190944f))))))) (q (q (q (q (q (q (w 0x1e1a3a9c4610ea5 0x185430e4787881a 0x7c619681f08c3b 0x165a04fc675013d) (w 0x3645204597801e 0x1a262fa86889463 0x29ea343c5f70d0d 0x17dc54c45f58bea)) (q (w 0x24e62fe8938947f 0x1d0228ac5ed0a29 0x17b42e647418b96 0x256e1ff895a8b9b) (w 0x2bb24d8c3f91361 0x16c2cb4a418bda 0x17d622785f48b2f 0x24e251fc339147d))) (q (q (w 0x19a42e649398be2 0x26c633489b08b9b 0x29ee4e58a3d07cd 0x2a1e21c84450641) (w 0x245a548c0191575 0x11dc06f825913a2 0x846077821093a3 0x14b254cc67312cd)) (q (w 0x2a762818a9b859a 0xf5c17c839f14a5 0x1d1c36a873d07be 0x2a364308a8c94a7) (w 0x18ea556c6150bd5 0x13d255ac58504ae 0x5a255dc395081a 0x26743e6403f807e)))) (q (q (q (w 0x2b4e4038877159f 0x2b6e02b81930359 0x1216303848509b9 0x5600a800f01cd) (w 0x39e35987070949 0xf72570c82b10e6 0xfaa571c603059a 0x22c41dd4aed8762)) (q (w 0x22c644488d5089e 0xeec314802912d5 0x3bc44488d5077e 0x19ec34980c092d7) (w 0x84c40c4b0381de 0x2c3e1bf84849613 0x213a589c2c10799 0x1f3a58ac4990926))) (q (q (w 0x1f0658a87c10922 0x144428681c90af5 0x1d3258ac5db0b96 0x1ddc00b80130032) (w 0x26de4db84f8964b 0x1c62595c24b0c51 0x49c09481f703ba 0xfa2093c14111f2)) (q (w 0x126c3214141808e 0x13cc10e41dd8c22 0x127c35b47198826 0x135a47cc0ef0936) (w 0x2752597c4db0672 0x3bc0e249d581de 0x19ee077867a838b 0xe92006c0ef0019))))) (q (q (q (q (w 0x3bc34243a581de 0x1a0607786808d0b 0x1ad21e1c0ef0785 0x3bc33f46b581de) (w 0x6ce07781b28cff 0x98a449c0ef1125 0x3bc35b426381de 0x174e2e9899881df)) (q (w 0x1ade02b8193035d 0x26663c980670ee9 0x3ba598c891045d 0x2cbc371c6e303fe) (w 0x35c1494b3389b6 0x2926524822e966b 0x14140ca854d0a71 0x2d062d485be8a9b))) (q (q (w 0x192c2f1818d045d 0x6340e04b438c72 0x2d162f18619045e 0x16fa5a4c57d1685) (w 0x3e25a8c1db03a2 0x5c39d4b5380ce 0x2d5642b80190026 0x2d5e2c1838d0b75)) (q (w 0xbe25acc6850641 0x29925adc37b0592 0xfdc4bc4a6582a2 0x1c442e58aee96bb) (w 0x2d7e1d983e495df 0x10dc22386390f31 0x2d8e1fc83d696c3 0x14f25b2c5e30c65)))) (q (q (q (w 0x5040794b679316 0x127c1648b628283 0x3434b4b698bf2 0x6d40dd825c8d2f) (w 0x65c174853a96d7 0x2db60548b02832f 0x12141df837b0749 0x1b6a1d2c29b0542)) (q (w 0x1d6a5b7c48f0912 0x6344c14b718c02 0x19624c1c231103a 0xa6c5ac4b739262) (w 0x2c762238b1c96eb 0xad406b8411079d 0x2de60ca853e96ef 0x14e25bdc04705d9))) (q (q (w 0x3443cb4b7d8a96 0x1b6c36582aa96ff 0x34450887b09703 0xeac2f54b838176) (w 0x2e16109856d0ade 0x2e1e305865d0c49 0x1afa5c4c0cf01e1 0x35435f49139226)) (q (w 0xa7c4304b8b818a 0x2e3e06380f6971b 0x15b42b7839f0bd5 0x196413a87ca9723) (w 0x15ac2b784870926 0xdc05982929727 0x33c06182928167 0x147a5cac15d01e6)))))) (q (q (q (q (q (w 0x6fc0de886111de 0x29325cbc56d0ad2 0x1ec2526c56d0ad6 0x25041f24b7f96fe) (w 0x15b42b58b789733 0x1b420988a496f3 0x20142f78b96914b 0x27044024b9b8c0e)) (q (w 0x71c0e5850e973b 0x15ac2b78008838f 0x1840bb81ac8013 0x102c0348316973f) (w 0x26ae16689aa80d3 0x2c5a5bfc15116fd 0x155c4304ba18186 0x20145c288449747))) (q (q (w 0x19d40044ba58be2 0x2e9e02583e68013 0x2ea61ef871d1355 0xbba5d5c2c71041) (w 0x2e5c4024bad8096 0x8925cbc5430fda 0x1e5c0c982131716 0x2e7410e81a1100a)) (q (w 0x2ebe24884d2973b 0x18ca5d8c275098d 0x1cd414644df89be 0x155c10e4bb382b6) (w 0x2ede223895a976b 0x190a4d8c4911361 0x1c9a5dcc4950b22 0x9c288467f8cfe)))) (q (q (q (w 0xa741a084dc9777 0x101c4dd429d86fa 0xe5e1cb84f69377 0x2de643482c716f1) (w 0x2afa5dec1950461 0x15ac2b786531762 0xcb643a8331065a 0x15ac2b786730ca1)) (q (w 0x12445c988748663 0x2afe22284dc8ca7 0x280c5c5813310c1 0x2e4e3cb81890326) (w 0x2112458c3a11161 0x2e0e3cb80d91706 0x14925d8c02f079d 0x8ba184c3090602))) (q (q (w 0x1c7443482cd1726 0x2114173873d13e6 0x1e5c209840f1076 0x2e4e10986650bf2) (w 0x3d407c80571715 0x9e443e40f58f2e 0x6fc0de80f502b6 0x9e44894bbf8f2e)) (q (w 0x3dc0ad805700c2 0x1e5c0df81bd01ea 0x18f45c98bbe837b 0x24245c581bc9227) (w 0x84c489884b0812 0x201410e863d0f2e 0x137c54c41bd90ae 0x15a42b5856f0ce6))))) (q (q (q (q (w 0xde433a85c089bf 0x2044430829f05fe 0x13c02b80610d7e 0x1e5c5ce85690ad6) (w 0x13c427286509227 0xcc2278c56b0ade 0x15a4319879709c2 0x3c2198c6730ade)) (q (w 0x2e0c3a386d51226 0x21c42f8866b0c0e 0x13c426f883b108a 0x1e5c1f68413081e) (w 0x68c11444df8bfa 0x2e2c19880f704be 0x3d4117815f0326 0x84c3cb81bf0372))) (q (q (w 0x21d442b821d09be 0x208207ac805037a 0x2442541b980da 0x215c0de887501ea) (w 0x151c36c883a8013 0x215c5ce85690ad6 0x21a207ac0090a82 0x15043f680f5149a)) (q (w 0x54c3bb40098012 0x241bc83991182 0x15a42b5855b0b7e 0x26ac43440f5973a) (w 0x241188bbd0312 0x6f638e83df0bfa 0x22144bc887916f1 0x3d441d81bd04c2)))) (q (q (q (w 0x24248866307ee 0x1c4c39e889b07be 0x2e8c5cd41bd8e8e 0x8740de86070bde) (w 0x21d433183f70bfa 0x3d441d41bd8012 0x2114412896e81eb 0x26041d788110f62)) (q (w 0x15bc40f85eb147a 0x194c1fb85fd0ada 0x18f41e8832d0cb6 0x1e5c00484cd037a) (w 0x21e407a41bf8426 0x1cf43a383df0e26 0x17b4527860710d2 0x1f2c0a681bf10e2))) (q (q (w 0x15b4109899d1722 0x196c32983f70bfa 0x6f431e83d1065a 0x201410e8009099a) (w 0x6f60308b8881eb 0x11402e8a590d7d 0x3c43e587b10eee 0x5340a8815316fe)) (q (w 0x1160048797028a 0x1ec402ec92d10e1 0x1c4c26b867d088e 0x21a42fd86070e8e) (w 0x87448489f31716 0x211411783fd008a 0x243378b850426 0x3d44258797174a)))))))) (q (q (q (q (q (q (q (w 0x6fe1078a9e808b 0x2012107c0d701ed 0x102c5884045808a 0x20445c682fe84bf) (w 0x15c3bb86bf06fe 0x1e5c027806100ce 0x21a2196c00907fa 0x84c30389f30bf6)) (q (w 0x19bc07a884b174a 0x36412f43318012 0x10041fe883b108a 0x3d442580090662) (w 0x155c0c343318f2e 0x138620584f289bf 0xfaa278c29f11a1 0x111c02e456d8bd2))) (q (q (w 0x5743bb837f09ba 0x1c4c19680f1028a 0x97c3a3883b0daa 0x212c3cb833101a2) (w 0x19bc1fe821d01ea 0xc4202ec8050012 0xe9441d840b05c2 0xec02b85d10532)) (q (w 0x2ec5c583bf077a 0x212c3cb88230abe 0x241fe85f101ea 0x1d443938b14865b) (w 0x123414f826d0d62 0x2c5c2ab87cb10c2 0xdf41bf87770b7e 0xd64196825f1076)))) (q (q (q (w 0x221c38984dd06f2 0xcc439f874711aa 0x208c2b4855f0ad6 0x3d44258797173a) (w 0x19bc1fe821d008a 0x1743d8844902a2 0x26ca004c8050012 0x24422805d880a)) (q (w 0x121c07a884b0f2e 0x2e5c4344009808a 0x8740048541149a 0x1160218b6c8013) (w 0xeea07ac6771291 0x115a196c2a50682 0xbca198c6bb0e0a 0xc4c051836f010a))) (q (q (w 0xd5c21c86da8683 0x23041eb8b2f0eda 0x19bc1f983a10bfa 0x12362ba8626874b) (w 0x2b4211ac23502d5 0x1c0422b455f8cba 0x1c9c307893a88af 0x115c21f86b101de)) (q (w 0x234c40444578d62 0x643a545698f72 0x182c45883208ad7 0x15aa2b7c49b093e) (w 0x12322b5c013002e 0x2a2c155448d8496 0x1b6c34286cb0162 0x157c305835f0642))))) (q (q (q (q (w 0x2882307c0431136 0xe5418746538012 0x1efa35fc4130a9e 0x95451d46d9933a) (w 0x15f42aa85c48e03 0x1ffc33988b28e0b 0x1d463fe88071012 0x10fc077824508ad)) (q (w 0xa841648b5881df 0x16d42d8830e88af 0x96421b8b61122e 0x111c3cc84490ef6) (w 0x1dde57887b48b63 0x1b1c34e800301d9 0x10e419e8005150e 0x1ec60048a0a8f2f))) (q (q (w 0x8b23e5c19d0a75 0x2d623f6c609152a 0x201605f844108a2 0x245a410c7770f35) (w 0x208e30a877b0ce2 0x9a2412c29b0641 0x184419042698c26 0x20ee324864706be)) (q (w 0x1924308835f0661 0x1af2422c6651186 0x174c321823506be 0x279a11aca830bb2) (w 0x23ea2e9c54b0b36 0x2434c45d982be 0x212e00489308d33 0x215e227843f0db5)))) (q (q (q (w 0x21862be85550a49 0x44c40283610271 0x1afc4004115822a 0xd8614c87fd0eaa) (w 0x201a35fc8250775 0x209640487ff0092 0xeec1eb80290089 0x1cfc39e88d507be)) (q (w 0x17f42f886070e86 0x11600283f30742 0x115a434c14d0d2d 0x1762438c29b059e) (w 0x56c3ce45d988e2 0x22ce07583dc90eb 0x2df2468c33f0af1 0xed2489c5050b36))) (q (q (w 0x245e32d8ab50f62 0x24c6338867710b5 0x129249dc6770ff9 0x1b1c38382cf1166) (w 0x22da252c0010d66 0x2440388770426 0x11b4005856a8e0f 0x2024339875108ba)) (q (w 0x14722b5c0090ffa 0x56c58048b38bbe 0x201605e8804916f 0x14724c0ca750f71) (w 0x7c17f49ab8a96 0x26ae28289aa9367 0x282e3ff88011146 0x21a0e0c0090381)))))) (q (q (q (q (q (w 0x2433040878012 0x94e00482528cc3 0x1632127c009049d 0x24384458d8012) (w 0x25b6004896c8e13 0x28ba510c0091455 0x2440e4a2b8012 0x28be0048a46903b)) (q (w 0x752009c0090025 0x2400b41d58012 0x660048018802f 0x2aba40ac0091029) (w 0x241374a3b8012 0x291e0048ab684df 0x2a82526c0091579 0x244754a598012))) (q (q (w 0x1d16004874491d7 0x49a325c0090c95 0x2454841278012 0x2a460048b429517) (w 0x2d9a54ac00916e5 0x244c54a998012 0x260e00489829317 0x2d2254fc0091689)) (q (w 0xce44d940098012 0xc8419b84dc9367 0x14581868502a2 0x19a44a74aa18052) (w 0x1a5a4a7c5f1088e 0x302557c0050152 0x1b1c34a8ae30152 0x2ade01480050642)))) (q (q (q (w 0x1ed255ec0130e95 0x2a52580c79d133a 0x34411247158e2a 0x1e3c3fe87ab0426) (w 0x2c0e40283c0952b 0x20f258ac9811011 0x1e6442c884d116e 0x23144258654909b)) (q (w 0x1e6445bc6730c2a 0x2d0e3c1878f0f36 0x25125a2c0190e05 0x5c39849458cea) (w 0x1a025a4c0130032 0xf7405f80bd05a6 0x17d41ef83bf0db6 0xe8439f873d11aa))) (q (q (w 0x17d61f985fd0be2 0x2d860ca85511525 0x2d9e1ae835905f1 0x2dce036855b13b1) (w 0x13d25bcc4131621 0x156c1ca89d905ae 0x2df64c9884a85af 0x145e0bc85570a2d)) (q (w 0x2dfe00c80171579 0x155c01cc1750071 0x253c14c85169707 0xe8424987cd0f8a) (w 0x2c9a28bc3f30bfa 0x28da4a7c55702ea 0x1840d84b279096 0x7ec0a14b85857e))))) (q (q (q (q (w 0x25a413a88d3162e 0x25b413b8ad883f7 0x28ae515892084ef 0x8a456cc1710ca5) (w 0x21f413a877c9713 0x10ca5c5c4930f06 0x140c1ee8b8d94fa 0x28bc18987c7058e)) (q (w 0x9b436c806d0ab6 0x1aac4ce87b70a2e 0x124c1bc833716de 0x1c741ef89390176) (w 0xeec14c8a6b0e7a 0x19bc303873f11aa 0xfcc2f883a10bfa 0x1f743b443379716))) (q (q (w 0x13740a28153130a 0x2ec1e883b7066e 0x17f430387470e26 0x19bc49c83f30be2) (w 0x200219bcb8b099a 0x28e40c481951482 0x7ec13a8155119a 0x121c28bc8070f72)) (q (w 0x24e410e80bb0926 0x2e2c19b866f07e6 0x17d450b8aa0866f 0x55443687b5017a) (w 0x4cc432898513e6 0xcdc3f8879b0f82 0xf441db821315a6 0x24e405d8493099a)))) (q (q (q (w 0x1d1c389873d0e3a 0x235453583a10776 0x17f433786070e7e 0x123c24483f30be2) (w 0x1b6419b88088db3 0x1b662ad8312866f 0x1da600980171689 0x82411481df12fd)) (q (w 0x156c33a88eb02e2 0x1e6c3c8826d0f12 0x1ede09982130f1e 0x1e023eec67511d5) (w 0x2ec19b84870f6e 0x181c39f88d51272 0x17c41d085fd0cd6 0x5c440e47b787e6))) (q (q (w 0x28bc42985f5152a 0x17c4535883300da 0xe841f9826d0426 0x23aa520c73f11aa) (w 0x57c4b486e102fa 0x2ec06087a7014e 0x27dc41b4aa18426 0x2a8408785f50c3a)) (q (w 0x1a545208b790cea 0x121c1ae83d50642 0xeec0148a6b066e 0xe8413687b7043a) (w 0x2ec303873f11aa 0x17f41f9866b1272 0x2de441b45f58be2 0x8bc0c48a0310a6))))))) (q (q (q (q (q (q (w 0x1c7419b85f513e6 0x1edc10e82130e7a 0x1cfc46a83a104da 0x19ac49c80bb0c0e) (w 0x17d62f885fd07e6 0x17d442d8b79107d 0x2ec19b83a104da 0x181c39f88d51272)) (q (w 0x17f41f985f10cd6 0x212a2fac7b7043a 0x65436f822b02fa 0x2adc0af885d12d2) (w 0x1a0405380bd11ea 0x1f1425086db094a 0x17d44328851133a 0x2ec19b821d0266))) (q (q (w 0xa4535873d07be 0x181c39f88d50776 0xfcc2f883a10bfa 0x1edc109866b1272) (w 0x1ede0af89748beb 0xcfc31682431241 0x222449c80bb0bea 0x181c39f88d50776)) (q (w 0x17c41d085fd0cd6 0x90c11145f587e6 0x84c2fa84210c52 0x1cfc44489390176) (w 0x17c42fe866b0c0e 0x17d63c1842187e6 0x14243fe8b790ea9 0x25c440048f5843a)))) (q (q (q (w 0x2f40548ab707ba 0xe8436d84a50d02 0x1ffc01483f30bfa 0x25d40af8a3892e3) (w 0xa6c19f87f70c5a 0x145c250849d12e2 0x29ac24388090ffa 0x23541dd842111ea)) (q (w 0x222439e83df0742 0xfcc2f886070e7e 0x19ac49c80bb0bfa 0x10862fa821d066e) (w 0x2ec49c865b05ad 0x25cc209806d16f2 0x2d84435449d8fde 0x21aa28bc2c7059a))) (q (q (w 0x27044f981891406 0x104c0dc45f58426 0xb1c28b883d0373 0xeec373871d0bea) (w 0xe842848799093a 0x1fbc24383f30be2 0xcdc210885910ee 0x127656d8702866f)) (q (w 0x155c3cc8811102e 0x84c19b886302f2 0x108440384210fde 0x155c2be8524866f) (w 0x121c51d879a8843 0xb3c1ee4517866e 0x23d60ad89748beb 0x2dca4b8c79d0f4e))))) (q (q (q (q (w 0x140c288499d8826 0xb5e20982d69483 0x1b6c07380fd0d01 0xe6c58d40fd8846) (w 0x185438a439b82c2 0x1c5613882308847 0x26840c684230f82 0x2ec111899312da)) (q (w 0xf44249866f1272 0x2523e0c213090e 0xeec13689a511d2 0x2de44d249a190ca) (w 0x2684376871b0a22 0x4cc0b688650a06 0xfcc2f883a1044a 0x84c4f9886d10b6))) (q (q (w 0xf7405786968ddb 0x1cc07e835d0942 0x1bc1cd877900e2 0xa041418117023a) (w 0xec02b86a307be 0x24e438586f10dce 0x1bb405d80c5077e 0x207c51d877710b6)) (q (w 0x145c00287c1043a 0xfcc2fe85f10742 0x1472037c337090e 0x21d43d540718aae) (w 0x121c4c04073926a 0x5643b240fd8926 0x5743b3411782aa 0x18ea08bc1170f3a)))) (q (q (q (w 0x1ba454e428184a6 0xe843aa87f70776 0x14241f985fd0be2 0xa0c2ad897e8507) (w 0x166c2c282091002 0x1f643fe856b1096 0x24642c786710c46 0x1bc07e867112ce)) (q (w 0x1bc4048487066e 0x19c413b8a8e80df 0x9de211896c81fb 0x124c21b8823159d) (w 0xa0e0378449088e 0xa0c5808af115a5 0x1bc24984470892 0x21644ba883c8507))) (q (q (w 0x25c43d543378fde 0x82c2ad81ae8737 0x5e42ac81ac8847 0x261c12b82768a2f) (w 0x2b6454a845310b2 0xa0c03784870fca 0x263c38042778426 0x3440af87dd0de3)) (q (w 0x1c0610987810f3e 0x2b9238dc84b1305 0x95412787679096 0x1ce212ac2131712) (w 0x95406480db1212 0x1bc21b84530e02 0x1dec1098277090e 0x24323e0c06f08a6)))))) (q (q (q (q (q (w 0x1f76139884b049e 0x2c4212ac0d104a9 0x280c16687a711fa 0x27040c481950f5e) (w 0x6a43ac1330f5a 0x21d406280d51212 0x19ac303873d0e3a 0x1f0412a82130bfa)) (q (w 0xfcc2f884530e02 0xa0c0378437090e 0x22dc3f7470184ee 0x35448487028f83) (w 0x1f041098707018a 0x9dc3808b43116e 0x121c03784370506 0xa0e16381b884ef))) (q (q (w 0x29d440347019052 0x121c24984470f72 0x1e0a383c27700de 0x13c51747c184ee) (w 0xde417c82ff1052 0x25d43fb867509f6 0x135441448758fb2 0x3a41ee890d858e)) (q (w 0x1d5415084a50d0a 0x25d43fb8875053e 0x1f6421b84870742 0x1b5439e83df02be) (w 0x1e843e088430e8e 0xfcc31187fd08a6 0x39c19085fd0be2 0x1bc383844f083a)))) (q (q (q (w 0x69a252c2770fe6 0x104c3aa817513fe 0x8bc07c884b0bce 0xa640c980570462) (w 0x30c06783c10e96 0x1ee243ac15f0176 0x21d40fd84a50942 0x57c421873f11aa)) (q (w 0x188c22987a10f82 0xfcc2fe85f10742 0x1ff43ec806f090e 0x4d20fdc2770e0e) (w 0x201408980eb0106 0x195413987448227 0x129630a8673026b 0x1c1c3fe81fb100e))) (q (q (w 0x1bc21b848704ee 0x80c10481c083f7 0x1c1e2ad81ab04ef 0x7023e0ca750ef9) (w 0x4b40948079020a 0x104c1cb493584a6 0x17d607585f4872f 0x7024bfc179130d)) (q (w 0x263c4c0c27104d6 0x229c0c488650462 0x1f3c4f9886d0a66 0x84c1ae83630942) (w 0x263e10989f29307 0xb344d0c5030865 0x21942fa898f10da 0x3444ba8133107e))))) (q (q (q (q (w 0x215c355879b02be 0xf7c38e898315c2 0x202433586070e7a 0xfcc2fe85f10742) (w 0x113c41587f1083a 0x114c3da844710b6 0x21b2227c1fb00de 0xf7457182c709aa)) (q (w 0xa844d2868101d2 0xfcc2fa82f51056 0x1e6a4c1c3a10bfa 0x1ddc40449ff83f6) (w 0x113c43b89ff0892 0x20fa53ac06f03f6 0x2ec4028b790bea 0x20ac1f985fd0742))) (q (q (w 0xe0c0fb808e8beb 0x2192026c311009a 0xb1c21985030a2e 0xec0c98911009a) (w 0x1b45bc80c50e16 0xa644c188e9107e 0x1cf446a871d0782 0x17f42f883a10e7e)) (q (w 0x27cc436885b07e6 0x1363e787f10426 0x23e03682d716f1 0x269454d86e90781) (w 0x140c0b7808f107e 0xed44b6886503c2 0x196c55a8a9f0c6e 0xe842fa804d0c0e)))) (q (w 0x121c1f985fd0be2 0x207c4f9886d086e 0x1b6c0b087f10426 0x1ccc356841d0942) (w 0x216c0ad87cf12ee 0x21dc3bb845114ea 0x20ac03789ff089e 0x2d783f6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,76473007690306337933435037),(5,1153061709319774415),(6,1769950938648330244),(9,119860593524869),(10,954862087519248519),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(28,1044961022799356073),(31,161631296610313),(34,316944085596769595590292242453),(36,140204712960220),(38,19938386370805364494558282428080893271204576076444149842878484),(41,1532070),(46,122060220833945),(52,70125630574459423940616337),(55,38085074496031039651766357),(56,1062975421309026473),(57,725163659088871452),(64,887303695062114436),(67,4422080338314117699579800034803847),(70,67102983767833649421090950),(71,77379665184065854176043161),(74,68916741616796748334964884),(79,9408979012007151444116),(89,896324638145159302),(101,117108659953811),(110,8117540287063193264261),(115,2555846082366163931527589801771038),(119,2329489014506730311923869574332988127981508098561421967388),(122,1139548159779184797),(125,7859218291844841676948),(126,9408979010358152175775),(133,140199679279263),(134,15200648605271354777688),(137,26125523833384909359158592052449261603062376734737),(138,26125523834747035747821853432657438059536396206086),(139,725163654659670032),(143,837758051981418645),(147,549711874266461908909627220116),(152,70125667467947571225632921),(153,125906229469332),(154,9445881522749269852380),(160,67103352950413652806238343),(179,160531650748420),(180,161631296610310),(181,222105241542674),(183,1648386740299874350),(190,99517413433477),(197,11953940565911115702276),(200,127006881996969),(203,8560329705974398263431),(204,9335065929974743072916),(217,1769972931565568044),(220,1013420430365892761),(222,761196308493181061),(223,12751101991),(224,12483674284),(226,3969690553638714945877731433676775144420655140),(227,107598678058756990325727277),(231,130870204740245898366582796),(234,9445872497403912134830),(238,115457138711701987074465879),(241,108203214755541699464142895),(242,487342838059039030530517150028707184369696),(248,9408974512256620175567),(249,122057536045215),(253,77073670057377926176497749),(256,62870599741582824055120008),(263,972894627769155717),(264,247610980104290664207699984388),(267,66498779337639292866560134),(270,168),(272,1031427681311695017),(282,519972726879284732752113871844545516691474),(285,106390194929467785225043999),(288,959366238378950809),(291,114852675792886372512522269),(295,103915996954781),(297,139100905914525),(298,1148517422124474521),(303,968384432145899668),(305,519972726879255022191171031727895971479596),(308,115457138711701986000461855),(310,102762421323925919114084425),(311,1148557008100040863),(315,12483698857),(317,4686035998007800537158),(320,9445872506202152616093),(321,1013420428419604551),(323,981901280825409620),(326,1040453574210543748),(327,103367843513969610435764303),(328,108311694327940),(329,109411205955716),(330,116008275722372),(331,124804368744580),(334,3970011784181076550144649008511865683626762272),(340,12027736550504854511622),(341,12027736546106405347334),(351,954875284611965060),(352,1026932878649892996),(353,127005338443912),(354,1026937276964839556),(362,1648378493358686254),(363,6937032267407005889083613993689173),(371,13872528069060052295753),(373,1035945575865450695),(374,963883583378350214),(375,1035941177416278150),(376,1035945575462789254),(377,1035945575865442438),(388,8707894637619850805385),(398,9335065929974743187652),(399,118760477499525),(400,15053020595190753755202),(402,112709740839044),(404,113809252466820),(406,59157542118927522824365464420080042061),(407,120406322233476),(408,2515281263158786803703400460992540),(409,1720444885033213983),(411,76168230282957340233433160),(416,315820256148460409418912161102249963167880),(420,1044931332160127112),(421,140204712976574),(424,1062977070912282788),(432,564560506383721302858111033413),(459,68010268698594047796912273),(461,418470887030793775535081373724),(465,102762974748767778006278212),(466,65803926046316848081239311119546859552),(474,1153060609606852828),(478,12544200349672429617172),(481,1842030525603495980),(492,12617996333166656798742),(495,3383639),(504,1153060608197492955),(509,102762421346446116274118676),(528,1139536612960837796),(529,905316444975276168),(530,126941712488478997090025498),(551,38085775481317987873120341),(555,144294679154210597108698960016868626284550),(556,105181121517887267174752284),(574,115457138711705834291388478),(575,1135030266232471708),(578,2596440618179371292501449307193376),(581,871548477969045275582340005917),(582,114852675792889672658362413),(587,871548476862200092715202641951),(590,623991903733107478416447275132),(594,1148557008301703388),(606,9408830389920510238877),(618,127008962560169),(623,8596993480850920480900),(624,968384432145957017),(632,881448370657337257603008897060),(633,972888031773327513),(643,15436906723),(649,107600485893723258083909700),(650,103065649051637140989607996),(652,1139548160517742812),(678,130857387729065),(687,14093884498194169970782),(688,13134604256868827963428),(692,98967992909854),(693,9334863218507514675296),(694,122060220711091),(695,4650260735986674004680959797062793231340314690),(699,1639378441399468108),(700,1639370194458083372),(701,1639378441399271468),(710,77380550686333686760734924),(715,8523422693281852891271),(716,21270224108098994920349051613742800928),(724,1144045712428351662),(725,1013420428419661977),(728,41542756366464754641788249889726767189),(742,309516445471746788331390205984),(745,140203236565190),(748,9445872500153563455641),(750,126035018231867610875183154),(762,255937986550746943811739435736716183456037459940581397),(775,20740322734999237772594114490386339924229994530750893320757252),(782,1148555905836744852),(783,1017933926738911410),(784,1144052860663316666),(791,8560194582591139020881),(804,14093889002892771967038),(805,9335115471767049961629),(809,17114243244),(816,15503704236),(829,1751936540138848260),(830,106390194929471083625316381),(831,1643872141999194156),(832,1787965337157812228),(833,314471832406338143370275766292),(834,1842008532686258180),(835,1032474637598514425730978979908),(836,1032480683002335215376782622780),(837,21270041497080665636292930020198367264),(838,1044961022799618244),(839,119860593524888),(840,3350797),(842,3350805),(843,2435105338364073656324),(844,1153061709319880876),(846,3350807),(848,3350811),(849,3547421),(850,3547423),(851,3350821),(853,3252519),(855,3350823),(856,14352044320389790793794),(857,14499618272979467206722),(858,1783483730447679532),(859,1044931881915850887),(860,990910679707459732),(861,14794766178158820032578),(862,14942340130748496445506),(863,4549814823795215699291035257717621498978050114),(864,3547457),(865,3219805),(867,2150183033198643116711202311913476),(869,3252551),(870,103669226351078687398985736),(871,103064763441275221303672900),(872,21269757543346214365297005674463756296),(873,3481929),(874,3514697),(875,3285359),(876,7674750867053080813704),(877,14610298737421724516418),(878,92368775725188),(879,1026900988382969956),(880,900800198816596040),(881,17614096561584327188257083268694155310),(885,12581251484149852373052),(886,345756962003184190004471051471618195513429),(887,3514709),(888,66497598579374392717058196),(889,841837009926003066741935742996),(891,2596457951153752739106110197465117),(893,3514711),(895,954843394345042004),(896,69521536473415198771437639),(897,1134987379439861884),(898,9445872502353056833712),(899,7416428880081804624008),(900,105015844151461),(901,1143994578694602878),(905,3514721),(906,11745411231),(908,123708548317337),(909,17114169513),(910,3383655),(912,3449191),(913,3481959),(919,963850593599782998),(920,1035908187637710950),(922,118757994471557),(923,124826092412252981700476978),(924,83572682702980),(925,1008886589873487968),(928,38690238382111505666170940),(929,4722834908913777418262),(930,9445872513898734149806),(933,98965845491844),(934,657604719426961424),(935,118761685950662),(936,8117378109642684268640),(937,9445872496856035664072),(938,1026930678283542597),(940,3137877),(941,115457138711701986202050622),(945,14130782455302707347488),(947,1148515773259808937),(948,1135026966690889852),(950,12986944728738600509472),(951,38689906336215678711308310),(955,9372085499666247958556),(959,1031442526463664276),(962,1031445275377049801),(963,9335065928324669931654),(971,144296340892049234050952926176814825660422),(977,792726454291046533),(978,1031448572636463213),(980,84122639433756),(984,139105066721452),(987,8301940149613669589140),(989,871548476862227118710610714641),(990,711649014467035166),(992,1148557008099803166),(997,1044962122311188615),(1000,1031441426146336915),(1001,8560081978854747472005),(1002,1031448024021803144),(1003,812121612837113087063264665670),(1005,815249400700018821),(1006,9408699764637844086932),(1007,103366958029716727928627222),(1008,1153052358302605393),(1009,21270224100671354205007912149505785888),(1011,13208724497336866889801),(1012,37480722203628425615786021),(1014,115461676840433199319269470),(1018,1031448023216103557),(1026,262471398990104467994314973190),(1029,1148541614467629209),(1030,633901773121805018081938186396),(1031,8302007727800893153481),(1032,1031423831812808851),(1033,127006345150633),(1034,1148541615004549255),(1035,1031423832416788613),(1036,959366238378991749),(1037,881448370657337264749968695332),(1038,17114218668),(1039,99517144965253),(1040,1144053405720756252),(1041,9408979009256023064604),(1042,990890882524741732),(1043,1067469673342738564),(1044,1035937877538299975),(1046,9445881513402145570985),(1053,555404296048233203809773628726184908439614),(1057,113648325013501103934603352),(1058,4259615216966928964569845422441027113862021148),(1061,17114325164),(1062,628949710179481965755464671304),(1067,119688268305299409180672066),(1072,1139536613296603300),(1076,29318886244503920442392580),(1080,2150158273491421285300415744196626),(1082,3791473809152653924944410236798879723401420882),(1084,103366958043230825345597513),(1085,103366958043227526810714191),(1086,1556661),(1087,846776247090651269),(1088,115457138711705835902058558),(1089,103367511432038939215175702),(1090,14093889002891698135102),(1091,3416421),(1092,3416445),(1093,1153052362061512877),(1094,3969701444668460683721371039789678994821513282),(1095,9408911456363406213310),(1096,1071984270166614182),(1097,65969876167093161339265914265216925700),(1098,1013432525396541470),(1099,77380587570808037050065044),(1100,1153061709319864540),(1101,3383679),(1102,38388006981251043833643039),(1103,123709488226505),(1104,484582695882368074248633490742018696577090),(1105,130304208502884),(1106,1013420428419653785),(1107,108203214782563847118823494),(1108,977380085454241864),(1109,4686036001856561020990),(1110,8302025742199402438809),(1111,9445746394417134690464),(1112,8458081755156237015113465927999565),(1113,1130533264413204676),(1114,9445746397716005191881),(1115,9408979012007554154677),(1116,1148557008301686972),(1117,2596462895357238023783994054197280),(1118,21270224100671354684636769964616515616),(1119,3468379745758919294996),(1120,12986944728738264907808),(1121,1720444884831944766),(1122,9408979012007419617453),(1123,977365238222061640),(1124,2596435662792178415199233025638431),(1125,7969804157050457587742),(1126,17114120351),(1127,1148541614803321039),(1128,1639370194458026028),(1129,17114218655),(1130,3416405),(1131,106691983639995675218427924),(1132,1139538264443338948),(1133,97866736451614),(1134,140204578291884),(1135,1044962122311188649),(1136,1040450275608510665),(1137,1013428127752511641),(1138,1139548160047980764),(1139,118211593625671),(1141,1153061707239014572),(1142,999917878962102407),(1143,6863004042621361627236),(1144,13208332683068834390054),(1145,1026943867390058592),(1146,8301940149613803806868),(1147,8117540287063462060180),(1148,2576128491667288936085707345477676),(1149,9445746396615218036889),(1150,8006589573650897764380),(1151,8449622216635707965641),(1152,900804048113533000),(1153,107598936367218867256721444),(1154,972894629648343176),(1155,1143998427991883860),(1156,11946762375),(1157,117110606307475),(1158,8449509604651837349959),(1159,8560185559446818193543),(1160,12752068743),(1161,140203236565158),(1162,891805644482478215),(1163,1139536614571548801),(1164,1153061709319749822),(1165,7969709598505209856136),(1166,3252503),(1167,1139528917520195737),(1168,12617949332),(1169,8560262140434176327816),(1170,1153060606586618013),(1171,107900356057288093106585673),(1172,1040442028197224580),(1173,1071984270166769833),(1174,139100368904340),(1175,12752117929),(1176,141304223744096),(1177,113643749941746546684657737),(1178,626464157218668824716580651153),(1179,3449209),(1180,4722834907814265790484),(1181,141304224186464),(1182,8302007697010741903496),(1183,1013428677844189343),(1184,1728678),(1185,9335052421375286984858),(1186,9408852906269245431961),(1187,102763306749625409193877524),(1188,9445872513899069612189),(1189,1144045712428294318),(1190,9445804950007913750725),(1191,125907236135081),(1192,1044930232648499336),(1193,9445795942808658747561),(1194,9445872504002324045993),(1195,4686036001856426803260),(1196,9445777926760882086064),(1197,448172984459752826362003103817),(1198,7969898751339095335045),(1199,8560320698775009566884),(1200,871548476862218111511355981841),(1201,3449175),(1202,115759001083088888255889478),(1203,1153061709319880926),(1204,761196308224704647),(1205,2556298354554948778808792042913017904899554999952411344902),(1206,139100905971886),(1207,21270041544125409628180879924118421533),(1208,557124100550373124896297566236),(1209,9298185943824139460677),(1210,8301940149613870915732),(1212,103367843486943064869191750),(1213,1139531116677685405),(1214,9335097462319832735940),(1215,125906699329705),(1216,12819202207),(1217,65969876503835520785959679534270291999),(1218,67707742059738821945401492),(1219,12617949348),(1220,810727104274112585),(1221,1040433780048076967),(1222,115461234177122225445879926),(1223,15503630505),(1224,103366241173637),(1225,99517749108884),(1226,8560081976655388778629),(1227,9335097462319832473764),(1228,1035920832222511120),(1229,841834289141892124979080306756),(1230,1013420430231675033),(1231,1071984270166704294),(1232,886453928529973984460441960454),(1233,1153061709319880894),(1234,9371972920119111884869),(1235,8560320698775009263749),(1236,1148555359906676895),(1237,129757876101316),(1238,137454121820307),(1239,7674606730971398152334),(1240,4686036001307006525513),(1241,6652887869636691537966286678171653),(1242,87971199090697),(1243,9445746396616225054880),(1244,9298019300196190748820),(1245,68010194889103605864071327),(1246,1126024166086426771),(1247,115457138711705833821421599),(1248,1482918),(1249,9445746396616023679136),(1250,9445872504003465158832),(1251,139650795937950),(1252,1013430327178879174),(1253,118761685827731),(1254,102762421305909871135719444),(1255,972875386315767943),(1256,1153060607123431581),(1257,13356122247),(1258,314470321470415540720478142508),(1259,1044961022799421613),(1260,8560302678878136598664),(1261,972895731307847815),(1262,8486475169637500076200),(1263,1040449725517078681),(1264,9445746397715669524640),(1265,108207678930658481849024550),(1266,56497382744171945496208457852261122116),(1267,1071984270167023814),(1268,118211661340804),(1269,107601666485341776270606372),(1270,103366240837765),(1271,1153060609606852796),(1272,7969952822025031950489),(1273,15503605929),(1274,124807187701924),(1275,1153061709118496990),(1276,9445746397715736240273),(1277,968391031027835033),(1278,1153061709319487663),(1279,45943830202301224927813717),(1280,14093889002893577216031),(1281,1612345298226036774),(1282,1026930676807311390),(1283,1031423832416747653),(1284,1482927),(1285,882804491333451876),(1286,990910679573217413),(1287,108203214782563847118823462),(1288,38690238382108756685332500),(1289,9445881521098727366875),(1290,1148541614534877394),(1291,1612345298225651719),(1292,1359935),(1293,516135),(1294,4686035992510107738141),(1295,1728702),(1296,17047134356),(1297,13023977841670218383448),(1298,131404995559591),(1299,1031442526463713481),(1300,17047715969),(1301,1153061709319413908),(1302,14020097521899197399100),(1303,140203236073608),(1304,66498890031610683836121220),(1305,7969952822021810364549),(1306,846786653983331405525146026057),(1307,1153061707239112876),(1308,98966516506685),(1309,140204712902837),(1310,116009819324548),(1311,126034354072504369630814285),(1312,107598678058758090038738980),(1313,15302295669),(1314,125357748813929),(1315,9445872513896452366510),(1316,130857387237542),(1317,1148544910586355878),(1318,8412697195593711812805),(1319,140203236540585),(1320,140203236565161),(1321,4203989953799610364607341038379338966522994758),(1322,138003206561990),(1323,871548476862213607912533917727),(1324,8043748802220925706372),(1325,1144034165945630846),(1326,12987079838376353505309),(1327,1153060607593251003),(1328,9335025395928628043977),(1329,62870636594536924620849285),(1330,106390195055573523063570461),(1331,990910129817329812),(1332,14020102025498824769595),(1333,12544308438262711230531),(1334,37480722203628425615786028),(1335,1040453574143418569),(1336,140204713033950),(1337,1153061709319749791),(1338,38085074496032139364720725),(1339,108312969494662),(1340,1032478869355459471039554797618),(1341,972895730300952708),(1342,108203214755541699262603271),(1343,9445881511203122577584),(1344,107598678076773038438522948),(1345,14093889002893308944478),(1346,210015244501051),(1347,123314344747336099095494722),(1348,8560194582591139094664),(1349,981897982156251301),(1350,1026940575633997924),(1352,76473265944723369867157661),(1353,1148545463832068262),(1355,118761685827679),(1356,71939646596761015184359593),(1357,886400735498763035597200875593),(1358,886400735498763035597402202185),(1359,139105066647721),(1361,127558852821167),(1362,1148557007965823133),(1363,140204712566957),(1364,981902380337037398),(1365,174245675710953281636949050634172675366932),(1366,1148557008368713906),(1367,135120634614169604),(1368,8523368657784785150088),(1369,68916741670855888258367620),(1370,1153060607593193645),(1372,21270224108098389977810386484313161760),(1373,9445746397716005167305),(1374,8043708269822869651590),(1375,871548476862200095464049188896),(1376,1153061708312854651),(1377,1040450275608510599),(1378,70125667467949770584162437),(1379,574473094970082794893887996036),(1380,574473094970082798742581878982),(1381,118761685926095),(1382,21270000932261458332952081026183856148),(1384,115457138711705835902189662),(1386,1153061709319676109),(1387,7674633752569565028492),(1389,1044928033289609351),(1390,108203214755541699263078479),(1391,1765480330611507246),(1393,103366958002694580072947734),(1394,104465551450281),(1395,8781695141208057831625),(1396,160536012824580),(1397,1148544913740734662),(1398,122060489285830),(1399,13023977841669412946003),(1400,139100368904345),(1401,1801456345166266374),(1402,12987084341976450637853),(1403,1556519),(1404,77379554463060768935116959),(1405,1035950524204638342),(1406,118761685827750),(1407,7969898762884168753285),(1409,3791284592382614675654533647004025938885451782),(1410,7785431306752970793092),(1411,1031427680908943508),(1412,117110136447109),(1413,1035950523265114246),(1414,70126147096801536703266948),(1415,21270041544125409628171872724058374161),(1416,972888031773270164),(1417,564567156693471053444235296900),(1418,1139532763596046366),(1419,761195758468890769),(1420,972894631594926228),(1422,106390084249006641569767455),(1423,8560262140434175819909),(1424,999917878962151559),(1425,9445746396616225038496),(1426,981897982155816976),(1427,140754602934444),(1428,1139528917520589001),(1429,114852675792889672658288685),(1430,68010268698602297154412704),(1431,106390194929471083827011616),(1432,130857454854310),(1433,263409364281494835454429460633451760292392660738883616),(1434,7859209275848755658886),(1435,972888031169290375),(1436,9408852908469007302810),(1437,70125667467947571359850649),(1438,68010268680583500598075549),(1439,122060489294039),(1440,628944875140655635248625090734),(1443,9445795942808591663279),(1444,1035947774888738918),(1445,1044962118485704840),(1446,871548476862218111512295505951),(1447,871548476862218111512295497757),(1448,1071984268623061157),(1449,972870438983245969),(1450,1008926177124515936),(1451,9445872507302469804233),(1452,262470492037476332790507159556),(1453,812120101421584155593287475268),(1454,12618144956902162448454),(1455,122060287959187),(1457,103367511432038389123719238),(1458,1153060608667254963),(1459,99135754559057272326660164),(1460,12618144951404268740681),(1461,103915929854108),(1462,2435096331165020241924),(1463,119687567288493311217205314),(1464,115457138711690440927273022),(1466,17614096571487847391846150224063021060),(1467,990909029500002437),(1468,1013420428419604628),(1469,963883583378350217),(1470,1148522920488091796),(1471,119860593524916),(1472,2150187984958800258232302042628102),(1473,125909249401001),(1474,4706043976286440924873786215661721),(1475,14020097521899197530204),(1478,886453928529973984460240633879),(1479,972894627769245832),(1482,65289336770480575704268934),(1484,122060287959206),(1487,8560104494653659881605),(1488,6235715655576511996049),(1491,972895731106242695),(1492,8376927351593283010995480424947750),(1493,8302007721201071358023),(1494,1035941177416278183),(1495,871548477969045276132096270416),(1496,8117540287059636330629),(1497,69823768117495883099267225),(1498,1908965),(1499,448172984459752826362338648137),(1500,945824880326280696911385862223),(1501,881448370657337264748827418629),(1502,15503704233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1977853,get4 s1977853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1977853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf041da808f1349 0x9fc55a8113153e 0x235439e86070cb6 0x1bf437a83df0d4a) (w 0x1f3c3bc84a105ae 0xe840a2815b02c2 0x121c1f985fd0be2 0x216c037882b086e)) (q (w 0x113c43b877714ea 0x23e0fd89ff0fe2 0xe5c1e08983107d 0xe8439f804d11aa) (w 0x216c3f883f30be2 0xf02026c12f0d56 0xb344c183790d9e 0x1c6432d883f09f6))) (q (q (w 0x39c2fa804d0c0e 0x17f42f883a10db6 0x107421b848707e6 0x114453a885b1056) (w 0x27cc436806f0eee 0x27fc2278877103e 0x23c0fd87f10426 0x8c4138896c809b)) (q (w 0x14cc432818912fe 0x26945b340e7914e 0x181c38c8917107e 0x1c9438e86d50e7a) (w 0xd8c25087cf01ce 0xfcc2fe85f106ba 0x84c4f9886d10b6 0xed44d240e78fe2)))) (q (q (q (w 0xb341bc8a9f05f2 0x196c41f84fb156a 0x1b4c39e86070e32 0x39c02686f907be) (w 0x84c4f9886d011e 0x121c1f985fd0be2 0x113c43b89ff086e 0x29d442d806f0fe2)) (q (w 0x1360fd880903f6 0x21a2037c1790841 0xf5c3b680290086 0xf7c38983bb14d6) (w 0x1cf43a380a911aa 0x181c3a189390e7e 0x17f42f883a10cde 0x208c3cc408f87e6))) (q (q (w 0x10dc22384490f06 0xc52073c04d011e 0x5144c241138ab6 0x2ec38984d703f7) (w 0xedc30389390e8e 0xfcc2fe85f107a2 0xdc4263427f899a 0x226216bc9191346)) (q (w 0xd8e338835d8b0a 0x25b21cbc58f114d 0x2d5c31a85c503de 0x170220ec583071a) (w 0x9444b682770b46 0x160c3198635068e 0x95440344338c2a 0x1f62227c7ef0f66))))) (q (q (q (q (w 0x2552228c79f15e2 0x1eec3fb86710ab6 0x23043dc876b06f2 0x19bc0a2815502ba) (w 0x162c15387fe8943 0x3a431c83a50d02 0x64c46687b9029a 0x33c06183c10e96)) (q (w 0x96c25089850176 0xf441db8aa50e36 0x10c00284cd0be2 0xe842fe83f307ae) (w 0x5c44c344a18c2a 0x1e84263c65304ae 0x113e22784510942 0xc4c0a983990ed5))) (q (q (w 0x6400b801a8627 0x235422744518026 0xf7c3a387130e7e 0xfcc2f886070e7a) (w 0x10dc33787430bfa 0x39c0478449088e 0x75c31d40e7809a 0x156c10485850362)) (q (w 0x4cc42841d78ce2 0x2df443e444f8ffa 0x40c09344a18426 0x17d602289388a2f) (w 0x24e405d8a2b0f31 0x51c0f182848c6b 0x93455787910f26 0x70c2fa82610d6a)))) (q (q (q (w 0x1c6c099887d13e6 0x2ec3c08a690426 0x1c7444487490d82 0xf7c1eb80430d02) (w 0xeec01480a90e7a 0x235453589390742 0x17c42fe86070e7e 0x78e026874307e6)) (q (w 0x78c31a86730f31 0x1e620f1c0e70f1e 0x1e040f1866b098e 0x32406d873883c7) (w 0x1dec3ee80c98ef6 0x84c43e822f0326 0x1e6206dc78108a6 0x1e0406d871b118a))) (q (q (w 0x39c0f184370f1e 0x1b451740db8f06 0xefc05d84a083c7 0x181c39f88d50742) (w 0x17c42fe83f30cd6 0xc8428482d106c2 0xcfc30684570422 0x934342862d0c52)) (q (w 0xeec0548045017e 0x222446a8005077e 0xf5c02182c70e7e 0x17c4303873d07be) (w 0x1d0c1d085fd07e6 0x9543d540458cd6 0xb343d742118fca 0x84c12a89f30f4e)))))) (q (q (q (q (q (w 0x57c378425596f2 0xcfe3cf865301a2 0x84c484425584aa 0x31406a801b06c3) (w 0x10dc19f825501a2 0x20443a6425588a6 0x15c03380610ee6 0xf5c12a8210867f)) (q (w 0x17c4303873d07be 0x19ac1d085fd07e6 0x1d2a108c04508a6 0x1844f982558436) (w 0x25a45bc80f11052 0x57c3ec83a110ea 0x15c081874a88af 0x49e078812700c2))) (q (q (w 0x8443fe84570f41 0xf7c1eb804508a6 0x181c39f873d11aa 0x17f42f883a10cd6) (w 0x131c42c404587e6 0x5c36e42118fca 0x12cc254846d018a 0x28ec46289930fb6)) (q (w 0x115e3f782130ca6 0x8bc0c98aa70e05 0x31406a82130ca6 0x11410884570942) (w 0x84602680e701b6 0x15aa22bc2991339 0x201c1f983a104da 0x65452544a18fee)))) (q (q (q (w 0xf7c1eb882913e6 0x17f41d084a10dce 0xf5a250c7d907e6 0xefc37383df1756) (w 0x1b45bc84130176 0x17f42f883a10942 0x8443fe87d907e6 0x13407380db008a)) (q (w 0xe542ad85c28943 0x1c9437d8b628ad7 0x3f625b80fc8beb 0x2c0a0ebc06d03ad) (w 0x17c41d082c910e2 0x23c2164c44107e6 0x17f43fb88290bea 0x8bc0c481d71002))) (q (q (w 0x8243a88b65105a 0x1f641d0871b0b0a 0x8443fe88070ce6 0x36c02284a1086e) (w 0x2a4a022c04d01ce 0x27ca06dc1950aa6 0xa644a740e78436 0x166c10485bc83af)) (q (w 0x16ac41e42118aa2 0x111c334827e8883 0x179c2a888de8943 0x1143cd45bd93e6) (w 0xb344c7886c8beb 0xf7c5bc83d7107e 0x1284303885b0e7a 0x17f42f883a10cd6))))) (q (q (q (q (w 0x1fc42fa804d07e6 0x1bb231ac0bb008a 0x1fc405d804d011e 0x20fa35ac0450bea) (w 0x1c5c5bc83df146a 0xee4224851110b6 0x263c43685030d6a 0x4cc112886502da)) (q (w 0x18d443b88210426 0x17f42f883a10176 0x1fc42fa804d07e6 0x6e441f4635808a) (w 0x21b41eb82cd058e 0x216c373898f07be 0x17c41d0808f077e 0x17d402683f30bfa))) (q (q (w 0x1ad602286350fe2 0x1284224877710ed 0xa0c1eb46cf8fe2 0x20fc1f985fd0742) (w 0x17d4367885b0fe2 0xa0e35a8045009a 0x1bd446a84570781 0x17c41d0883f0506)) (q (w 0x216c31a87f107e6 0x1342fa86b50d9e 0x10845144283808a 0x269439e81790c0e) (w 0xf5c45f83df0532 0x21b414182f5059a 0x17c41d08635131e 0x1fc402683f30bfa)))) (q (q (q (w 0x18bc11d404d808a 0x237a141c7970ab2 0x115e2a989f30bce 0x116022804d1011) (w 0x1360b685710a1d 0x25b4287c18d0e29 0x25b44c0892e8beb 0x201434286be8c5f)) (q (w 0x6ba31ac0bf017a 0x2cda26fc1a709be 0xa845ba46b58826 0x93c4c08ae48d7f) (w 0x5f6109887f02fa 0x18be49089930c5d 0x142c39b80ad02d5 0xee43638a69170e))) (q (q (w 0x182c33285f10052 0x5f43bd416b8d7a 0x9c574450b8e72 0x1e4c28185110a1a) (w 0xe840b586c78f22 0x126c44488870e7a 0x1a9c30588b1093e 0x181c39f828b0ade)) (q (w 0xfcc2fe80450cca 0x8744c781330be2 0x29c484850a8d9f 0x1e4c15382d30d0a) (w 0x4cc109828b0f22 0x1b3c1e08a11131e 0xa2c2b7821d11aa 0xe8439e83df07ba))))))) (q (q (q (q (q (q (w 0x11433286070e7e 0x142e2f883f30bfa 0x263c2858ae30f25 0xe8439e83df043a) (w 0x17f402286650c0e 0x128c3be85f107e6 0x19dc4f2450b808a 0x18bc3cc46cf84b2)) (q (w 0x24b43d7462f8426 0x1eb2369c98f10d6 0x1df2373c863125a 0x874285862f8c5e) (w 0x1b1a285c0450946 0x15bc0b586c78d4e 0x221c39e83a1000a 0x22c424f849b1112))) (q (q (w 0xfcc33286070e7e 0x11430585f10bfa 0x1ba610e898f0266 0x1e442b7829f0d8d) (w 0x181c39f8887000a 0xfcc2f880450cca 0x263c09986e90bfa 0x285c4d046c7843a)) (q (w 0x23ba374c7910f26 0x93c0948229020a 0x1eb43e2815703e6 0x1abc37441058266) (w 0x1b1c1e082890ade 0x1c7439f88d50742 0x17c433286070e7a 0xf5402285fd07e6)))) (q (q (q (w 0x874285898f0266 0x114251821d0c5e 0x3be2c980ee8253 0x142e3c8817910c1) (w 0x1a143c48321054a 0xa9614c80290d7e 0x2ec50883610191 0x1c1a363c0450cca)) (q (w 0x2644128896d031a 0x29c07281770056 0xc843c482130d0a 0x17d44bf402b8512) (w 0x17d6153879101cb 0xac22b82d30f25 0xb1c24f849b0f12 0x1e4c26a87908ddb))) (q (q (w 0xb1c3768ae3053e 0x17f41d083b707ba 0x1df42fa83df07e6 0x39437446ed8946) (w 0x84c37683d513e6 0x1c742fe877d0f32 0x126c35e86ad0946 0x43c1448045093e)) (q (w 0x124439e86c70662 0x127c24d8939067a 0xe8405d83c10512 0x1994303873f11aa) (w 0x17c41f985fd008a 0x15e2072c21d0252 0x5ac5958b87053e 0x22242fe83a10772))))) (q (q (q (q (w 0x199445886bd0e52 0x4a630585f107e6 0x5ae22789751069 0x1c0568a790555) (w 0x9c52082aa8513 0x5ac14480c10002 0x1cc20b5c8870266 0x5f63d787c702fa)) (q (w 0x654115898d0a7d 0x2b42ee850102fa 0x1cc2056c213014e 0x263c3d787c70a2e) (w 0x25a405680c1003a 0xf74163816b15c6 0x182c243889b07be 0x1424f86b30d92))) (q (q (w 0x124425180730936 0x3b400080c0815b 0x10dc22980ad0152 0x1cf41d081290776) (w 0x126c251821d11aa 0x1a5430588b1093e 0x394002856f0d3a 0x11433286070e7e)) (q (w 0x2b62f883f30bfa 0x41614f8105089d 0x263c4298975106d 0x145c370416b80e6) (w 0x15c08289710f7e 0x26145bc80f100c2 0xf04508843700e6 0xf441db80ad1272)))) (q (q (q (w 0x181c39f88d50742 0x17f41f985f10cca 0x1142518491090e 0xbfa056c0e5043a) (w 0x181c3a386d5136a 0x4162fe83f30be2 0x41419b8af10735 0x1403983310672)) (q (w 0xf7401e82fa820b 0x1b5439e83df059e 0x2de43df417d8e8e 0x25b449782710f86) (w 0xaae42682899242 0xee4082880502fa 0x181c31e83a107a2 0x17f41f985f10cca))) (q (q (w 0x127c24d84a30922 0x394002821d008a 0x25b449042cf815a 0x25cc3e2815b03e6) (w 0xbd414f8133089e 0x128c248848703e7 0xeec05680e5043a 0x181c39f88d5059e)) (q (w 0xe842fe80450cca 0xf4415583f30be2 0x11425184910c7a 0xb3e056821d01ca) (w 0xaaa17fc9810461 0x2b416783c103e6 0x235431e83a107a2 0x17c433286070e7e)))))) (q (q (q (q (q (w 0x124424385fd07e6 0x87407280450946 0x70c14f80ee815b 0x26043d387af0c8a) (w 0x244435a898f04c2 0x1cc3d5879d0036 0x226c444860b1422 0xf0419e80050e7a)) (q (w 0x181c39f88d50742 0x24e42f883f30bfa 0x2602077c0450cca 0x24440c981a703a6) (w 0x1c0c0bc897f00ae 0x5c44c041f390c6 0xaae4b68911130e 0x1bc06a80c50dbe))) (q (q (w 0x143c06280d503e6 0x25b40f681a680df 0x25fc02b89110326 0x1f343e287bd02f2) (w 0x1be06a80c500de 0x2ec1e08299053e 0x181c39f88d50742 0x17c41f985fd0cca)) (q (w 0x21640ad844083e7 0x1b84452873a859f 0x244413882aa8737 0x1efa155c2cf0736) (w 0xaae15587c3133a 0xf0414c80ef03e6 0x2ec06880c501aa 0x1cfc46a83a1015a)))) (q (q (q (w 0xfcc2f886650c0e 0x127c25184910bfa 0x2b6072821d008a 0x39641a8b7910a1) (w 0x1cc3d388fd09e5 0x247442b896a8737 0x182c45580ed04ca 0x226c542873f0666)) (q (w 0xe841eb80430516 0x17c4303873d07be 0x19943a185fd07e6 0x7a416a43d5808a) (w 0xc6c0ee883b03d3 0x1a741dd81050dae 0x3b415080bf0d36 0x87439f88d50d2e))) (q (q (w 0xb34021828b1136 0x1d0c05483d507ae 0x1cf41ef83a116d2 0xfcc2f886650c0e) (w 0x41605680450bfa 0xeec5b689b31089 0x99c30886bf0c6a 0x1cfc46a81051402)) (q (w 0xa2c3a386d51136 0x2a41ea83d70086 0xf7c1d08b690e86 0x17c433286070e7a) (w 0x2b402285fd07e6 0x2804481833e820b 0x9c36880ed06fe 0x1a7407b8145003e))))) (q (q (q (q (w 0x10544c28b6d0772 0x133452e808f150e 0xf441db80a9020a 0x1c4c44d873f110e) (w 0xf5c021828b0e8e 0xbd410e80ad0e86 0x1cf41ef83a116d2 0xfcc2f886650c0e)) (q (w 0x1b7a082c0450bfa 0x3c44b480610266 0x4cc3e241dd82b6 0x77634b80a703ba) (w 0x99c07482c91089 0x113c0ee82d58666 0x23020eec0430516 0xbdc0ee84cd03f6))) (q (q (w 0xf0419e82a1053e 0xf441db81051272 0x1c4c44d873f11aa 0xf7c1d083d70e8e) (w 0xfcc2f886070e7a 0x199405687430bfa 0x7ca082c21d008a 0x1cf41ef8b6901de)) (q (w 0x2ec06a80c501a2 0x11433286070742 0xb542f883f30bfa 0xf5c021828b1136) (w 0xcf43a1873d07be 0x1cfc46a83a10782 0x17c41f985fd0c0e 0x11433280bb1272)))) (q (q (q (w 0x128411d806e81df 0xa6414f82f701de 0x235408280bb0782 0xf5c3a387130e7e) (w 0x1cf41ef83a1015a 0x17c402286650c0e 0x1be10e85fd07e6 0x5ac19b82d107a9)) (q (w 0xe6c03989850d9e 0xedc34b8029017e 0xa2c39f88d507a2 0xf7c1d083d70086) (w 0xfcc2f886070e7a 0x19943a180a90bfa 0x4cc0724073808a 0x1a140148bba81cb))) (q (q (w 0xd7c072832d0642 0x99c2ea86110c92 0x221c46a80731402 0xa2c10e889b0e7e) (w 0xf7c1d083d70086 0xfcc2f886070e7a 0x1d0c054806f0bfa 0x1ce0228665015a)) (q (w 0xa141218b070dcd 0x4e4288809301df 0x99c07f83810baa 0x3b435086e51402) (w 0xd5c48e8a870d66 0x51401388c1074a 0x10e44c28b6d0772 0x297404784a1088a)))))))) (q (q (q (q (q (q (q (w 0xedc0548073099a 0x1d2435286c107a2 0x1d1c389873f110e 0x10c145889b150a) (w 0x1cf41ef83a107ae 0x17f41f985f10c0e 0x11433280ad0e86 0x183a039c06f043a)) (q (w 0x23e14585f1087e 0x41614482cf0f99 0x99c07486851075 0x394153808f020a) (w 0x10c145889b0cca 0xe842fe83f307ae 0xa12047c33d07be 0x275459980e5838e))) (q (q (w 0x41628186490b26 0x99431f8169141d 0x2c428185dd020a 0xcf444380ed0f2e) (w 0x2ccc077416b8872 0x99c32481050b26 0x24743558b8102d6 0x51446083a506ae)) (q (w 0x29742508439130a 0xf0419e808f099a 0xf441db80731272 0x221c46a87490d82) (w 0x1d1c389871d0e7e 0x10c145889b150a 0x1cf41ef83a107ae 0x17f41f985f10c0e)))) (q (q (q (w 0x11433280ad0e86 0xaaa039c06f043a 0x20d2047c39b08a6 0x3be209844111ca) (w 0x214439d85590d6d 0x3bc07c41dd9066 0x5840dc877081df 0x77419f82c701de)) (q (w 0x92414281fd03fe 0x1a145c082a713aa 0x211441d835f028e 0x3a430486110c92) (w 0x23c1998a0104ce 0x226c54287490d82 0xe841eb80430516 0x17c4303873d07be))) (q (q (w 0x19943a185fd07e6 0xcf414c8437008a 0x18e42da86d8811f 0x1fb40fb896d0e8a) (w 0x1b41098911122a 0x12843d387b30036 0x10dc14c808f14ba 0x31406a89390782)) (q (w 0x1bc03980bb01a2 0x1c4c44d873f11aa 0xf5c163821d0e8e 0x1cf41ef83a1015a) (w 0x17c402286650c0e 0xf52037c5fd07e6 0x23541d083c10152 0xfcc2fe86070e7e))))) (q (q (q (q (w 0x11433287430be2 0x23e4c7879280e7 0xf7c1d083d7059a 0x17c433286070e7a) (w 0x87402285fd07e6 0x1ca077c06f015a 0xf5c44d855f06be 0x181c39e83df0742)) (q (w 0xfcc2f880450cca 0x2ec31740738bfa 0x1cfc46a83a10782 0x17c41f985fd0c0e) (w 0x140c19641dd8cca 0x21140f9c88711aa 0x99c08a87930f22 0x1a94099898f03ba))) (q (q (w 0xa2c44d821d0e92 0x1cf41ef83d70086 0x2a405d83bb00de 0x1cfc46a83a10782) (w 0x17c41f985fd0c0e 0x1cc02286650e86 0x24b43cc4115815a 0x1cc08a8a5d0ef6)) (q (w 0x1cfc46a83c10176 0xe8405687470e26 0x17c402286650c0e 0x45603785fd07e6) (w 0x77605483b912d5 0x14ac2ee80b10469 0x77449c843f1702 0x157c458826506be)))) (q (q (q (w 0x2a1439f860b1156 0xf5c021828b1136 0x181c39e83df0742 0x1d0c2fe83f30be2) (w 0x2aba0eec0450cca 0xb4415241fb8086 0x28043cc808f0c22 0x1994303873d1136)) (q (w 0x17f41f985f1008a 0xa40fd41ff8516 0xe841eb804303fe 0x1cf43a180a907be) (w 0xfcc2f886650c0e 0x1bc10e80450bfa 0x2b4077811503ba 0x1e642fa877c83f7))) (q (q (w 0x10c145869683ff 0xe842fe83f307ae 0x87211ac73d07be 0x77411a806f03fe) (w 0x181c056874301de 0x17f41f985f10cca 0x1e420ffc115008a 0x1a141538677076a)) (q (w 0x1e3c3cc86091076 0x226c0ff8a0104ce 0xe841eb80430516 0x17c4303873d07be) (w 0x1bc3a185fd07e6 0x10dc05680ef03ba 0x19940fd8939067a 0xaa0ffc115008a)))))) (q (q (q (q (q (w 0x140c2ee80f50c22 0xb4428582130fda 0x1e6404787890c5e 0xc07480b10f1e) (w 0x226c39f83b703fe 0xe841eb8043043a 0x17c4303873d07be 0x1bc3a185fd07e6)) (q (w 0x2b407781dd0532 0x19940fd8939067a 0x16c2015c115008a 0x226c3c482130fda) (w 0xf7c1d083d7058e 0x17c433286070e7a 0x133420b85fd07e6 0x24e401583b707a2))) (q (q (w 0x3bc08a829903f6 0x11433280ad00de 0x1e0c09387d88057 0x5f431a87a102ae) (w 0x127c24d84870fe6 0x128c3dc84910ffa 0x10dc1e080bb0056 0x181c39f88d50776)) (q (w 0xe842fe80450cca 0x1e0a037c3f30be2 0x2ec03787f711ea 0x1cfc46a83a10782) (w 0xfcc2f886650c0e 0x12443fe87d90bfa 0xac02284a30f72 0x228c280807080df)))) (q (q (q (w 0x27cc1ee880114fa 0x29c10d86bf10e2 0x3c44b480610e96 0x1cfc1d080bb0252) (w 0x181c39e871d07be 0x17f41f985f10cca 0xa6424f849b0fe6 0x16ac3fb829f0eaa)) (q (w 0x1ee424887fd02b6 0xac3ec80450946 0x253c4c0407180de 0x33c061874b1222) (w 0x10dc22987a1024e 0xde449d84fa815b 0x29c43880b185fa 0x25a402780610e96))) (q (q (w 0x16ac3fb87f301e2 0x2c2077c7fd02b6 0x1d1c36a86bf007a 0xf7401587fd0fe6) (w 0x1994303873d07be 0x17f41f985f1008a 0xd4210403d8742 0x243401e80a70e96)) (q (w 0xcc408780ef002a 0x24e421b80ad100e 0x1fdc3aa829b00e2 0x1b541db815b0b56) (w 0x17c433286070e8e 0x1f643f985fd07e6 0x1ff424f849b090e 0x11425187b90922))))) (q (q (q (q (w 0x1e0c03782990056 0x1754461403d8056 0x9c118851104c2 0x24345b681950ffe) (w 0x221c17a82c91052 0xac3ec87f31136 0x1cf41ef83d70086 0xe841e080a90776)) (q (w 0x17f4303873f11aa 0xf43a185f107e6 0x22037c0450cca 0x1ffc0e181cf0486) (w 0x4142bb89d50126 0x1dac13386490272 0x8c39480ff01da 0x1a8434e815d004e))) (q (q (w 0x23043d08b6d0d7a 0x29742228439150e 0x20043fe8145051e 0x1b422b8b7901e2) (w 0x1a94360806f0fee 0x1d1c38988870e92 0x226c54287d90fe6 0xf7c1eb8043058e)) (q (w 0xf0405480bb0e7a 0x23541dd84370e86 0x11433286070e7e 0xfcc2f883a10bfa) (w 0xac01e8073100e 0x1d52004c02b0f06 0x9fc3fe4023921a 0x1f6405d83b916f2)))) (q (q (q (w 0x156c189816a80df 0x1cfc153868501d2 0x1d1c38987490d82 0x1abc0368043150a) (w 0x6e43fe8a870d3a 0x1c7444d829905ea 0xb1c22b880105a2 0x1bc49c87f30e86)) (q (w 0xf7c1d083d70046 0xfcc2f886070e7a 0xf400487d90bfa 0x1c602286650056) (w 0x1ff403882830ffd 0xb4403789390372 0x1c4c03684571002 0x1d0c02182c70e8e))) (q (q (w 0xf5c01182f50532 0x181c39e83df0742 0xfcc2f880450cca 0x2401587d90bfa) (w 0x260158783007a 0x8e33b838709f5 0xae16686cd07ad 0xed42ab857d1165)) (q (w 0x1164948456807b 0x204a037c33905f1 0x2a6c322886704c2 0x181c39e871d1136) (w 0x15942b185670bfa 0xfcc2f882130cca 0x1e52038c0090fd6 0x128c42a87c9114a))))))) (q (q (q (q (q (q (w 0x1cf444d86430922 0xfcc2fe85f10c0e 0x20e43f585630ace 0x1994004880300e2) (w 0x654297886680e3 0x8bc2b285630312 0x17c4303873d0e3a 0x243f583f30bfa)) (q (w 0x19ac553886e80e7 0x200c10980730ca6 0x26004807110e6 0x217a038c0d10f6d) (w 0x1ce0b681790ac2 0x235a049c9d30a75 0x29e1d08a5d0892 0x265a054cb7b035d))) (q (q (w 0x1ac21140ad82ea 0x3b60a989608163 0x6ba077c55b0691 0x170207ac203031e) (w 0x25b431882030b4a 0x15f42ab851e820b 0x49e2c581c0822b 0x243a094c9970381)) (q (w 0x4e603681b90ab6 0xb141b583270995 0x26740dc839509ea 0x11b4162416b8cee) (w 0x4a20b5c99d02d6 0x7ac4b6822113ea 0x4a60bc81ad0362 0x148428f8037104d)))) (q (q (q (w 0xb0c183819082fb 0x8540b881c0831f 0x93c0e7c2230452 0x7ae0bd82be83bb) (w 0x4120fdca0912d9 0x15c14b4105870e 0x155c094811500c2 0x14920ffc1791022)) (q (w 0x2dfa110c57f055e 0x2a211ac45d08da 0x864448836d04ee 0x2a60ca89f30b7a) (w 0xc5418c836505e5 0x5ec15b852484ff 0x274c14942838ab2 0xa3e0aa81bc8513))) (q (q (w 0xa8616982d116b1 0xbfc0ba8207034d 0x177c05641a780ce 0x2a2103c6391522) (w 0x14c13b42a58aa2 0xa9e2a98b4a80a7 0x18ec155c5850381 0xb2652589f2857f)) (q (w 0xb3e47285df0229 0x185c1c383911515 0x2394167880d007a 0xb56129863685a3) (w 0x96c129884b13f9 0xc1e2138b7e85ef 0x14f2189c6031535 0x1d64324431b8b3a))))) (q (q (q (q (w 0xadc0c085208663 0x6bc03680a8856f 0x169c29c40a9832a 0xce603681ae866f) (w 0xc6a1a4c3950e09 0x8dc11542db85b6 0x137a18dc2770472 0x94c12d8203031a)) (q (w 0x8462c2821084b7 0xcde0e0898b066d 0x2a7a1c0c2af12f9 0x25421cdc5df015a) (w 0x2a8c15f43a582ea 0xafe31b85df0c32 0x2dfa1dcc59d15cd 0x2be411a43c1870a))) (q (q (w 0x7021eac15b11f6 0x177c30c83dd9546 0xd462a58350882b 0xe0e1c184b509e9) (w 0x22f2093c619024d 0x18ea20bcacd0b8e 0x49e1298637024e 0x972211c6031469)) (q (w 0x11c4093443f846e 0xe3c03d8352824f 0xe3e2c482af08f2 0x2bb2040c0330101) (w 0x84c40b44418972 0x8862aa8220889f 0x2a16dc54f05b5 0x19dc4e2400b8ce6)))) (q (q (q (w 0x12862028b8e88e3 0x176227dc5ed170d 0x19dc1a445018cee 0xee62a783b88693) (w 0x2a72137c4c304dd 0x19b4532450b8c06 0x14ae1fa8b5a8a2f 0x2db2297c0050d2d)) (q (w 0x188c505453f800a 0x157e2ff8bb88a9f 0xbda219c6710865 0x180c5d442f78ce2) (w 0x15962588bb28ac3 0xa82053c3ef014d 0x197c2cc428b8516 0x159e3348bb68543))) (q (q (w 0x412196c5f70659 0x104c1ea41058cee 0x5ae209816a87ab 0xb04186830b01e9) (w 0x8540e083c9069a 0x85c00781db030a 0x18e42f483cd0a36 0x8a423b82230bc6)) (q (w 0x142a0c2c25901be 0x10242b241db8a8a 0x85e33b83d4842b 0x29a12cc29f1399) (w 0x214c42e87af0bee 0x12ac22e84f48617 0x142e0aa87bc87ab 0x18dc31d86190555)))))) (q (q (q (q (q (w 0x16942e142ab84a6 0x9f4198451b870a 0x9f63338417077e 0x5aa198c059062d) (w 0x14ba20bc99d063e 0xe844bc87df05a6 0x6455e42d38922 0x14be25984a9102a)) (q (w 0x22ec44d85290c91 0x6340d745458e1a 0x2484128896d04ee 0x73e4b681ce8acb) (w 0xa4a2b7c5e70459 0x844425457785c6 0x2024108c6710696 0x105e20984168af3))) (q (q (w 0x21b22bcc5790439 0x20022c4c8650a86 0x15e42c5c7ff0a86 0x23cc42945798012) (w 0x8cc13086488b33 0x14ec29e85e70b1e 0xf7c44d8979058e 0xa3c022453d8922)) (q (w 0x1c3452e87a10f06 0xe8452287fd0a7a 0x1994004854107e6 0x8f411545a7832a) (w 0x94c13b812b0432 0x7440c380350062 0x10dc5a582c3035e 0x19f43b6806d0f42)))) (q (q (q (w 0x14f40a6870d0f06 0x29143fe87b90922 0x199400485410742 0x8742bc85a7032a) (w 0x85c3c1403187e6 0x4ae0188009148a 0xf4452284170f05 0x18f410e8009076e)) (q (w 0x162c09580310af2 0x11415240318012 0xd440bd83d10257 0x85e018857d043a) (w 0x1c6a11ec06d12a1 0x105e03683a5874a 0x20242a387f70f06 0xc400485411002))) (q (q (w 0x1a0a2bcc217043a 0x81c21b827d0a52 0xe8405387a104b6 0x12442a085f10bfa) (w 0xa0c3c1806d0ffa 0xfcc01885790afa 0x85c40085470fee 0xb4a103c21d0012)) (q (w 0x2fc05e870d07be 0x4bc0aa87a114ba 0x151426b427d8f06 0x96c3d042d38922) (w 0xb4c21b84490c72 0x51413e87b904ce 0xe6c10380bb130a 0xedc1e8878300da))))) (q (q (q (q (w 0x15e433285410742 0x1fdc14187fd07e6 0x2410b88010a8e 0x81e10e80310afa) (w 0xdb412dc1b90f05 0x80c09382d1046a 0x1fdc1ca83490b76 0x81c33b88010a8e)) (q (w 0x1504018857d042e 0x2d22018c21d0012 0x10cc34c8371085e 0x49e55386711476) (w 0x1a641b8842f1519 0x49c2a18a3b0866 0x16245568671154e 0x49e109898f0a0e))) (q (q (w 0x81e3c885430f25 0xc410e81270011 0xc44c7821c824f 0xc2c2a187ac842f) (w 0x17c4053820715e2 0x2612053c0090b32 0x81c17f806702ca 0x264c11285650346)) (q (w 0x84c05380bb125a 0x8742a083b707a2 0x2410b81270062 0x29c0fd897e814f) (w 0x13fa053c031043a 0x1a3c22e8745031e 0x26044a4841d02c6 0xb6c0588955082a)))) (q (q (q (w 0x1e442a48789072a 0x84c11586770a82 0xc40538009032a 0x297c0e0418f843a) (w 0x63c10341fb92da 0x150c41b418f8012 0x151c42e42178a92 0x5aa10bc217106a)) (q (w 0x207c4c78217114a 0xf44093863d031e 0xc410e8009076e 0x2dec54c4127814e) (w 0x5ae0dd859f0586 0x5c00c8013052d 0x11b42ef89ef020a 0x5e4167811508ba))) (q (q (w 0xc40538677024e 0x86419b4031843a 0x654425822b0bce 0x4162cf85c2814f) (w 0x45622e846d050d 0x26b450680e30791 0x702071c617075a 0x5ec4d3412783da)) (q (w 0x163c4cf418f8a0a 0x175c442864304c2 0x89644d84910a7a 0x9f614b829311bd) (w 0x160c53085e10a31 0xb4623b82d4859f 0xae400b80190521 0xa541e642b9857a))))))))) (q (q (q (q (q (q (q (q (w 0x5c0098a4d0032 0x18040ca822485a7 0x249216ac551044b 0x11cc5bf42db85ee) (w 0xbc04e42f788c2 0x224a019c2c10066 0x1cea185c68101d6 0x27219bc0c701ae)) (q (w 0xc6c054409d810a 0x11a42a88195057e 0xa4418e40a98cee 0x5c0098019052a) (w 0x13fc4db87530722 0x19dc207846911f6 0x1ff4054821c857f 0xc7218dc78307a2))) (q (q (w 0xc6c3fc431d8582 0x67c118431b8062 0x11841d683c6833f 0x15c414c8a808737) (w 0x10761ae871a882b 0x141c12e82391559 0x11841d6804906ba 0x21e02380868473)) (q (w 0x8e61a5823905ad 0x9762c281d30b81 0x168c31b82d10471 0x185416b89a308c2) (w 0xb461b3825c8473 0xed401e86170571 0xb5e55a8980807b 0x8e21a5c3f91065)))) (q (q (q (w 0xb444b342399096 0x1ff2168c5a10d32 0xe1418b442f898e 0x10be217885a8867) (w 0x131e337821d0cca 0x1186230847316a9 0x2b413b8b470381 0x155c2be85df0c32)) (q (w 0x13fe1fc8788815b 0x1d4c44b858305a5 0x132c1c884f48a7b 0x56c3a9841d14b6) (w 0x1076234840f057e 0x212c34784a91231 0x11a43cd8ad506ba 0x2a456d82f28a8b))) (q (q (w 0x6e45bb8955030e 0x151420e83950ab6 0x196c054c46907a2 0x440668b12883b) (w 0x461d68b390212 0x5c00c80d90e71 0x3f4008801305a6 0x7ec0dd89d115aa)) (q (w 0x14f2008c469156a 0x1e6c234840f01b2 0x22b43cd40118022 0x11c42d18a5b075a) (w 0x80c008855b0ad6 0x462348ab503f6 0xa4a084c65b083a 0xeb41e480c70272))))) (q (q (q (q (w 0x6e45bb84cb030e 0x42209cc40d02b6 0x233c40441098cca 0x22e2169c469081e) (w 0x11a4169879b05a2 0x17a440c82c085a3 0x103c45680d90332 0x21c178419988d2)) (q (w 0x8c0b181f706ee 0xc8c25980fd0cae 0x7ec2d283870656 0x170c2a8879b156a) (w 0xf440fd82030b4a 0x27440cc8ab5070e 0x8e191846905a2 0x82c0ea825302c5))) (q (q (w 0xdac2b581b90406 0x270c55d838306e2 0x8e2348023081a 0x21e2348a0d0639) (w 0x196c08486650045 0xf207ec4c7043a 0x3f41da803d815a 0x196c10e84c708d2)) (q (w 0x3f62088a60815b 0x2b4018866f1081 0x212c2548a368213 0x14642c181df050e) (w 0x2c08a86150c6e 0x45605680310cb6 0x2b408a8665108d 0x7ea056c1090062)))) (q (q (q (w 0xfdc1a54109956a 0x7562088330822b 0x2520fbc14d1699 0x25620880d90426) (w 0x17f426b8aef0d15 0x3641e642d187ee 0x224c074830a85a7 0xf341d7870a8617)) (q (w 0x1dc051803300aa 0x81456b808900f6 0x1de423b80d3126a 0x190a019c7b50f9e) (w 0x2e341ec407783d2 0x22621182cd0bb6 0x28e244843d0ed9 0x1d2a0f4c8850845))) (q (q (w 0x1b0c22c420581ae 0x21e404483a70d52 0x1b6a18ec71d07be 0x175c1d386ab0abe) (w 0x1c741ef88790112 0x1f1a198c89b1506 0xb543ba434b85aa 0x8e21a5c34b162e)) (q (w 0x8e6404867106ba 0x2c5a1aec0d90ac9 0xdde3b887a701a6 0xddc1dac41109e5) (w 0x1d9458b879c86ef 0x80404585a8883b 0x16fc0ac8067135e 0x80615288008117)))))) (q (q (q (q (q (w 0x6a22cc2a510d9 0x69c06b80c70326 0x69e3ce8765083a 0x104403685590631) (w 0xb5440044c78566 0x2b41e882390662 0x280422c42d5899a 0xa8c28885d50ca6)) (q (w 0x1abc185808910ba 0xf4403983210db6 0x1ce0b682f5000a 0x172c2f7842310b9) (w 0x1ce2fe80730617 0x154407386b704f9 0x1cfc185860689e7 0x80c2798073110e))) (q (q (w 0x84c0e782411326 0x226c16a80d91612 0x8742fe83df0e3a 0x136c1bd8b2f000a) (w 0x2b41fb84d7086e 0x28040b74073825e 0x1bec39187610626 0x1cb442e88790df2)) (q (w 0xcfc0f086b30586 0x17bc06c81cf10be 0x171c2e485cb1486 0x17f4039873d0c0e) (w 0xdec5978005043a 0x2b41fb84db06fe 0x2804369823880e7 0xf44311889b063a)))) (q (q (q (w 0x10dc26680ad0062 0x6143d64239825e 0x1cf43038a430bde 0x10f420f87a90472) (w 0x8742fe803100e6 0x2b41fb84d709b6 0x1abc044880080e7 0xf444018321054a)) (q (w 0x1c741ef82f5000a 0xc8435780888473 0x13cc17f87c90f8e 0x2c240da8203031a) (w 0x1411c80d9039e 0x2662044c71d07be 0xd2c07880330422 0x10f421187a9022e))) (q (q (w 0xc41ef8089074e 0x1f12019c2f5015a 0x17bc06c8773162e 0xcc39e86071486) (w 0xde41bd837f00e6 0x2b426d84d7165e 0xce10e83f70bfa 0x17bc211898f10b9)) (q (w 0x24dc30385cb1486 0xcc386871107be 0x8741fb85fd015a 0x1ee458b876a8067) (w 0x1ea420e8073830a 0xcc0a6815102a6 0x7a2019c21d0062 0x230a044c3df1136))))) (q (q (q (q (w 0x181c2e385cb12ca 0x209413380890e7a 0x243410082d1086e 0x2b41e8862303fe) (w 0x142417a83f70bfa 0x2220f4c033043a 0x22a11cc5611436 0xde41bf876b0416)) (q (w 0x209411c870d09b6 0xa9416884370092 0x7fc3dc890d0402 0xf4431185570afa) (w 0x142417a83f7015a 0x126019821d03d2 0x1cc0d3408b829a 0x22c0a881530f52))) (q (q (w 0x87401880330092 0x3f45bb8a3c8067 0xd941688b7f086e 0xe6c18a8129058e) (w 0x131c15987d10ab2 0x1ce2088b108093 0x17bc521883501b2 0x9a40e282848117)) (q (w 0x1efc130850303ca 0x28c0b68837107e 0x27cc32982ff0462 0x6343d382430482) (w 0x248410981b503c2 0x1fdc48081cf030a 0x1c740028031106a 0x221c3a486c11136)))) (q (q (q (w 0x181c3a387130e7e 0xfdc10e80330116 0x22820d3c0ad0bfa 0x7940e2c3c70532) (w 0x200451e80a30a06 0x3dc02280c70f52 0x1cfc44380050ffe 0xfdc30387470e26)) (q (w 0x2ddc03684110bfa 0x69c208806d120a 0x181c3a38713165e 0xc4311871d0116) (w 0x8741fb85fd015a 0x22c30340a38066 0x2b4051873d0117 0xcc10e83f70bfa))) (q (q (w 0x1c4449b808a8147 0x2b405184370eda 0xcc10e83f70bfa 0x1fdc48081328117) (w 0x104403680488147 0x2b4018808b0146 0xed2024c033043a 0xddc3df408b828a)) (q (w 0x5140a6815102a6 0x87401980490116 0x158c0ed88668067 0x1acc0f38ade8093) (w 0x12602481db11e2 0xbf417c80210315 0x29cc51d87b88043 0xcc24384930ce2))))))) (q (q (q (q (q (q (w 0x124281829c8117 0x141e882a508b2 0x221c38e871305ea 0x181c39f873d0e8e) (w 0x2b404588650bde 0x124410e83f70bfa 0x1260198489091e 0x22c40489070265)) (q (w 0x124410e80310092 0x61458a40498066 0x5440a987a9083a 0x121c10e80310092) (w 0x12601984930922 0x3da051c5e50701 0x20fc208806d120e 0xcc24880490116))) (q (q (w 0x2ab2019c21d0062 0x87428389ad147a 0x1d9c4b640498c2a 0x8aa045c21304ae) (w 0x1240b881951096 0x2c24045897f130e 0xb42024c213043a 0x17f416683310896)) (q (w 0x33439c408b87ee 0x8c44978193039e 0x924142418b9612 0x136c59786e313aa) (w 0x1d243a386c10e26 0x171c43d85930c0e 0x230c5b888850c92 0x2a14045818b04c2)))) (q (q (q (w 0x17f405683df1136 0x1dec3ca800507ee 0x1243cd821d030a 0x1e22024c0330f06) (w 0xa64159804f0056 0x5e42ab84210252 0x181c2e585ef0f22 0x17f405680490e7a)) (q (w 0xcc10e878307ee 0xcc3c1821d011e 0x176c1e9852c8057 0x121c24987c08093) (w 0xcc01584910f36 0x61401987828057 0xcc01581510ef6 0xce2ac895e8057))) (q (q (w 0x1f4415985770629 0x13e0c7841100da 0xbcc00b80a301f9 0x131c1cd831506ca) (w 0x22e159841100da 0x23e08482030209 0x61a051c18f0255 0x3f635b8adb0412)) (q (w 0x1b41ae858b0055 0xac10b8541043a 0x20fa082c02b040e 0x1fda094c86d0a8e) (w 0xac095c8010a8e 0x69c0458782834f 0x414015854107a2 0x6340d4408b843a))))) (q (q (q (q (w 0x25fc128896d04ee 0x874082808b02f2 0x592045c02b0a82 0x3ec23b810585fe) (w 0xa9c06b8b7702e6 0x165c03680b104fa 0x13343c180e7148a 0x22c0ca802b0a82)) (q (w 0x874045898f043a 0x8741e8808b0146 0x132a015c02b0a82 0x27c1d681d505ba) (w 0x364456815b0f0e 0x2aec4e18395081a 0x108a045c67708d2 0xf7c50084a30bae))) (q (q (w 0x11a4167409f9136 0xf5434740a3881a 0x69e06b8b0c81f7 0x28c20eac3ad0979) (w 0x3d4077846102ee 0x231c2ad806d0a36 0x3640e782031066 0x1f0c0c482fe81df)) (q (w 0x6d4077809f11e2 0x1c743fe80d9039e 0x2b401886070e7a 0x76e2f7802b0bfa) (w 0x2ddc07b80fd066d 0x3da07ec06d0ab6 0x11841c28319078a 0xfe407787fc83c3)))) (q (q (q (w 0x2144018842f03b6 0x9c43e140ef8056 0x73c419892f013e 0x1cf43fe80d9012a) (w 0x17bc2fe80ad0c0e 0xac077893110a2 0x78448280fc812b 0xfb408a855b00da)) (q (w 0x16643c7802b012a 0x2a204ac21d0056 0x3ea054c6770046 0x28c20683950706) (w 0x19dc011801081df 0x38439c40118152 0x2aec57d81b88047 0x2a43f387be8153))) (q (q (w 0x17bc303873d0e3a 0x98413387c51222 0x1fda070c5fd07a2 0xb1c2c181b90332) (w 0x221430483d70a32 0x2b4251809f1402 0x226c1ef84690bfa 0x28f404340fb8e7a)) (q (w 0xe1c1c880190026 0x1efc044848709ea 0x19dc23480ad0ea6 0x6615f815b081e) (w 0x22c4aa82dd0271 0xe5455d81b90152 0x3ec00c80878ab6 0x11a410e83d10e7a)))))) (q (q (q (q (q (w 0x6615f863d0cee 0x84c58489cf1461 0x181c52180d90113 0x17f405680e10032) (w 0x103c33b8469043a 0x66200cc2bf02b6 0x2404044408b8b06 0x103c23480310fee)) (q (w 0x19dc23480868113 0xfe40448087857e 0x18f410e83d10032 0xb1c20a830e8033) (w 0x10342ad83950a32 0x22143c4860907ae 0x99c251809f1402 0x226c1ef8469015a))) (q (q (w 0x27e16b818a8113 0x38633b846901dd 0x2243be809f0f05 0x181c39f873d110e) (w 0x19dc23485fd015a 0x63405840898bde 0x1e0c0c2810902c6 0x22427f89c301c2)) (q (w 0x19dc00880190f22 0x6604a8469043a 0x2aec04388150151 0x85c10386770146) (w 0xf4404a84690032 0xf44724019843a 0x1ff201ec67708d2 0x87400c878f03fe)))) (q (q (q (w 0x6410e803d0056 0x214c008821c8033 0x1462044c0190056 0x280430488010116) (w 0x2b415f815b0f8e 0xac4298469043a 0x226c04480190f26 0xbd41fc86070e7a)) (q (w 0x21742f785fd015a 0x21c41b408b8032 0x22431e87930116 0xf4410e802b10a6) (w 0xf442940898032 0x6410e80890056 0x85c31e80868113 0xf443c9803d0022))) (q (q (w 0x640158853043a 0x263c3fe40118112 0x66008802b043a 0xae008802b0635) (w 0x23a01ec1bb0211 0x21e2a98677072a 0x424047838702d5 0x19dc2348ab50aa2)) (q (w 0xac00c801107a2 0x11a40434089843a 0x44015821d0112 0x18c10740118032) (w 0x1942ad87d28033 0x21e50f83e48057 0x2d42044c59d13cd 0x6d4191838d0b52))))) (q (q (q (q (w 0xf3c0d383c68117 0x2561a18074811f 0x2b741ac85db07ad 0x28e1ca8752813f) (w 0x144a054c45d1169 0x1cfc0c681a9110e 0x17e433282e7043a 0x16dc2d988b7109e)) (q (w 0x2ad40fd86330ae2 0x21242a4829f0ff6 0x185c4728b3f1062 0x17c4018845d09ea) (w 0xffc3c440a98152 0xf45048a46815b 0x13d430b80a30ff2 0x26a01ec0a908ba))) (q (q (w 0xc43fd40918122 0xa7c540409b8ff2 0x2a62fc884e8147 0x3865548031050d) (w 0xf2077c39116fd 0x17c43fc40fb894e 0x42652a863281fb 0x45631585c70c59)) (q (w 0x4e632c85af0ca9 0x1b820b1c46303a9 0x20440bc844f15b6 0x5ae2a0898f042e) (w 0x616125824511f1 0x8bc0f6821904f1 0x2604116418b8462 0x174c02589128333)))) (q (q (q (w 0xae423383c6834f 0x73e2f48b188377 0x66c33081f91661 0xd145a041d5836a) (w 0x18413e41db8646 0x39c0ca81ad15b6 0x2640698104835b 0x1adc59b80f702ea)) (q (w 0xc5413f804b15b6 0x1564159804f098e 0xdc18c404f80da 0x26603281b10b72) (w 0x41625f84b916fd 0x26e3fd80110135 0x28b20f0c57d06a1 0xcf403741e99472))) (q (q (w 0x17458583e680df 0xbe20fdc4050756 0x2cb20ffcadd0596 0xdd4447420188de) (w 0xbba101c14306de 0x1d041df420f86ca 0x9062b884fa8473 0x24fa11cc5f10471)) (q (w 0x130c1f542458812 0x92e1098aac8493 0x94614a829307d5 0x95e1f689f10d1d) (w 0xf92138c2130bd5 0x19cc01e427f894e 0xa7620283e4807b 0xeea153c45312b5)))))))) (q (q (q (q (q (w 0x17dc46a888709e2 0x2261728088857f 0xb0e1598b0d11fd 0x6540e0823f0465) (w 0xb2e551821b135a 0xf9c213836b0571 0xfa2146c3ab051a 0x9fa167c36d06e2)) (q (w 0x252c5a8427f8756 0x119c59141b5836a 0xb5620684f685a3 0xb5e2f6844d161d) (w 0xb5a040c1d90101 0x26aa0ecc669029e 0x2cfa0f0c1e103d6 0x11ac16a41eb894e))) (q (q (w 0xd405a829285ab 0xb7633a8a7e85af 0x18a217fc0590e95 0xe9c30684250222) (w 0x11345b786db09ae 0x201c1fa85168223 0x1d2185c3d10136 0x93408c862d039a)) (q (w 0xc8435086910202 0xc2c244849309a2 0x91c3a486a303b2 0x1d1c389837b089a) (w 0x17f4303873f1112 0xf4404d88070cd2 0x1d63f9880307ea 0x9435081010235)))) (q (q (q (w 0x14ac2888321004e 0x54426e40258546 0x1d2013c44d07ea 0x9640187f3004a) (w 0x1d608e80ab0231 0x2bc08d8149155d 0x25403a84d11126 0xe1fa8003000e)) (q (w 0x1a440018b4f0049 0x9c1bd81110642 0x175430685730aea 0x1c4c12386290c5a) (w 0x221c44483df0daa 0x1cf43a389370d46 0x76430387490e7e 0x1fcc2fe8a450cd2))) (q (q (w 0xbd43ff85f31006 0x2ae2001c44d07ea 0x4a012c65f0922 0x2dfa013ca5905b2) (w 0x1d62138367068e 0x2dfa04ac473078d 0xa642a740ab8712 0x8d45918b7e815f)) (q (w 0x3ba080c0fb115e 0xe344ac40ef870e 0x2b2c2bf83068223 0x35c0c1852507ca) (w 0xeac20283cb011e 0x4663b18880811f 0x17aa08dc1bb16fd 0x2d605a83e50862))))) (q (q (q (w 0x2d41e4828d0795 0x26aa08ec5050756 0x2245bf82b90afe 0x65c0c7874b023a) (w 0x150409585050fb2 0xc3c03a83e88377 0xa0c2db81b0839b 0x2dfc5af832f02f6)) (q (w 0xb84513838d060a 0x7661598785039a 0xc640328b5f0e95 0x1e140e682e103b2) (w 0xb5c11741d98566 0x2dfc18c82210346 0xb840ec842700ea 0x1e1451387d9039a))) (q (q (w 0x15040dd82b30efe 0x2914470858a8347 0xb2a0d1c3ab0346 0x65c0c7874b0072) (w 0x14143ec85410073 0x68c2018a450256 0x65e561874a831f 0xe6282854b0071)) (w 0x31c08e82b90795 0xcba08ec3ab080a 0xaf415c811d1586 0x11d8756))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,564555064188138979091760513053),(2,67),(4,6980034645),(5,140204712927439),(6,1769950938648330244),(8,16980287575),(9,119860593524869),(10,954862087519248519),(11,119860593524871),(12,972894630990520453),(13,702641815212294172),(16,54504919585414888494128214616442478662),(17,7859128210505707176070),(18,2576175539736011340464121482543136),(19,981902929958609095),(21,905320293735932037),(24,16979255381),(25,8449626716386238996644),(28,8523427204580276338857),(30,9408979012007554146520),(31,161631296610313),(34,127007083274372),(36,886400735498763035596999549011),(38,107603142445550652047007842),(39,567044245808559912411844649113),(41,11879653542),(46,122060220833945),(52,70125630574459423940616337),(55,99135754550050072937701446),(56,8301940156211544694937),(57,959377232891158676),(58,122610379268276),(59,63478060477595707395899101495392059455),(64,108312969576589),(67,122060287959230),(68,1044962122512654543),(69,76775349870719781553152165),(70,67102983767833649421090950),(71,4706086069572802242587879061913753),(72,4178612185840249384178319526789254),(73,8560329705971915210887),(74,9335025395928628043972),(76,636371305860121866077650198661),(77,16980295860),(78,62870046294216368882516103),(79,59489889687644719326815724927789424710),(81,881448370804924730888380129353),(83,1148545463831855273),(84,139652338999382),(85,981899631423553681),(86,109961364054101),(87,1139509668617158725),(88,110512261349521),(89,896324638145159302),(90,68312389455026564260602003),(100,815235105438089244),(101,117108659953811),(109,1148544912062988457),(110,8117540287063193264261),(112,9335034403677772824780),(113,5132009245120630334746427953217688),(114,484615262211683431399087609424373344477216),(115,15503532179),(118,106390194929469984315351057),(119,123709689569460),(122,1044931332159897735),(125,9445872500154771898583),(126,14228553845),(128,77380587521266242058354848),(130,1148540514956050612),(132,77380587570808037050081478),(133,140199679279263),(134,15200648605271354777688),(136,9445777926760680726704),(137,7969898772232433639560),(138,14020102025498287898684),(139,725163654659670032),(140,2596462903820678018786083566125088),(141,567044548113810799563835556020),(142,571997517122980455397872672921),(143,837758051981418645),(147,105015844151468),(148,1144040762612105321),(149,126457260441705),(152,70125667467947571225632921),(153,125906229469332),(154,9445881522749269852380),(156,1148555358832828606),(160,67103352950413652806238343),(177,1148538315798208669),(179,160531650748420),(180,161631296610310),(181,7379512873935375769672),(183,1648386740299874350),(190,70126147164364328548991125),(194,2576175536713622981926657091674158),(197,139649856356510),(199,118211795648617),(200,127006881996969),(203,69823436044574058051944580),(204,11946786975),(207,1035932379578171526),(211,140203236565127),(214,1044962118485704857),(217,1769972931565568044),(218,76775349870721430686376101),(220,1013420430365892761),(222,761196308493181061),(223,12751101991),(224,12483674284),(226,266410924495862073534621476730459939121215377435623490),(227,107598678058756990325727277),(231,972894631259168916),(234,15571148975),(235,125905692598341),(237,628944875140655633598753669294),(238,815247201408360596),(240,626468995025186885150669602985),(241,1148544912062750873),(242,487342838059039030530517150028707184369696),(244,114854594393887676283387996),(245,123709756735703),(248,9408974512256620175567),(249,8458052038247732569181269674049613),(251,106390194929469984315465759),(253,8486470664937689784454),(255,59489605733910268203474826212166672452),(256,68010268680581851062206621),(257,77077212323189069018562719),(258,7859123707455835619462),(259,126459139260521),(263,1035942826683719814),(264,140204712976553),(266,1040455223410417817),(267,126459139653737),(270,168),(272,125907840344228),(274,8377209640308069960310094444560471),(282,1139534415615606964),(284,6896336215674394201596482843803668),(285,106390194929467785225043999),(286,8560194568845431963801),(288,1711498159052529756),(290,1013428126947205273),(292,1148536116573946015),(293,1148557008368713909),(295,103915996954781),(296,999917324575228036),(297,139100905914525),(298,98968060084356),(299,539806240176880643504162119769),(300,102762421305909871135760404),(301,1013420430365982889),(302,9445872507300859060397),(303,968384432145899668),(305,519972726879255022191171031727895971479596),(308,115457138711701986000461855),(310,102762421323925919114084425),(311,1148557007630278815),(312,137454121795765),(315,12483698857),(317,4686035998007800537158),(318,8560329674633686073476),(319,1013430327178879189),(320,9445872506202152616093),(321,1062975419631083653),(323,981901280825409620),(324,109413353537668),(325,262474421489161483201370275844),(327,761195758737367173),(328,108311694327940),(329,109411205955716),(330,116008275722372),(331,124804368744580),(334,999917329072144537),(336,2576175540340953888138649257287712),(338,127007955943593),(339,448172984459752826361533243421),(340,12027736550504854511622),(341,1153060607593136285),(347,8560320698774204096645),(348,1031444175731146949),(351,8458022326779689468425633375223844),(352,1026932878649892996),(353,4706086072595375122614223006662788),(354,1026937276964839556),(356,140203236073638),(359,131406136795343),(360,9445746394417000456352),(361,8117526774614708363417),(362,68010268667072701447536797),(363,896314743211597958),(365,1153061709319610525),(366,9408884439714115485872),(371,13872528069060052295753),(373,1035945575865450695),(374,963883583378350214),(375,1035941177416278150),(376,1035945575462789254),(377,1035945575865442438),(379,1139532216055480500),(383,7416401849686604980356),(388,8707894637619850805385),(393,108202919607636519910301769),(399,118760477499525),(400,15053020595190753755202),(402,112709740839044),(404,113809252466820),(406,7221379649562506723196548432937037),(407,120406322233476),(409,1720444885033213983),(412,8560194570494699421849),(416,315820256148460409418912161102249963167880),(420,1139536614907257008),(432,12148088967),(433,140204712886445),(448,9335097462319832735945),(455,9335083938325132976273),(459,108207678930658481849278534),(465,102762974748767778006278212),(466,1148545463697612936),(476,127008761307337),(478,12544200349672429617172),(480,981899631423725748),(481,1842030525603495980),(492,12617996333166656798742),(494,1044962122311090348),(495,3383639),(504,1153060608197492955),(509,102762421346446116274118676),(523,9408884438612992925849),(529,103366958029716727928602697),(537,8560262141533687955592),(543,860291444757594268),(544,140202431144134),(551,125906229338245),(552,981897982155915292),(555,127007083511977),(568,1139538264174731440),(574,115457138711705834291388478),(575,1135030266232471708),(578,2596440618179371292501449307193376),(581,871548477969045275582340005917),(582,114852675792889672658362413),(587,871548476862200092715202641951),(590,623991903733107478416447275132),(592,968391028141875336),(594,1148557008301703388),(611,8449568166842304110745),(618,127008962560169),(623,54408155911284314405404804),(624,968384432145957017),(637,1711437685778645084),(639,109961364054103),(640,1139534414273028249),(643,15436906723),(645,48665057206258985411313694),(647,11745435807),(650,103065649051637140989607996),(651,12987070831177568550941),(663,1148541615004549300),(671,126113435359428612),(678,130857387729065),(688,1022569908321500267456127115302),(691,54708505555060685420535881),(692,98967992909854),(694,122060220711091),(695,1859774),(701,1639378441399271468),(708,1144040764491153513),(709,126459139489897),(710,77380550686333686760734924),(715,8523422693281852891271),(724,1144045712428351662),(742,309516445471746788331390205984),(745,140203236565190),(750,126035018231867610875183154),(782,1148555905836744852),(783,1017933926738911410),(784,1144052860663316666),(804,14093889002892771967038),(805,9335115471767049961629),(829,1751936540138848260),(830,106390194929471083625316381),(831,1643872141999194156),(835,1032474637598514425730978979908),(836,1032480683002335215376782622780),(838,1044961022799618244),(839,119860593524888),(850,3547423),(851,3350821),(853,3252519),(856,14352044320389790793794),(857,14499618272979467206722),(859,1044931881915850887),(860,990910679707459732),(861,14794766178158820032578),(862,14942340130748496445506),(864,3547457),(869,3252551),(874,3514697),(877,14610298737421724516418),(878,92368775725188),(879,1026900988382969956),(880,900800198816596040),(881,17614096561584327188257083268694155310),(885,12581251484149852373052),(887,3514709),(889,841837009926003066741935742996),(891,2596457951153752739106110197465117),(893,3514711),(895,954843394345042004),(896,69521536473415198771437639),(897,1134987379439861884),(900,105015844151461),(901,1143994578694602878),(905,3514721),(908,123708548317337),(909,17114169513),(910,3383655),(912,3449191),(919,963850593599782998),(920,1035908187637710950),(922,118757994471557),(924,83572682702980),(925,1008886589873487968),(928,38690238382111505666170940),(933,98965845491844),(934,657604719426961424),(935,118761685950662),(938,1026930678283542597),(941,115457138711701986202050622),(948,1135026966690889852),(951,38689906336215678711308310),(962,1031445275377049801),(977,792726454291046533),(978,1031448572636463213),(980,84122639433756),(984,139105066721452),(989,871548476862227118710610714641),(990,711649014467035166),(997,1044962122311188615),(1002,1031448024021803144),(1003,812121612837113087063264665670),(1008,1153052358302605393),(1009,21270224100671354205007912149505785888),(1012,37480722203628425615786021),(1018,1031448023216103557),(1029,1148541614467629209),(1031,8302007727800893153481),(1032,1031423831812808851),(1037,881448370657337264749968695332),(1038,17114218668),(1044,1035937877538299975),(1057,113648325013501103934603352),(1061,17114325164),(1084,103366958043230825345597513),(1086,1556661),(1088,115457138711705835902058558),(1089,103367511432038939215175702),(1091,3416421),(1092,3416445),(1093,1153052362061512877),(1094,3969701444668460683721371039789678994821513282),(1095,9408911456363406213310),(1098,1013432525396541470),(1101,3383679),(1102,38388006981251043833643039),(1103,123709488226505),(1105,130304208502884),(1106,1013420428419653785),(1107,108203214782563847118823494),(1108,977380085454241864),(1109,4686036001856561020990),(1121,1720444884831944766),(1124,2596435662792178415199233025638431),(1125,7969804157050457587742),(1127,1148541614803321039),(1128,1639370194458026028),(1129,17114218655),(1130,3416405),(1132,1139538264443338948),(1133,97866736451614),(1134,140204578291884),(1137,1013428127752511641),(1138,1139548160047980764),(1139,118211593625671),(1141,1153061707239014572),(1142,999917878962102407),(1144,13208332683068834390054),(1147,8117540287063462060180),(1151,8449622216635707965641),(1156,11946762375),(1157,117110606307475),(1160,12752068743),(1162,891805644482478215),(1165,7969709598505209856136),(1167,1139528917520195737),(1169,8560262140434176327816),(1170,1153060606586618013),(1171,107900356057288093106585673),(1173,1071984270166769833),(1175,12752117929),(1177,113643749941746546684657737),(1179,3449209),(1181,141304224186464),(1182,8302007697010741903496),(1184,1728678),(1185,9335052421375286984858),(1186,9408852906269245431961),(1187,102763306749625409193877524),(1189,1144045712428294318),(1190,9445804950007913750725),(1191,125907236135081),(1193,9445795942808658747561),(1194,9445872504002324045993),(1195,4686036001856426803260),(1197,448172984459752826362003103817),(1198,7969898751339095335045),(1201,3449175),(1202,115759001083088888255889478),(1203,1153061709319880926),(1206,139100905971886),(1207,21270041544125409628180879924118421533),(1213,1139531116677685405),(1215,125906699329705),(1216,12819202207),(1219,12617949348),(1220,810727104274112585),(1223,15503630505),(1224,103366241173637),(1225,99517749108884),(1226,8560081976655388778629),(1229,841834289141892124979080306756),(1230,1013420430231675033),(1232,886453928529973984460441960454),(1235,8560320698775009263749),(1236,1148555359906676895),(1237,129757876101316),(1239,7674606730971398152334),(1240,4686036001307006525513),(1244,9298019300196190748820),(1245,68010194889103605864071327),(1246,1126024166086426771),(1247,115457138711705833821421599),(1248,1482918),(1251,139650795937950),(1252,1013430327178879174),(1253,118761685827731),(1257,13356122247),(1258,314470321470415540720478142508),(1259,1044961022799421613),(1260,8560302678878136598664),(1261,972895731307847815),(1262,8486475169637500076200),(1263,1040449725517078681),(1264,9445746397715669524640),(1265,108207678930658481849024550),(1267,1071984270167023814),(1268,118211661340804),(1269,107601666485341776270606372),(1270,103366240837765),(1271,1153060609606852796),(1272,7969952822025031950489),(1273,15503605929),(1275,1153061709118496990),(1276,9445746397715736240273),(1277,968391031027835033),(1280,14093889002893577216031),(1281,1612345298226036774),(1282,1026930676807311390),(1283,1031423832416747653),(1284,1482927),(1286,990910679573217413),(1287,108203214782563847118823462),(1289,9445881521098727366875),(1290,1148541614534877394),(1292,1359935),(1294,4686035992510107738141),(1296,17047134356),(1297,13023977841670218383448),(1298,131404995559591),(1299,1031442526463713481),(1302,14020097521899197399100),(1303,140203236073608),(1305,7969952822021810364549),(1308,98966516506685),(1310,116009819324548),(1311,126034354072504369630814285),(1313,15302295669),(1314,125357748813929),(1316,130857387237542),(1319,140203236540585),(1320,140203236565161),(1321,4203989953799610364607341038379338966522994758),(1323,871548476862213607912533917727),(1326,12987079838376353505309),(1329,62870636594536924620849285),(1331,990910129817329812),(1332,14020102025498824769595),(1334,37480722203628425615786028),(1335,1040453574143418569),(1336,140204713033950),(1339,108312969494662),(1341,972895730300952708),(1342,108203214755541699262603271),(1344,107598678076773038438522948),(1346,210015244501051),(1348,8560194582591139094664),(1355,118761685827679),(1361,127558852821167),(1364,981902380337037398),(1365,174245675710953281636949050634172675366932),(1368,8523368657784785150088),(1369,68916741670855888258367620),(1373,9445746397716005167305),(1375,871548476862200095464049188896),(1376,1153061708312854651),(1378,70125667467949770584162437),(1379,574473094970082794893887996036),(1380,574473094970082798742581878982),(1381,118761685926095),(1382,21270000932261458332952081026183856148),(1384,115457138711705835902189662),(1386,1153061709319676109),(1387,7674633752569565028492),(1389,1044928033289609351),(1397,1148544913740734662),(1400,139100368904345),(1401,1801456345166266374),(1402,12987084341976450637853),(1403,1556519),(1406,118761685827750),(1407,7969898762884168753285),(1410,7785431306752970793092),(1412,117110136447109),(1419,761195758468890769),(1422,106390084249006641569767455),(1423,8560262140434175819909),(1424,999917878962151559),(1426,981897982155816976),(1427,140754602934444),(1428,1139528917520589001),(1431,106390194929471083827011616),(1434,7859209275848755658886),(1436,9408852908469007302810),(1437,70125667467947571359850649),(1438,68010268680583500598075549),(1439,122060489294039),(1449,972870438983245969),(1450,1008926177124515936),(1451,9445872507302469804233),(1454,12618144956902162448454),(1455,122060287959187),(1458,1153060608667254963),(1461,103915929854108),(1467,990909029500002437),(1468,1013420428419604628),(1471,119860593524916),(1473,125909249401001),(1474,4706043976286440924873786215661721),(1478,886453928529973984460240633879),(1482,65289336770480575704268934),(1484,122060287959206),(1487,8560104494653659881605),(1488,6235715655576511996049),(1491,972895731106242695),(1494,1035941177416278183),(1495,871548477969045276132096270416),(1496,8117540287059636330629),(1498,1908965),(1502,15503704233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1977853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c4d58581011d 0x23c202811c811f 0x152c04480390f06 0x22608283e48073) (w 0x7ec5d380530d6d 0xacc01c84050756 0x99c45540398fb2 0x12ec3fe87b90802)) (q (w 0x4aa029c487094e 0x243fc408f872a 0x1024207811d8ff6 0x6ee03387d88347) (w 0x19a44048967100d 0x1daa0e6c65b0cc6 0x10141f141d98712 0x102c1f442478756))) (q (q (w 0x5ec019428d8f06 0xa8e146809a8067 0xaf604d83ed07d1 0x13b427584ef0201) (w 0x2912165c09b0203 0xc162a0812b13ce 0x12140ecc15303b1 0xc1415e843706f2)) (q (w 0xda40e68365070a 0x18544d4430780ea 0x1ff2185c5f91012 0x1d418583070202) (w 0x3f2080c09b06d2 0x5343c18485048e 0xc1415e843706f2 0x1ff40e68365070a)))) (q (q (q (w 0x1d404d83690596 0x8742b689f2839b 0x1d40e685fb1002 0xfaa0e6c09b06ca) (w 0x1ee408080fd0756 0x26c03a8365039a 0xeec13680ae8203 0x1c3c2e885fb11aa)) (q (w 0x1fdc0a884dd090a 0xde459f83eb0606 0x10a404d8075086e 0x2dfc23287a101fa) (w 0xbdc3fc83fd068e 0x2be08082350ffa 0x40411a866f0ff9 0xaf620583e4839b))) (q (q (w 0x2dfc214809b00ea 0x1f62165c101068e 0x4ac522857d03c2 0xd1c0e680af0596) (w 0xf92057c10105ee 0x10a404d80750832 0x2dfc11a80af05ee 0x2cfa057c3470202)) (q (w 0x10a405783eb0606 0x1d404d810116fe 0x29443ec40af868e 0x1fec4ef8101948a) (w 0x17ec2fe88091002 0x40409541cd8bf2 0x162c0f187d88203 0x78420b87d883c3))))) (q (q (q (q (w 0x14fa080c5410202 0xf5c44180290086 0x23541ef83bf0776 0x1244269870f0e1a) (w 0x39c13e40438742 0xba40ae87d9037a 0xaf41f5839d0256 0x40440480430ff6)) (q (w 0x17b403a843706f2 0x2bc40386690a82 0x73408787fd07fa 0x69c1764043868e) (w 0x4060958a450ba6 0xcac21480430f05 0x2bc1a3847b08fe 0x69e1ca80438ff2))) (q (q (w 0x23c0d382a50fb1 0x2cfc07741a78086 0x1d402184eb034e 0x69e22d80ee8087) (w 0xda42a641bd8086 0x4ac3ec834716fe 0x89438641cd948a 0x404404849109a6)) (q (w 0x4ac3ec81cd0656 0x19a42a0843706f2 0x1ff41fb80af100e 0x10c0c787fb037a) (w 0x14742d6854c839b 0x2cd20f1c2b30a0a 0x1b41e58113018e 0xeb417a83b71152)))) (q (q (q (w 0x293c11288088227 0x1dac0a784dd0e1a 0x19a421b84630f42 0xa42165c7fd07ee) (w 0xeb415a83c50172 0x165c16585e7085a 0x6f40e6839903c6 0x1504021818f0ff6)) (q (w 0x2e61bc80af100e 0x165c05c81130f05 0x10c0e6854103c6 0x15bc28e40b98fb2) (w 0x1e0c454804e8227 0xedc05c858b0fb2 0xbd4021818f037a 0xd1c0e683c1039a))) (q (q (w 0x202451c89568087 0x117c3fc89f707fe 0x3bc3fb845b0856 0x1d421b84ed072a) (w 0x2e602180af100e 0x49406180cf065d 0xfac09f82e9012e 0x1c4c26984990f72)) (q (w 0x255c30382430e8e 0x10b433485ed0bf2 0x10a41f2841902ba 0x1d440380430ffa) (w 0xcac1ce8379086e 0x2bc23f834708f6 0xba404840978172 0x212c139844100f2)))))) (q (q (q (q (q (w 0x166c09c85b91352 0x57404b880913ee 0xe741f284190376 0x10ac195847f00ea) (w 0xd1c05c847b0852 0x102c3c14091815e 0x24416f83e3012f 0xd1c03a847b0852)) (q (w 0x1e0a048c0af0172 0x1d4092c3ab053a 0x5443d040918122 0x7645bf413988c6) (w 0x17f43fc84850272 0xde404887fb0012 0x10c2f68347086e 0x201c05c87fd0cd2))) (q (q (w 0x29bc3fc4091815e 0x10041fe87fb0fee 0x2e43fe809107ee 0x1d402e409180ea) (w 0xff43c187fb0ff2 0x69c3fe40b987ee 0x1fda0ddc0b90273 0x241ff87fb13c2)) (q (w 0x13b427781bb0ff2 0x10c03a80b90ffa 0x9c21482bc8173 0x102c1f4834700ea) (w 0x4fa0ddc78300ea 0x1ee41f5820f010a 0x2dfc2168429029a 0x6ec1a380750712)))) (q (q (q (w 0x20042fd8485028a 0x201c2f680430122 0x2e421b8379015e 0xd94123847a827f) (w 0x1e0c09f839d0656 0x2bc1a38075099a 0x540a0413f8376 0x3bc21483e4802b)) (q (w 0x1d63fe807509d6 0x19a403a413f827e 0x1d60578807027e 0x1dac3d081630155) (w 0x23240a981510f72 0xd1c21b8379090a 0x24440085fb0bda 0x1fec00487f90172))) (q (q (w 0x201c335804300ea 0x1fe40d387fd015e 0x10c03a87fb0012 0x1c4c5d781388157) (w 0x202432e86070e8e 0x1fec00487f90156 0x20042fd80b900ea 0x201c2f680430122)) (q (w 0x10e21b8379015e 0x1e0c207816116a5 0x202c3c14075843a 0x8e2048c0090ff6) (w 0x10dc0e240ab8a2a 0x136c26b8b2f06b6 0xeac0c787a10292 0x1ffc3f98405123e))))) (q (q (q (q (w 0x2be403809b1486 0x29b42bd85950cfd 0x2e628685110392 0x16ea098c55b0261) (w 0x163c4728043176a 0x99c46186490c12 0x1e8209cc8070afa 0x112421a87b9020e)) (q (w 0x136c26e84870932 0x1ee2083c3fd0cc6 0x4fe0a5828d0976 0x26c16f84570fb1) (w 0xec44ef87828283 0x5042c541618136 0xe141f88b7e8283 0x150408885c50086))) (q (q (w 0x592088c1410afa 0x12ec270825f0242 0x18e43c1821d057a 0xe645bf83b10c2e) (w 0x15f4021838d070a 0x48604d81410692 0x19220b1c3390f05 0x1f620d3c49904ce)) (q (w 0x6ee2d481f502c6 0x444338832b02c2 0x5042be81210b7e 0x27a41f541618a82) (w 0x50404d857d0506 0x9c5bf83710fb2 0x15f409085bf02c2 0x5862a0809b0282)))) (q (q (q (w 0xc8c1c085050375 0x19c409085bf02c2 0x5042be85410222 0x12ec2608b7e8223) (w 0x15f414187d88243 0x101c07d41618282 0x6ee04d87fd1276 0x2394236889f16fd)) (q (w 0x9dc30c87fd0376 0x44404d81410fb2 0x8840d0822e8283 0x9c2198b7e8343) (w 0x1d2c0618164837b 0x1e0c48484e104be 0x50426682190332 0x1f64104820b04ee))) (q (q (w 0x44604d811102c2 0x1d2c06181eb02c9 0x2424270825f037a 0x155410c81990342) (w 0x9dc10582090816 0x48c325414180da 0x26c14181408247 0x289c17b41418afa)) (q (w 0x8720b0c09b0f0a 0x9a0a0c7830282 0xe64034838f12f6 0x1dac3dc87830f42) (w 0x26c0a9814d02a2 0x5041a487fd0aaa 0x121c1308aaa80d3 0x48c5af822d0f42))))))) (q (q (q (q (q (q (w 0x5d440480bb05ae 0x29ec270825f0e96 0xa0c0d883a5031a 0x58c205806d0d6e) (w 0x15f404d8783043a 0x1fe41fe80fd0aaa 0xd243fe866f02c2 0x222034c0690282)) (q (w 0x26c1d584031652 0x48e0318b0481fb 0x1d2a0a0c12107d1 0x5865bb8a67018e) (w 0x1f6158807d06a5 0x1b8c0e38a190509 0x202421c8a8504c6 0x121c26184d709b6))) (q (q (w 0x14c40c481e7011a 0x226c38988a703ca 0x1d1c36088870e3a 0x181c3a4873f0e7a) (w 0x1ff41fe866f02a6 0xbd440187f31376 0xb641638a430222 0xb7c40085030bf6)) (q (w 0xcd43b580690ffe 0x1d2c0818b290ff2 0xe342c1847900fa 0x26c170897b004e) (w 0x1f40aa878280fb 0xd404c8b5680fb 0x2d7c51e8b3f037a 0xaf42ad806d04be)))) (q (q (q (w 0x26c3c1821d0816 0x101c11a84f4806b 0x26c3fe893b072a 0x163c2438034811b) (w 0x2660598942806b 0xff43fc81610f05 0x26401340b38136 0x1fe41d58b29078e)) (q (w 0x1fe204cc09b05c2 0xb641fe80b305ee 0x432081c09b05c2 0xd4086c8a70e3a) (w 0x444243808d0206 0xb1c0348a430ffe 0xb7c40085fb05b2 0x163c08640358136))) (q (q (w 0x290c3ff811114e2 0x20042fd82c700d2 0xb64046810305be 0x264533410d8136) (w 0x135c3fc84370806 0x181c3a387130cfa 0x40c08688090cc6 0x290c088808d029e)) (q (w 0x20042fd82d900d2 0x25ba04cc09b05be 0x1fe40a781030cc6 0x130c59487fd1012) (w 0xd404c81210962 0x290c088807d0f42 0xb7c40085fb00d2 0x38a01ac76b0136))))) (q (q (q (q (w 0x1e8433e87f9015e 0x200428185070c46 0x4da03ec41b0ffe 0x2e34003808301fe) (w 0x1f4087853102d2 0x1aec36d869f0d56 0x7941348b2f0b26 0x1c7444d8713114e)) (q (w 0x1cf43a386a5110e 0x106c21387490e7e 0x52c33184c90c0e 0x200c3f984cd0206) (w 0xb641638a430222 0xb7c40085030bf6 0x1ee43b580690ffe 0x26c1f08487006a))) (q (q (w 0x140421f407d8c7a 0x1e0c116855b12aa 0x160c31d8b65043a 0x6ec1ca8235004e) (w 0xb6403e87fd1276 0x19bc4b7407d8136 0x17ec0348a430222 0x40c04d82df1002)) (q (w 0x20c16d87a08107 0x3f43fe87f90296 0x202433884af020a 0x1dac04d848700fa) (w 0x39203ec0350f72 0x136c3ad89d50dc6 0x12641338269165e 0x163c0f38a711012)))) (q (q (q (w 0x1c4c45381e50a62 0x1b04443871d1136 0x1d2439f873d0e8e 0x200c3f9866f0c0e) (w 0xb1c521811105ea 0xb7c40085030bf6 0x52c08180690ffe 0x26c16c807d011a)) (q (w 0xd63b580350f72 0x26c16c866f0119 0x16fc02681aa80fb 0x8742ad820b00d6) (w 0x229c298858f0312 0x1cfc39e88870e3a 0x234081807d0c0e 0xb641638a430222))) (q (q (w 0xb7c40085030bf6 0xe6403487ff0136 0x196c2e2404d806a 0x1cf454086070ae2) (w 0x280c38f871d110e 0xe642fd80b10312 0x9a03ec20b0ab6 0x40c3fe81bb08e2)) (q (w 0x1ac18c829900fa 0x1ffc088855b0416 0x200416380691486 0xf8401a839905be) (w 0xd610e809b009a 0x1ff401a825b0439 0x1f601a82a2809b 0x24945bf84650555)))))) (q (q (q (q (q (w 0xa043d0408384a6 0x1c4c26b867d086e 0x20042fd86070e8e 0x17145ab81ef0b36) (w 0x19c40348a430222 0x1fe41fe8583071a 0x236026809b1652 0x23404cc55b0439)) (q (w 0x4143dc866f029a 0x202403e84870986 0x2a5a03ec04d0136 0x2bd4046c7830816) (w 0x1e0c2058b3a815f 0x26c1c6821d0ab6 0x25c56440b1806a 0xedc01a809b0ab6))) (q (q (w 0x87204bc21d00d2 0xd43fc840314f6 0x23426940e38136 0x25e04b80e2811b) (w 0x26c2228a3f0119 0x1c4c39f80350ffe 0x13433186070e8e 0x17e40348a430222)) (q (w 0xa6428180b8811b 0x2ac418881a71002 0x2a5c03187b9150a 0x2343c1840b0282) (w 0x1ffc04d88030fe6 0x1cfc443841b006a 0x2cc303873d1136 0x4440268663001e)))) (q (q (q (w 0x188c2fc80691486 0x2362018a0c801f 0xec404b800f0ff2 0x234071400f8136) (w 0x23604d83b10ff2 0x2341fe8a23020d 0xde41cc876b027e 0x1a45218111001e)) (q (w 0x13433185f9006a 0x3e30b809b0762 0x181c3a38713015d 0x11943fc87a107fa) (w 0x290c088809b05ee 0x198c2fc803500d2 0x2c45bf804d00fa 0x1f40588b7f001e))) (q (q (w 0x1e0c2058aca801f 0x2a0203ec00f0136 0x12fc538408d911a 0xe8c04640978b42) (w 0x102c09183110532 0x235444381f30f06 0x202433186070e7e 0xff42fd8503012e)) (q (w 0xeac1dc87f91002 0x1f41cf85e50766 0x1340078355070a 0x1a43ff8a43006a) (w 0x188c04d87f30222 0xd614d899a801f 0x190c30982650785 0x1cac17c835f0c92))))) (q (q (q (q (w 0x29b42bd849506f6 0x10042fc88030fe6 0x188c331800f0fee 0x134c47382f8809b) (w 0xcb42228a3f073e 0x206c28681c9009a 0x1cf444d88870136 0xe8c3a387130daa)) (q (w 0x198c303873f11aa 0x1fdc20085490bf2 0x1dc323404d801e 0x1c15482f9099e) (w 0x1a4c365872d0182 0x1e35886db0d66 0xdec321835f05f1 0xaa417d4069892a))) (q (q (w 0x1c3658001003e 0x96422480690db6 0x176c281803504da 0x1d541d1804d0baa) (w 0x26c1e888030fe6 0x1cf444d873f11aa 0x198c30387470daa 0x290c3ff85490bf2)) (q (w 0x600787f70802 0x1dac003c0550139 0x5140a4814f0f72 0x14440e48a6d0916) (w 0x20042818a8103fe 0x1d2c19a8345069e 0x1ea414c82c1032e 0xf241e38a0d018e)))) (q (q (q (w 0x1fe41d5840505ee 0x1c7436a87130002 0x1cfc39e8747110e 0x1fcc20086630c0e) (w 0x1ffc00787f70a92 0x188c2fc8a430136 0x4244f98bac803f 0x160c5b2821d045e)) (q (w 0x68c11a80fb16fe 0x152400f87fd1276 0x26c3ff800f0fee 0xf407784f4803f) (w 0x26c0d18235095e 0x84440040358ce2 0x1f6449b82e70bf6 0x10041bc84db0e22))) (q (q (w 0x2b543fc800f0fee 0x4d201ec66f0ce2 0x972026c6710c2a 0x19c4116884b0c9e) (w 0x130c3dc814d007a 0x2d9404d8105090e 0x13408285830c76 0xd43fe86710136)) (q (w 0x1fdc2a4801f1012 0xb9a01ec7ff001e 0x235449b826d0ba2 0x152426b870f0e22) (w 0x52433780558802 0x4143dc84790f42 0x3c3fb84870986 0x1a621b88090136)))))))) (q (q (q (q (q (q (q (w 0x1a1c15f83a30fd1 0xd6439f837d11aa 0x54402a8607090a 0x20c2fd87a10cde) (w 0x29c44fb85a31002 0xbdc3fc875500d2 0x1ff4200803d086e 0x202430a8671006a)) (q (w 0x1fdc2a487f3003e 0x188c52187ff001e 0xf602f8a62803f 0x10e27e804309f1) (w 0x276a02ac15d0f05 0x28ca02fc7f70806 0x35c5d8406981ae 0x1d2c0638ab280ef))) (q (q (w 0x46c5bf846700ee 0xeac02e84ad094e 0x15c10e407d880a 0x1304092405780fa) (w 0xf9203ec7b905ee 0x20e20283ab0242 0x255c04184751471 0x1ee421b818f0802)) (q (w 0x10141db83d11196 0x277203ec07d100e 0x18c4ef874b0436 0xeac3fb805f00da) (w 0x28e42e64083880a 0x2dfc4038475029a 0xb94243842705ee 0x10dc0fd805d1396)))) (q (q (q (w 0x100417a818f080a 0x1d2c06383c90106 0x1d3a046c4050756 0x23204ec405008e) (w 0x10141d5809d00d2 0x272c233802680d3 0x1d2c0638a6704fe 0x1ff402b805900c6)) (q (w 0x238a02bc40500d2 0x16602b87b90756 0x31c3a5804707cd 0x20c03e80770d72) (w 0xeac02b80590ffa 0x29a40d94047880a 0x10ec31486250396 0x5bc39686b30c1a))) (q (q (w 0x1fda02bc8030fe6 0x1364200843711ee 0x51402b835b03ca 0x1cfc444833501e6) (w 0x1d1c389873d0e3a 0x100402f40578bf6 0x113402cc74b09ae 0x35c3d480c70292)) (q (w 0x79c00f880700ae 0x17ec28188a71406 0x232c044818f008e 0x2b2c1db83d10c7a) (w 0xf942438a150ffa 0xeac20283e7058e 0x1d1c389873d0e3a 0x7c40340578a12))))) (q (q (q (q (w 0x1e840a484d7089a 0x10043dd876b172a 0x200416f82e90fee 0x232c023850900ae) (w 0xf9c1db83d10c7a 0x121c50a87fd1596 0x1c4c1d5840507ca 0x52402c40578e8e)) (q (w 0x35c3d480c7086e 0x1ffc15c83cb078e 0x232c3a3871300ae 0x2b2c1db83d10c7a) (w 0x12e42438a150ffa 0x15e1d5840507ca 0x3dc40080d7032d 0xeac30385fb0942))) (q (q (w 0x1660c78047080a 0x18e250820501ed 0x15c02c840100be 0xeac50a87fd008e) (w 0xae404a4057880a 0x15c2f68a43100e 0xf940448acb0972 0xe202bc4050756)) (q (w 0xbdc01cc3c7176a 0x201c52184050756 0x10141d58acb0bda 0x1a6069893c80b3) (w 0xeac17b8039003d 0x12843a54039880a 0x14c3fb805f16ee 0x1324213818f008e)))) (q (q (q (w 0x73a029c809025e 0x1c4c11985170f52 0x181c455874704c2 0xedc02f804b0802) (w 0x121c1f38059031e 0x133402987b90242 0x202401c88070bf2 0x15c20283ab1596)) (q (w 0x1ea448d404b80ba 0x12c03140538f42 0x9e2025c405008e 0x24442e0821903f2) (w 0x189c149857113a6 0x3e444480d709d2 0x1d740fe84a101ee 0x51c4408119043a))) (q (q (w 0x3bc3d08a3904ce 0x238c25380690f72 0x201c305804b0ffa 0xf9c56584870072) (w 0x11c20283ab00ba 0x16402b88090bf2 0x11e0ad80428073 0x1ff450a86651011)) (q (w 0x12e1d584050072 0x201c4048ad50111 0x196c02586690cc6 0xe620283ab0072) (w 0x119c5bf404b8f06 0x129c2568b7e80af 0x1761bd849680b3 0x120a02bc45b00ad)))))) (q (q (q (q (q (w 0xcac0f888cf0faa 0xe5418b82f30646 0x18e1ab809e80bf 0x1a611b81d3024d) (w 0x1bda03bc5fd0151 0x1524303407d82a2 0xf5c2ed8b8c8107 0x23638e83df07b2)) (q (w 0x88a04ac2e30f95 0x2dc43e8213046e 0x17ac11f887c813b 0x2761098505013a) (w 0x14140cd89d70381 0x89a04ec9c1013a 0x27e0bf851f03be 0x60415b817d140d))) (q (q (w 0x5f404a82908153 0x5fc04f8521006e 0x27e04e82130a0a 0x84c282819d0125) (w 0x2be13e821c8127 0x1414054809d0126 0x1a3400b40938426 0x8fc2f583ad0572)) (q (w 0x84c29a82ed0466 0x141455189d70382 0xa42054c59d0126 0x1b72058c521134e) (w 0x674058818109aa 0x141404e80a90a76 0x60405840a98126 0x14e429b819d0526)))) (q (q (q (w 0x24e049809d0a0a 0x2a404a82b7015d 0x24e04e85050126 0x5e404ac1810db9) (w 0x2a6282809d0162 0x4a057c2e90f95 0x2c614882bb0b3a 0x187c05880950a41)) (q (w 0x14dc0cd809f0382 0x274109853b09aa 0x141404980af0152 0x4c30f83dc812b) (w 0xa4c0c085210576 0x2a404e8213013e 0x2541728505015e 0x2882049c54b0126))) (q (q (w 0x2561098993103a 0x27615985570225 0x8c40d782190e11 0x154c0d6806d13e6) (w 0x8e0668022813f 0x27a00cc4110031 0x7b446e409f832a 0x1f1a054c2dd13ee)) (q (w 0x1efc2a38a050126 0x13ec19d87d6815f 0x1b5439f888900de 0x17b42fc86070e8e) (w 0x364011406f8cba 0x2c6206880e8047 0x28a024c5d10091 0x131410140a38bee))))) (q (q (q (q (w 0x2de1a681da8167 0xafa031c60300c5 0x19b403e40b9853e 0x13e208804e80fb) (w 0xe92060c48704a1 0x2bc44a40cd8aae 0xc5a057c4b50646 0x1fda069c06d0826)) (q (w 0x3443d740e382d6 0x4a410b8a1d0266 0x38c2a388010012 0xd9c25980d3015e) (w 0x15041b8836b1256 0x16c48a40af8012 0x287409987890192 0x1e6c103877d0a8e))) (q (q (w 0x24ac05787930f06 0xdc410e80090a82 0x12cc1b9836b096a 0x20f42a3886a815f) (w 0x1e64069892b01cb 0xdc41b58367015e 0x87400485410062 0x13544c78a44815f)) (q (w 0x5e456d873081a7 0x200410b8811089e 0x1504071854701a6 0x34c15282ea81a7) (w 0x1e840af871881f3 0x3ee0188807143a 0x2dfc1c582af0631 0x3ec40484a903c2)))) (q (q (q (w 0x104c03685410f72 0x87405780f9114a 0x17a07ec3d10012 0x1c4209806d0126) (w 0x27c17940ff86c2 0x2b12081c06d158e 0x3fc08180130716 0x104c03684a906c2)) (q (w 0x139c2d4858c81ff 0x2bfc0c6819509d2 0x104c10e8541173e 0x1c6427383188207) (w 0x1b42a08103058a 0xcba081c413043a 0x2044227817915b6 0x3fc26583270206))) (q (q (w 0x3e42a088a501fa 0x24018821d015e 0xbca07cc3d1076e 0x150449189d3145e) (w 0xabc06d820681fb 0x11417940db8602 0x16c03280db061e 0x12a4347838b01fa)) (q (w 0x1e0c109821d0a82 0x32402d8316808b 0xf5c1ca8133058e 0x1d7c4c78963040e) (w 0x1143cd8a1d0666 0xfcc1d085fd07a2 0x121c10e80090a82 0x3e43cc8783015e))))))) (q (q (q (q (q (q (w 0x16c07a40458062 0x25fc02dc0c9049e 0x1dec4c782070266 0x1e640048541143a) (w 0x5e411040db8062 0xb7410480a681eb 0x12a434780f5040e 0x11427180db0f36)) (q (w 0x2bc10e80090a82 0x81a022c0f90f06 0x1a3c07a80a7931e 0x24022877d0956) (w 0x3e43c180af043a 0x1e4c0498790808b 0x24e3c485470a92 0x2407c8783008a))) (q (q (w 0x24e0498782808b 0x39c0bb89d30dbd 0x291410b8213035a 0x2be07185490a82) (w 0xbc4400817915b5 0x38c2a380af054a 0x24e04980d30a82 0x2be3e385430f89)) (q (w 0x34e435854310c5 0x99c2518965137d 0x16241b0805e81b7 0xb1c05780d301b6) (w 0x27c2c580710372 0x15041f983a10bfa 0x2294209806d0c0a 0x24018821d0126)))) (q (q (q (w 0x2b6c149405f87a2 0x1c6227881102f2 0x2be03680cd1011 0x2ba038c0710371) (w 0x17c03887b901f6 0x8740498541114a 0x254a02fc3d10012 0x87433a88eb0b02)) (q (w 0x114c375894680e3 0x36c02d877a81b7 0x90c1ca80710f36 0x1504099897f0176) (w 0x29c3c18213043a 0x24c02f87830f32 0x17c401883d1008a 0x87400483f30742))) (q (q (w 0x16e04f82a4808b 0x17e0ba8b85129d 0x1c633a861b1425 0x772049c94d0b19) (w 0xa541f340a78322 0xdf455f40e38526 0x3e65c181c081eb 0x3e207dc56f125e)) (q (w 0x3ea07cc5e70432 0x42a07dc22d0432 0x17a41f489a9144a 0x130c15e840b0bc2) (w 0x3fe100802681fb 0x3441098289014d 0x29743d98807173e 0x8940ca80e70e1a))))) (q (q (q (q (w 0x1e64004854107de 0x87402288590cc6 0x5e424e40a790ee 0x1fbc403844f1022) (w 0x242a080a701a6 0x74438d40a78f32 0x40e3818adb0d6e 0x392082c2090e35)) (q (w 0x3962a081ad047a 0x5d408180e701a5 0x34e2a080e502e6 0x1c6a072c17b0361) (w 0x29c3cc800901a6 0x198c17340a7843a 0xecc50a40d38bf2 0x13c0f041038812))) (q (q (w 0x201c2f686070f06 0x13e3fd85fd001e 0x201c22687a901ed 0x41e3ec806d001e) (w 0x2444469801904a9 0x1c4c0fb87b904ea 0x1f64083804f0e8e 0x201c33484cd0ff2)) (q (w 0x13e1fb83d1001e 0x1fea083c3951289 0x1ff43fc8039009e 0x41e3fb88a9020e) (w 0x1f62084ca030ffd 0x1fea086c7f700da 0xfdc3c187f90072 0x11343d4411187fa)))) (q (q (q (w 0x1d1c38984d314a6 0x1ccc4d8816e8227 0x44c031837d0d7a 0x176c1d3831303ce) (w 0x1fcc40188790ac2 0x1c741ef82cd0ff2 0xfe433489330e7a 0x4aa031c5ed0c06)) (q (w 0x210a089c52705ea 0x17b42fd86d50e8e 0x4661e8809b100e 0x49e40385ed1085) (w 0x164450086bb15e5 0xfe4166854700de 0x19ac1d483a70bae 0x56c25b80428253))) (q (q (w 0xb442978042826b 0x4142ae41378cea 0x15c42c785c10b76 0x176c313811b0a5a) (w 0xb3421185d7073e 0x1fe42fe86750a4e 0xfe417a85ed008a 0x16ec2a8821c820b)) (q (w 0x189c4258ac08237 0x166c08d85710b0e 0xf7c38e81051002 0x49c39f873d1112) (w 0x139c243867507f2 0x12cc2548b7f09ca 0x28e42f687fb0bfa 0x26c403815f0cd6)))))) (q (q (q (q (q (w 0x872082c7fd095e 0x1fdc156811b933a 0x404082413f8ff2 0x2dfc022813f05ea) (w 0x12bc25484b30ff6 0x222c05441018ffa 0x166c038865701de 0x4343ea40718cea)) (q (w 0xa5404440a98ff2 0x1fec15782e10206 0x1f6402281310372 0x44c3fa80a90826) (w 0x2004095808f0b16 0x46a038c54100e2 0x7ac07184830562 0x3c1ca84f511da))) (q (q (w 0x10c0af80390206 0x22633a81a3095e 0x19ec0e1872711a1 0xa4593803b022a) (w 0x9b44448689017a 0x1cfc055874105de 0x28e433580910a2a 0xc8c23688071086)) (q (w 0x20042fd86750fe6 0x10dc3fb83ff0f42 0x7ac5908b7e8053 0x2dfc17789c8811f) (w 0x2c24188ce8123 0xe404780910656 0x2e33a804302be 0x28e433586090c51)))) (q (q (q (w 0x57c21b86511112 0x4dc46785a10e7e 0x17b40d18675024e 0x2aea048c7fd100e) (w 0x37416140bd8cea 0x1f8a06ec40d08d6 0x40e133814d0932 0xb840138b1f0e95)) (q (w 0xfa459f83b30246 0x14a4150402787ca 0x416301849104f6 0x12c444082670f71) (w 0x43632e85f9090e 0x984322858f1491 0x181c39e889b0462 0x6542fc85ed0c16))) (q (q (w 0x44440486630fb2 0x40ea80f88227 0xe43fc88090aa2 0x1f643c1809b13e6) (w 0x3da089c113100e 0xba43a580610f46 0x39c10a8afd0316 0x1ff40d187d9032a)) (q (w 0x1e0a073c7830226 0x16e07387d900b6 0x27cc0ea80f91489 0x1f6402d8541013e) (w 0x8740ca82c90f06 0x1fec126800280b7 0x1e0a001c09b100e 0x26c04b812b006a))))) (q (q (q (q (w 0x201c40487fd001e 0x16c33586650cde 0x2c01484f4806b 0x10c04480ef02be) (w 0x1e0c204807103d6 0x2e2f8805b0cea 0x271c3c18409010d 0x36a014c00b025e)) (q (w 0x1e8451c87f707fe 0x3dc0af899d0176 0x28f40308735063e 0x2c40485f1043a) (w 0x10241f2839f16be 0x2dac0d2820c8017 0x27bc2e0851d0a46 0x9b414c87551146))) (q (q (w 0x1cfc16788d50776 0x24cc0af8437046a 0x10c4fc84f507fe 0x201c007893b0fee) (w 0x17841cf85e50016 0x10240f583e501de 0xd402d88010bf6 0x1e0c01484cd0be2)) (q (w 0x24ec09c801e8017 0x121c266810d100e 0x7e2578809095a 0x17c42fd83ff1265) (w 0x22c4ce81828053 0x155411082af0fea 0xb1c1cb8092810f 0x6e42ad813109d2)))) (q (q (q (w 0x1ffc2c5821d0e32 0xa43fb800f010e 0x7c3af89370e42 0x16407787830812) (w 0x17ec00584af094e 0x2e01a805b1002 0x40c4a7871b1011 0x2b341de85d70532)) (q (w 0x8742c5825f0176 0x1c4446a89370c0e 0x20042fd8b1d0e1e 0x4442f8803500b6) (w 0x3c4038447029a 0x9a00fc00b0ffa 0x102c00f84870132 0x64c26f401f8f06))) (q (q (w 0x29406180790e96 0x82c033803d01e2 0xde43c1821d00aa 0x1eec26d87a10ed6) (w 0x1d1c389814d0cfa 0x17ec00f87f71266 0x1ff4088805b1002 0xa62f880350016)) (q (w 0xfec1de81d70ffd 0x3343ff403d8222 0x1e8405f81670172 0xf405d80f100aa) (w 0xdfc267876b00ce 0x1c6c0e188d50222 0x111c1b18806807b 0x1c6c01e84dd086e))))))))) (q (q (q (q (q (q (q (w 0x1c4c39f8783043a 0x20042fd89330e8e 0x17c401a811100b6 0x111c0268806807b) (w 0x2022026c809086e 0x1a9c0148499007a 0x295c07a805d0642 0x4ac49987470e26)) (q (w 0x4440a6801f0fee 0x1fcc401800b0ffa 0xd402d88010bf6 0x2bc3c1400b8be2) (w 0x1ff43ec814d020a 0xfcc053812b0b16 0x1fec04d811d008a 0xedc02d88010016))) (q (q (w 0x5644c484dc8017 0x17a4469401f828a 0x168417783eb0053 0xbbc447403d8986) (w 0x1dac042803d0166 0x13400f814301da 0x1ee440484c304ea 0x1d1c38982f50016)) (q (w 0x16c40085fb1266 0x7e2f8803507fe 0x130c33a8409008d 0x3f42ad8026807b) (w 0x1ff400f87f70816 0x1ee440484c3007a 0x2e0c3ff401f8016 0x8b40c489811406)))) (q (q (q (w 0x1794163821d1732 0x1ee41f283e90bd2 0x1c741db811d0016 0xd408886070e7a) (w 0x17c402d88010bf6 0xbe433c87e0807b 0x1ffc3aa80010146 0x1fdc3fe81110c7a)) (q (w 0x253c05b805e8003 0x260413b80010aae 0xb1c1db880104d6 0x16c287863d1296) (w 0x62407c81088003 0xb1c000822d0462 0x6287805b1002 0x2e0c22487550775))) (q (q (w 0x8b414789810f42 0xe7c2f283b3147a 0x17c400083eb0bd2 0x1ff408883b7023a) (w 0x1b5401e840b043a 0x1d1c46a88870e3a 0x444303873f0e7a 0x16c40085fb0ffa)) (q (w 0x2c3dc85f1006a 0x61db811d003e 0xb401787a50ffd 0x2224079826d09f6) (w 0x1d2c39f80cf11aa 0x1fdc04783ff1266 0x17c42fd80ff167a 0x17941cf824503d6))))) (q (q (q (q (w 0x56c27b843711c6 0x1cd43a5402d8812 0x19dc403802d002a 0x56c0218b5f01de) (w 0x2004000840903d6 0x2c3dc803500b6 0x61db811d003e 0xdfc403800f0fed)) (q (w 0x54c26b84db088e 0x82c10e40158222 0x4f4033819e803f 0x1c00f80a1014a) (w 0x1dac1c9807b15ae 0x2bd43d08155002a 0x44430387470e26 0x121c25881210ffa))) (q (q (w 0x20042fd811d0002 0x17c41db803500b6 0x29da000c00b0f72 0x6c41a080811742) (w 0x82c2708085014a 0x1b40ac8399135e 0x8b409d8026800f 0x4143fd840b09c2)) (q (w 0x1dac0a980f90ad2 0x143c3fe8111000e 0x3c3ec8807114a 0x42a0812b0b16) (w 0x2c3dc805b1002 0x6d40c340018f06 0x131c063874b15b6 0x2de400c855b0372)))) (q (q (q (w 0x43fc805b043a 0x1e0c3fb8007872a 0x12c3fd863d07f2 0x1e0a005c0010ff2) (w 0x2c303812b000e 0xd402d88010bf6 0x26c40385ed0c7a 0x1e00087f90096)) (q (w 0x23fc04e84370481 0x201c02d858b0fb2 0x1e0a005c04b0136 0x6fc2ee400f914a) (w 0x1c7439f8503141e 0x10dc0f440158e7a 0x155447f80dd0033 0x12400780150ffe))) (q (q (w 0x1cfc44485ed0016 0x1fec19987b90e3a 0x226c322826115a2 0x17ec01a80070e7a) (w 0x201c305805b1002 0x43fc804b0136 0x20a457b85328017 0x1914130800b0256)) (q (w 0x182c3fd88010bf6 0x1fe4025809b100e 0x1c39e889b0e3a 0x2e02d80350002) (w 0x4a2007c0fb0439 0x1dbc21185db14fa 0x17b42fd87f31006 0xfc478401587f2)))))) (q (q (q (q (q (w 0x13dc1bc802105fa 0x10dc3c181a302b6 0x1ac451686ad0d8a 0x121c24d81850d7a) (w 0x20a41fc806f002a 0x1fcc40187f70256 0xccc3dc85ed006a 0x12c3fd809b100e)) (q (w 0x16442c980010ff2 0x13da00ac05b1002 0x6620682d50032 0x121c00c815b0f05) (w 0xccc3dc85ed08fa 0x12c3fd809b100e 0x98c24687fe8033 0x10dc221845511fe))) (q (q (w 0x200c3d08a39145a 0x201c30585ed0fe6 0x225200fc04b0136 0x7c0ab82d50162) (w 0x541ca80190c82 0x1ee400585930b22 0x1c7444d86d50666 0x1cf43a3888907be)) (q (w 0x1fec40080070e7e 0x1fe4025809b100e 0x1e02d80350002 0x1044029895d05fd) (w 0x2e3d081550ff2 0x15845ae80410251 0x24cc3b7873d07be 0x2c3fb812b1052)))) (q (q (q (w 0x17ec19987b90196 0x1e0c01a805b1002 0x1f43d088030fe6 0x182c2f687fb0922) (w 0x12c04d88070222 0x4aa00ac0010ff2 0x17ec303821d00e6 0x26c40385ed1002)) (q (w 0x5456840198222 0x1ea400c873d1136 0x444248878300fa 0xd402d88010bf6) (w 0x201c30585ed0ff6 0x43fc804b0136 0x5400387fc802b 0x1e84065800a800f))) (q (q (w 0x3c001400b8ff2 0x43fc8039020e 0x2c5c10e400384ea 0x1fdc08880ed0ed6) (w 0x643a387130016 0x20243dc80030f52 0x1fe43c18039000e 0x3e02d80350002)) (q (w 0x10dc3fd84cf00c5 0x1fe401c809b100e 0xa6426782f8803f 0x3c21b83cd00c6) (w 0x4ac41487470daa 0x1ea400580190fee 0x16c40087b90006 0x4440038809006a))))) (q (q (q (q (w 0xe404d88070ff6 0xe3c180010ff2 0x1c4c0fb801f0475 0x17ec2a389330e8e) (w 0x26c40385ed0222 0x2e3fc80390ff6 0x2c3fb88a9009d 0x1e0c01c87fb0006)) (q (w 0x1fe401a805b1002 0x1ff400388090002 0x2e23484a48007 0x2ce414c811f079d) (w 0x1fdc1bc80ef05f2 0x1d1c05e84f50daa 0x4d44218057036e 0x1c40488137164e))) (q (q (w 0x103c3fd87010cea 0x17ec3c1821d024a 0x17b4266805b1002 0xc243800b100e) (w 0x43fc80071012 0x15c04c81f0801f 0x1fdc3fc80a9017a 0x1fec1fc87830033)) (q (w 0x121c005800f0096 0x1c40480010ff2 0x40400c400b8006 0x1fec04d83f9026e) (w 0x202400087f90072 0xfb400184cd000e 0x40409b400f8f06 0xbf200fc40f099a)))) (q (q (q (w 0x1aa41bc800d00a2 0x3a402b808d09ea 0x24408c873d01d6 0x1c43dc89330ede) (w 0x19d400f81350032 0xd440085fb0fe6 0x2c26680071012 0x87438085ed081e)) (q (w 0x26c403800f0ff6 0x1dac02d87830072 0x43fc800300ea 0x35c03080f68007) (w 0xc1d787d9147a 0x1fe420780010ff2 0x278a003c7830002 0x1ee408589a90312))) (q (q (w 0x21e440484870926 0x1cf41ef871d002a 0x17ec2a38933059a 0x178401a805b1002) (w 0x17b43fd839f0bd2 0xc1d5809b100e 0x1ff408880010ff2 0xa4001400b800e)) (q (w 0x1c3fe80151012 0x10ec074828a801b 0x124c0fb8b2f07b6 0x1ee438986fb029a) (w 0x280c421800d0e8e 0x7401987ff0b16 0x200c0c481930e96 0xd402d88010bf6))))))) (q (q (q (q (q (q (w 0x1fec1d785e5073e 0xeac04d88070bda 0x44400087f90006 0x2c3fb80070ffa) (w 0x3e4a08002801b 0xcc39e858b0c0d 0x64c006874b0e3a 0x16c40085fb001e)) (q (w 0x17b41d785e5006a 0xc1d5809b100e 0x1ff408880010ff2 0x87400587f7000e) (w 0xe03280e48003 0xa1a003c61d0001 0x2005caa9008a 0x4c14a400d8446))) (q (q (w 0x2644000400f802e 0x5606f80008027 0x1da200bc0d10001 0x200cc451049a) (w 0x364000401d82e2 0x861148000803f 0x2013c0c50001 0x5dc000402981aa)) (q (w 0xbe1098000805b 0x2019c1790001 0x261c0004035843e 0xf612780008073) (w 0x201fc9ed0001 0x27ec000404193e2 0x11e4dc80008087 0x2024c96d0001)))) (q (q (q (w 0x9bc000404b9412 0x13e0998000809b 0x2028c95b0001 0x159c00040539612) (w 0x15e3d8800080ab 0x202ccaf10001 0x324000405b9382 0x17e4bf800080bb)) (q (w 0x2030c2710001 0x95c000406385a6 0x1c6485800080cb 0x2039c24b0001) (w 0x8c0004075812a 0x615380008047 0x29a03cc5ef0105 0xcc10e40318062))) (q (q (w 0xebc1d6800e80f7 0x1f61ff878a801f 0x1f603e80ad105d 0x1c1d7850700c1) (w 0x64c0118739009e 0x14c0178bbd0456 0x11c4848022800f 0x26f2003c02f000e)) (q (w 0x141c00e873900ae 0x12402f80390026 0x12c017890913e6 0x2d432686208027) (w 0x2ac11f83ed16be 0x1e6428382070bd6 0x272a023c0bb0766 0x2aa024c309061a))))) (q (q (q (q (w 0x1243c4807d0a8e 0x6c40e0894f0b02 0xcc2ab823700d2 0x934229804700be) (w 0x2ec011805d0f16 0x24244f9879300ea 0x19ac025802f045a 0x11e3c080130f32)) (q (w 0x704000802b0f11 0xf411b80690ef6 0x156c4ec878e8057 0x2ac3c483ed07fa) (w 0x17412684530002 0x8401f80bb006e 0x17ec3c882070056 0x6016866b0f26))) (q (q (w 0x13c2ab80691329 0xb43c5800100be 0x1e64023873900a6 0x2424116804b0026) (w 0x6017878113e6 0x17c07d80690005 0x15042a382070f12 0x1e4c029878b0012)) (q (w 0x236a001c02f13e6 0x1c3c3ab81f7145a 0x111c37988d50dde 0x1141f9866b0f1e) (w 0x4e01785f10062 0x64c0d480690461 0x2ec009878b0046 0x13c01985570486)))) (q (q (q (w 0x1ab44d0401380be 0x110c24f871d0d7a 0x255c455806f0e7a 0x1e2427f82cd0106) (w 0x98403481a90ab6 0x1dec00382310f36 0x5401a803b0326 0x17ec3ca80050046)) (q (w 0x19ac3c885ef0f26 0x243c580110f32 0x1e044f98013040e 0x90c000878d005e) (w 0x27ac1e3400580ea 0x10dc3ae83ed110e 0x128c44e83331156 0x93413089810efa))) (q (q (w 0x64c3bd879b0462 0x8c00a8a3d103a 0x34038816d003a 0x443cc80050072) (w 0x17bc28180090f16 0xc0098791040e 0x27cc3c980010f1a 0x1e2000c02f0f02)) (q (w 0x9c03a400387f2 0x1e2ab88d8800b 0x1cba006c40501c5 0x1ce4381800d0022) (w 0x38420580e2801b 0xca4192832f001a 0x1c36f40118e06 0xa4414b8549043a)))))) (q (q (q (q (q (w 0xe2fe8002800f 0x40a009c66f15e9 0x3c03240158cce 0x7600e821c801f) (w 0x872011c0670439 0x1b410e402780d6 0xb60c9821c8057 0x384017c40901c5)) (q (w 0x341928329065e 0x13241f540318e06 0xa54149829700e6 0x34194832f01c2) (w 0xce0188703064a 0x16406080130035 0xc94194832f01c2 0x1bfc06987470e26))) (q (q (w 0x443708007001a 0xcc026870b0e06 0xcbc070803116aa 0x3438183250652) (w 0x121c58e40078e72 0x4603d8520801b 0x4e205802b0629 0x6e04c80271511)) (q (w 0x1b8404c80130e71 0x1ce2009c2930522 0x343de402781e2 0x102c12483e30e26) (w 0x24303872f0e8e 0xa5400386690bda 0xa4c57587310bf6 0x1b7a004c3fd052e)))) (q (q (q (w 0x15042a1800d8022 0x2bac39882910012 0x102004c2970526 0xa4400486ff0822) (w 0x38c3974009852a 0x1504006402b8bfa 0xa5c14886070006 0xe2fe80070bda)) (q (w 0x2c9408b8023004d 0x1d1c38980ed03ee 0x1b8439d810f0006 0x104420784370902) (w 0xca400783cb00c6 0x19ac14a8325065e 0xa4400f80430e5e 0x1442001c0070c46))) (q (q (w 0x15242e785d1124e 0xff42f68055053e 0x182c00a850a801b 0x1fc3858077025a) (w 0x1b84009801b0012 0x7403d86df001a 0x6400b802102da 0xca414982910486)) (q (w 0x188c197832508f6 0x1bfc39d83fd000e 0x54c012400d8006 0x4c3a6870b0e5e) (w 0xa4417a801b0012 0xff414980070bda 0x42004c0030dfe 0x14541dd400f976a))))) (q (q (q (w 0x15414f85490ba2 0xff400680090dc2 0xc37f85ed0e76 0x3c36f80070cd6) (w 0x142004c291052e 0x2c00984090056 0x19ac00186ff0012 0xca41978325000e)) (q (w 0xa4414b800f0dbe 0x1cec017800a8013 0xc37f8009088e 0xca41978325000e) (w 0x16c014802d0e72 0x800500ea 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h28 h32 h60 h75 h81 h91 h96 h120 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1977853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4043 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1214,(R u60 Z2240 60),(R u57 Z3011 57)⟩,⟨(R Z298 u69 69),(R u32 (R u28 Z1619 28) 32),Z2379,Z3321⟩,⟨(R Z644 u5 5),Z1848,Z2488,Z3742⟩,⟨Z929,(R Z2034 u56 56),(R u120 Z2792 120),(R (R Z3922 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2290 37),Z3155⟩,⟨Z403,Z1727,Z2400,Z3449⟩,⟨Z709,(R u37 (R Z1888 u5 5) 37),(R Z2591 u122 122),Z3787⟩,⟨Z1016,(R u57 Z2067 57),(R u120 Z2840 120),(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4115,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1496,Z2336,Z3231⟩,⟨(R (R Z480 u12 12) u26 26),Z1761,Z2426,Z3619⟩,⟨(R Z773 u75 75),(R u37 Z1913 37),Z2647,Z3860⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2141,(R u120 Z2909 120),Z3971⟩⟩,⟨⟨⟨Z181,Z4143,Z181,Z181⟩,Z1553,Z2361,(R u32 Z3268 32)⟩,⟨Z505,Z1800,Z2465,Z3670⟩,⟨Z821,(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨Z1129,Z2201,(R u121 Z2940 121),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4049 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u120 Z1221 120),Z2256,Z3105⟩,⟨Z334,(R u37 (R u1 Z1666 1) 37),Z2383,Z3331⟩,⟨(R Z665 u69 69),Z1854,Z2541,Z3753⟩,⟨Z936,(R u120 Z2047 120),Z2796,(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2307 101),Z3181⟩,⟨(R u1 Z408 1),Z1735,Z2411,Z3500⟩,⟨Z720,(R u101 Z1894 101),Z2600,Z3816⟩,⟨(R Z1037 u92 92),(R u57 Z2080 57),Z2858,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1514 32),Z2342,Z3235⟩,⟨Z491,Z1770,Z2432,Z3644⟩,⟨Z781,(R u101 Z1934 101),(R u60 Z2661 60),Z3864⟩,⟨(R u21 Z1083 21),(R Z2166 u122 122),(R u57 Z2916 57),Z3975⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1569,Z2367,(R u60 Z3276 60)⟩,⟨Z525,Z1811,Z2471,Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R u101 (R u85 Z2736 85) 101),(R Z3900 u20 20)⟩,⟨(R u21 Z1144 21),(R (R Z2221 u75 75) u123 123),(R u121 Z2944 121),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1256 u26 26) u27 27),Z2264,(R u57 Z3117 57)⟩,⟨(R Z352 u69 69),(R u101 (R u65 Z1692 65) 101),Z2388,Z3380⟩,⟨Z674,Z1866,Z2565,Z3760⟩,⟨Z969,(R u120 Z2051 120),Z2823,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u101 Z2316 101),Z3204⟩,⟨(R u1 Z420 1),Z1751,Z2415,Z3517⟩,⟨Z731,(R u101 Z1901 101),Z2618,Z3823⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),(R u120 Z2896 120),Z3956⟩⟩,⟨⟨⟨Z154,Z4133,Z154,Z154⟩,Z1533,Z2347,(R Z3258 u123 123)⟩,⟨Z497,Z1782,Z2444,Z3654⟩,⟨(R u32 Z793 32),(R u101 Z1939 101),(R u120 Z2680 120),Z3874⟩,⟨(R u85 Z1103 85),Z2170,(R u57 Z2921 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z258,Z4159,Z258,Z258⟩,(R u91 Z1596 91),Z2371,(R u120 Z3292 120)⟩,⟨(R (R Z612 u75 75) u92 92),Z1815,Z2480,Z3715⟩,⟨Z920,(R u101 Z1998 101),Z2753,Z3906⟩,⟨(R u85 Z1166 85),Z2225,(R u60 (R u57 Z2949 57) 60),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2275 u124 124),(R u121 Z3138 121)⟩,⟨Z399,Z1712,Z2392,Z3425⟩,⟨Z695,Z1870,Z2580,Z3776⟩,⟨(R u91 Z979 91),(R u120 Z2056 120),(R Z2830 u56 56),(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1478 85),Z2330,(R Z3209 u122 122)⟩,⟨(R Z455 u75 75),Z1755,Z2420,Z3525⟩,⟨Z748,(R u37 Z1907 37),(R Z2642 u123 123),Z3835⟩,⟨(R u85 Z1064 85),Z2135,(R u120 Z2905 120),(R Z3964 u26 26)⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,Z1545,Z2354,(R Z3263 u123 123)⟩,⟨Z501,Z1796,Z2459,Z3663⟩,⟨Z808,(R u37 Z1960 37),Z2689,Z3880⟩,⟨(R u85 Z1108 85),Z2192,(R u57 Z2925 57),(R (R Z4017 u20 20) u26 26)⟩⟩,⟨⟨Z287,(R Z1603 u96 96),Z2375,(R (R Z3313 u96 96) u124 124)⟩,⟨(R (R Z616 u75 75) u92 92),Z1839,Z2484,Z3721⟩,⟨Z924,Z2011,(R Z2776 u56 56),Z3917⟩,⟨(R u85 Z1170 85),(R u60 Z2231 60),(R u60 (R u57 Z3000 57) 60),(R Z4039 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1215 120),Z2251,(R u57 Z3013 57)⟩,⟨Z305,(R u32 (R u28 Z1625 28) 32),Z2380,Z3322⟩,⟨Z645,Z1849,(R u57 Z2490 57),Z3743⟩,⟨(R Z930 u81 81),Z2042,(R u120 Z2793 120),(R (R Z3923 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2291 37),Z3158⟩,⟨Z404,Z1728,Z2401,Z3458⟩,⟨Z710,(R u101 Z1889 101),(R Z2592 u122 122),Z3789⟩,⟨Z1018,(R u57 Z2070 57),(R u120 Z2841 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1500,Z2339,Z3232⟩,⟨Z486,Z1762,Z2427,Z3620⟩,⟨(R Z775 u75 75),(R u37 Z1915 37),(R u60 Z2649 60),Z3861⟩,⟨Z1076,Z2143,(R u120 Z2910 120),Z3972⟩⟩,⟨⟨⟨Z182,Z4146,Z182,Z182⟩,(R u32 Z1557 32),Z2362,(R u60 Z3270 60)⟩,⟨Z506,Z1801,Z2466,Z3689⟩,⟨(R Z824 u96 96),(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R u21 Z1130 21),(R Z2217 u123 123),(R u121 Z2941 121),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1227 120),Z2258,(R u57 Z3106 57)⟩,⟨Z335,(R u37 (R u1 Z1672 1) 37),Z2385,Z3333⟩,⟨(R Z666 u69 69),Z1858,Z2547,Z3756⟩,⟨(R (R Z957 u20 20) u27 27),Z2048,Z2797,(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4101,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2310 101),Z3182⟩,⟨(R u1 Z411 1),Z1737,Z2412,Z3501⟩,⟨Z722,(R u101 Z1895 101),Z2606,Z3817⟩,⟨Z1038,(R u121 Z2093 121),(R u120 Z2887 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1515 32),Z2344,Z3236⟩,⟨Z492,Z1771,Z2434,Z3645⟩,⟨Z786,(R u101 Z1936 101),(R u120 Z2674 120),Z3866⟩,⟨(R u21 Z1085 21),(R Z2167 u122 122),(R u57 Z2917 57),Z3976⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R u91 Z1591 91),Z2368,(R u60 (R u32 Z3277 32) 60)⟩,⟨Z530,Z1812,Z2472,Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u101 (R u85 Z2742 85) 101),(R Z3901 u26 26)⟩,⟨(R u85 Z1156 85),(R (R Z2222 u75 75) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2267,(R u57 Z3118 57)⟩,⟨Z363,(R u101 (R u65 Z1698 65) 101),Z2389,Z3412⟩,⟨Z678,Z1867,Z2567,Z3762⟩,⟨(R u91 Z970 91),(R u120 Z2053 120),Z2824,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4105,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u101 Z2317 101),(R Z3205 u122 122)⟩,⟨(R u65 Z437 65),Z1752,Z2416,Z3519⟩,⟨Z743,(R u101 (R Z1904 u69 69) 101),Z2619,Z3824⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R u120 Z2897 120),Z3959⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4134,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1536,Z2348,(R Z3259 u123 123)⟩,⟨Z498,Z1785,Z2456,Z3656⟩,⟨(R u32 Z797 32),Z1957,Z2683,Z3875⟩,⟨(R u85 Z1104 85),Z2181,(R u57 Z2922 57),(R Z3983 u26 26)⟩⟩,⟨⟨⟨Z262,Z4160,Z262,Z262⟩,(R u91 Z1597 91),Z2372,Z3293⟩,⟨(R Z613 u75 75),Z1817,Z2481,Z3716⟩,⟨Z921,(R u101 Z1999 101),Z2770,Z3910⟩,⟨(R u85 Z1167 85),(R u60 Z2226 60),(R u57 Z2951 57),(R Z4036 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4087,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 (R u91 Z1277 91) 121),Z2276,(R u121 Z3143 121)⟩,⟨Z400,Z1723,Z2394,Z3427⟩,⟨Z696,(R u37 Z1875 37),Z2586,Z3780⟩,⟨(R u91 Z980 91),(R u120 Z2057 120),(R u120 Z2837 120),(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R u85 Z1484 85),Z2332,(R Z3210 u122 122)⟩,⟨Z459,Z1757,Z2421,Z3534⟩,⟨Z760,(R u37 Z1908 37),(R Z2644 u123 123),Z3854⟩,⟨(R u85 Z1066 85),Z2138,(R u120 Z2906 120),Z3967⟩⟩,⟨⟨⟨Z177,Z4140,Z177,Z177⟩,Z1546,Z2356,Z3264⟩,⟨Z502,Z1797,Z2460,Z3665⟩,⟨Z810,(R u37 Z1961 37),(R u120 Z2692 120),Z3881⟩,⟨(R u85 Z1109 85),Z2193,(R u57 Z2926 57),(R Z4020 u20 20)⟩⟩,⟨⟨Z288,(R u32 Z1609 32),Z2376,Z3317⟩,⟨(R Z617 u92 92),Z1842,Z2485,Z3722⟩,⟨Z925,Z2016,(R Z2777 u56 56),(R Z3918 u12 12)⟩,⟨(R u85 Z1171 85),Z2234,(R u60 (R u57 Z3001 57) 60),(R Z4040 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4045 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u120 Z1218 120),Z2253,(R u60 (R u28 Z3070 28) 60)⟩,⟨Z331,(R u32 Z1630 32),Z2381,Z3327⟩,⟨Z647,Z1851,(R u121 Z2516 121),Z3746⟩,⟨(R Z932 u81 81),(R u120 Z2043 120),(R u120 Z2794 120),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1338 u92 92) u122 122),Z2299,Z3179⟩,⟨Z405,Z1729,Z2406,Z3467⟩,⟨Z718,(R u101 Z1890 101),(R Z2593 u122 122),Z3791⟩,⟨Z1028,(R u57 Z2074 57),(R u120 Z2842 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1504 32),Z2340,Z3233⟩,⟨Z488,Z1763,Z2428,Z3632⟩,⟨Z777,(R u101 Z1932 101),Z2650,Z3862⟩,⟨(R u21 Z1080 21),Z2161,(R u120 Z2911 120),Z3973⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,(R u32 Z1562 32),Z2365,(R u60 (R u32 Z3271 32) 60)⟩,⟨Z507,Z1808,Z2468,Z3690⟩,⟨(R Z827 u96 96),(R u101 Z1985 101),(R u37 (R u21 Z2719 21) 37),Z3896⟩,⟨(R u21 Z1133 21),(R (R Z2219 u75 75) u123 123),(R u121 Z2942 121),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4080,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1229 u96 96),Z2260,(R u57 Z3111 57)⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1677 1) 37),Z2386,Z3341⟩,⟨(R Z668 u69 69),Z1859,Z2562,Z3758⟩,⟨(R u91 Z967 91),(R u120 Z2049 120),Z2804,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u101 Z2311 101),Z3184⟩,⟨(R u1 Z414 1),Z1749,Z2413,Z3505⟩,⟨Z723,(R u101 Z1896 101),Z2615,Z3820⟩,⟨(R Z1039 u92 92),(R u121 Z2096 121),(R u120 Z2888 120),Z3953⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4131,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u32 Z1516 32),Z2345,Z3253⟩,⟨Z495,Z1773,Z2435,Z3652⟩,⟨(R u32 Z787 32),(R u101 Z1937 101),Z2677,Z3868⟩,⟨(R u21 Z1086 21),(R Z2168 u122 122),(R u57 Z2919 57),Z3979⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R u91 Z1592 91),Z2369,(R u32 Z3280 32)⟩,⟨(R (R Z533 u12 12) u27 27),Z1813,Z2475,Z3712⟩,⟨Z883,(R u101 Z1996 101),(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨(R u85 Z1157 85),Z2223,(R u60 (R u57 Z2947 57) 60),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),(R Z2270 u124 124),(R u121 Z3132 121)⟩,⟨Z372,(R u101 (R u65 Z1703 65) 101),Z2390,Z3420⟩,⟨Z684,Z1868,Z2574,Z3763⟩,⟨(R u91 Z971 91),(R u120 Z2054 120),Z2826,(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1458 21),Z2325,(R Z3206 u122 122)⟩,⟨(R u65 Z440 65),Z1753,Z2417,Z3521⟩,⟨Z745,Z1905,Z2639,Z3830⟩,⟨(R u85 Z1060 85),Z2112,(R u120 Z2899 120),Z3960⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,Z1543,Z2349,(R Z3260 u123 123)⟩,⟨Z499,Z1788,Z2457,Z3658⟩,⟨Z804,Z1958,(R u120 Z2685 120),Z3876⟩,⟨(R u85 Z1106 85),Z2188,(R u57 Z2923 57),Z3990⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4161,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1598 91),Z2373,(R u120 Z3298 120)⟩,⟨(R (R Z614 u75 75) u92 92),Z1818,Z2482,Z3718⟩,⟨Z922,(R u101 Z2000 101),Z2771,Z3911⟩,⟨(R u85 Z1168 85),Z2228,(R u57 Z2952 57),(R Z4037 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z1319,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨Z401,Z1724,Z2395,Z3430⟩,⟨Z697,(R u37 Z1878 37),(R Z2588 u122 122),Z3784⟩,⟨(R u91 Z982 91),Z2059,(R u120 Z2838 120),Z3940⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1487 85),Z2333,Z3211⟩,⟨Z466,Z1758,Z2424,Z3560⟩,⟨Z770,(R u37 Z1910 37),(R Z2645 u123 123),Z3858⟩,⟨(R u85 Z1068 85),Z2139,(R u120 Z2907 120),Z3968⟩⟩,⟨⟨⟨Z178,Z4141,Z178,Z178⟩,(R Z1547 u96 96),Z2358,(R u60 Z3265 60)⟩,⟨Z503,Z1798,Z2461,Z3666⟩,⟨Z814,(R u37 Z1969 37),(R Z2697 u124 124),Z3882⟩,⟨(R u85 Z1110 85),Z2194,(R u57 Z2929 57),(R Z4021 u20 20)⟩⟩,⟨⟨Z291,(R u32 (R u28 Z1612 28) 32),Z2377,Z3318⟩,⟨Z619,Z1843,Z2486,Z3724⟩,⟨Z926,Z2022,(R u120 Z2790 120),(R Z3919 u12 12)⟩,⟨Z1182,(R u60 Z2235 60),(R u60 (R u57 Z3002 57) 60),(R Z4041 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4048 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1220,Z2254,(R u60 Z3073 60)⟩,⟨Z333,Z1659,Z2382,Z3328⟩,⟨Z648,Z1853,(R Z2537 u81 81),Z3752⟩,⟨(R Z934 u81 81),(R u120 Z2045 120),(R u120 Z2795 120),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3180⟩,⟨Z406,Z1732,Z2409,Z3496⟩,⟨Z719,(R u101 Z1891 101),Z2594,Z3810⟩,⟨(R Z1036 u92 92),(R u57 Z2076 57),Z2850,Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1510,Z2341,Z3234⟩,⟨Z489,Z1765,Z2430,Z3635⟩,⟨(R u32 Z780 32),(R u101 Z1933 101),(R u60 Z2655 60),Z3863⟩,⟨(R u21 Z1081 21),(R Z2164 u122 122),(R u57 Z2915 57),Z3974⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R u32 Z1563 32),Z2366,(R u32 Z3274 32)⟩,⟨Z510,Z1809,Z2470,Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R u37 (R u21 Z2720 21) 37),Z3897⟩,⟨(R u21 Z1142 21),(R (R Z2220 u75 75) u123 123),(R u121 Z2943 121),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4081,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,Z2262,(R u57 Z3112 57)⟩,⟨(R Z350 u69 69),(R u37 (R u1 Z1678 1) 37),Z2387,Z3357⟩,⟨Z671,Z1865,Z2563,Z3759⟩,⟨Z968,Z2050,Z2806,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u101 Z2313 101),Z3200⟩,⟨(R u1 Z417 1),Z1750,Z2414,Z3506⟩,⟨Z724,(R u101 Z1898 101),Z2616,Z3822⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),(R u120 Z2893 120),Z3954⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1532,Z2346,Z3257⟩,⟨Z496,Z1774,Z2437,Z3653⟩,⟨Z792,(R u101 Z1938 101),(R u120 Z2679 120),Z3873⟩,⟨Z1102,(R Z2169 u122 122),(R u57 Z2920 57),Z3980⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,Z1595,Z2370,(R u60 (R u32 Z3283 32) 60)⟩,⟨Z602,Z1814,Z2476,Z3713⟩,⟨(R (R Z904 u20 20) u26 26),(R u101 Z1997 101),(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨(R u85 Z1159 85),Z2224,(R u60 (R u57 Z2948 57) 60),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1271 121),(R Z2272 u124 124),(R u121 Z3137 121)⟩,⟨Z383,(R u101 (R u65 Z1704 65) 101),Z2391,Z3424⟩,⟨Z694,Z1869,Z2577,Z3775⟩,⟨Z972,Z2055,(R Z2829 u56 56),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1475 85),Z2329,(R Z3207 u122 122)⟩,⟨(R u65 Z441 65),Z1754,Z2418,Z3524⟩,⟨Z746,(R u37 Z1906 37),(R Z2641 u123 123),Z3833⟩,⟨(R u85 Z1062 85),Z2117,(R u120 Z2901 120),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,Z1544,Z2353,(R Z3262 u123 123)⟩,⟨Z500,Z1791,Z2458,Z3661⟩,⟨Z807,(R u37 Z1959 37),(R u120 Z2686 120),Z3878⟩,⟨(R u85 Z1107 85),Z2191,(R u57 Z2924 57),Z4006⟩⟩,⟨⟨⟨Z284,Z4167,Z284,Z284⟩,Z1599,Z2374,(R u120 Z3304 120)⟩,⟨(R (R Z615 u75 75) u92 92),Z1819,Z2483,Z3719⟩,⟨Z923,Z2009,(R Z2774 u56 56),Z3913⟩,⟨(R u85 Z1169 85),(R u60 Z2229 60),(R u57 Z2954 57),(R Z4038 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1331,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨Z402,Z1726,Z2399,Z3446⟩,⟨Z698,(R u37 Z1882 37),(R Z2589 u122 122),Z3786⟩,⟨(R Z985 u81 81),Z2064,(R u120 Z2839 120),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4113,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1488 85),Z2335,Z3226⟩,⟨Z477,Z1760,Z2425,Z3613⟩,⟨(R Z772 u75 75),(R u37 Z1911 37),(R Z2646 u123 123),Z3859⟩,⟨(R u85 Z1073 85),Z2140,(R u120 Z2908 120),Z3969⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,(R Z1550 u96 96),Z2359,Z3267⟩,⟨Z504,Z1799,Z2462,Z3668⟩,⟨Z816,(R u37 Z1970 37),Z2700,Z3883⟩,⟨(R u85 Z1111 85),Z2195,(R u121 Z2939 121),(R Z4022 u20 20)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 (R u28 Z1613 28) 32),Z2378,Z3319⟩,⟨(R Z643 u5 5),Z1844,Z2487,Z3737⟩,⟨Z927,Z2029,(R u120 Z2791 120),(R Z3920 u12 12)⟩,⟨(R u32 Z1196 32),(R u60 Z2237 60),(R u57 Z3010 57),(R Z4042 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
