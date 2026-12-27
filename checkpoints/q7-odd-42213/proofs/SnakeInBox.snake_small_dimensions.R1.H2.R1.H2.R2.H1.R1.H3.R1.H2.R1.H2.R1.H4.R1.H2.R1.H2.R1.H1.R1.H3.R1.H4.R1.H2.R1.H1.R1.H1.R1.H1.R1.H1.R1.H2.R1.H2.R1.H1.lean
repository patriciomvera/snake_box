import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 1753174) (lf 141838207991812) (lf 141838207991812)) (lf 26941189333009) (lf 6376005711) (lf 2007267)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 1540282755446358086) (lf 9335178535360133824700)) (node (lf 7010483411371519295630) (lf 864795044787683500) (lf 1585320401457250336) (lf 3309867)) (node (lf 1384489) (lf 125908377215173) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 132504104607919) (lf 1712209) (lf 16980549861)) (node (lf 1220629) (lf 9076653869361651925142) (lf 104576584825608357357961242) (lf 17248952513)) (node (lf 123708011454609) (lf 34638307647519) (lf 1603340847750594596) (lf 3375425)) (node (lf 8560118009301034123428) (lf 12027664488512367419398) (lf 1080994217999302828) (lf 3178861))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 132505178579089) (lf 1153056760913526968)) (node (lf 10256632915856606773254) (lf 4094124059) (lf 8389402717) (lf 3449251)) (node (lf 125905692598437) (lf 1441187619047702576) (lf 128108608413863) (lf 3457353)) (node (lf 4094009381) (lf 1477220814650114056) (lf 131957436039342) (lf 3506547))) (node (node (node (lf 900799099506311300) (lf 125358553464916) (lf 900799099506311300) (lf 900799099506311300)) (lf 1387137825643986964) (lf 981902380739747986) (lf 1711436586065690684)) (node (lf 4093911067) (lf 35738221977645) (lf 6510338135) (lf 3490079)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 15638257833) (lf 3359063)) (node (lf 7449468967) (lf 5436448837) (lf 141303419347121) (lf 3441023)))) (node (node (node (node (lf 9798992004) (lf 1966192) (lf 9798992004) (lf 9798992004)) (lf 26941055115281) (lf 5302181903) (lf 2023635)) (node (lf 7674638256168252833928) (lf 1396149973036613654) (lf 14430134471) (lf 7449862207)) (node (lf 8191210140077751713934) (lf 1564735) (lf 15101304993) (lf 3375413)) (node (lf 26940786647049) (lf 125908377182341) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 53331750395977) (lf 16443547829)) (node (lf 3556941829) (lf 106115288719541) (lf 14698569883) (lf 3162371)) (node (lf 29140078370853) (lf 106115691405495) (lf 9003074085041039229092) (lf 3506497)) (node (lf 8560118009301034107016) (lf 127008023060679) (lf 7584211047) (lf 3244399))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 12282405043) (lf 1728595) (lf 8389615675)) (node (lf 100615985488007) (lf 16845873339) (lf 139103322218715) (lf 3383707)) (node (lf 125906229502117) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3195211)) (node (lf 12685025453) (lf 13490512009) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 9961593097067841052678) (lf 123159664394326) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 101716973740197) (lf 1531274456545771540) (lf 1711436585126035516)) (node (lf 6241394709) (lf 68723839311917) (lf 6376087639) (lf 3211559)) (node (lf 10847144912193109417990) (lf 46734412161093) (lf 15638241481) (lf 3490135)) (node (lf 11879702695) (lf 7315497029) (lf 9445818464107209818288) (lf 1179664)))) (node (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (lf 62126769446953) (lf 14027448519) (lf 2056371)) (node (lf 5570224147) (lf 105015777091751) (lf 9076798001593970114710) (lf 210014103650366)) (node (lf 53330676293663) (lf 35738356211759) (lf 1859683) (lf 3506485)) (node (lf 1333088032240467976) (lf 1630279) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 1543626759) (lf 138550545711156) (lf 1543626759) (lf 1543626759)) (lf 132504104607913) (lf 62128917192777) (lf 2023607)) (node (lf 117110136283283) (lf 12953526455) (lf 6510321755) (lf 3227907)) (node (lf 55528088969221) (lf 106115691307167) (lf 9003074085041038983332) (lf 3227973)) (node (lf 1433773) (lf 127008023044231) (lf 7584210991) (lf 3408241))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 12282388627) (lf 6107619411) (lf 16980599003)) (node (lf 963870385950048390) (lf 16845856923) (lf 1008927827197329612) (lf 3293455)) (node (lf 1026915284316102788) (lf 141300197744801) (lf 9076870067985174806694) (lf 3359055)) (node (lf 15906218149) (lf 8560226109437932765320) (lf 13577312605488510795824) (lf 3416479))) (node (node (node (lf 113810124972175) (lf 125359358771296) (lf 113810124972175) (lf 113810124972175)) (lf 6936804533563976614036) (lf 14832804051) (lf 141304224653533)) (node (lf 86441664369572614550798358) (lf 8389107765) (lf 1008928926708973774) (lf 3408169)) (node (lf 127005875314855) (lf 46734143692805) (lf 16175145129) (lf 3440987)) (node (lf 11745419407) (lf 15906513101) (lf 1007699) (lf 116557896908816)))) (node (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (lf 91882494649641645491191824) (lf 16040714439) (lf 2072821)) (node (lf 14161191059) (lf 100617327796375) (lf 1843413) (lf 17249050817)) (node (lf 53330676293649) (lf 4362592287) (lf 15436906723) (lf 3424567)) (node (lf 101716168335525) (lf 47833655336967) (lf 139104396091565) (lf 3424615))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 8855301943827497320616) (lf 101553310987325458780586000) (lf 2023609)) (node (lf 47832446984211) (lf 12416622761) (lf 68725987057749) (lf 3318163)) (node (lf 10773348923201055662084) (lf 864796144299262110) (lf 1612349146651181126) (lf 3342663)) (node (lf 1417261) (lf 40136939708425) (lf 132507192058063) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 131954818023496) (lf 110512261111943) (lf 110512261111943)) (lf 29140480991253) (lf 14295916691) (lf 2072701)) (node (lf 6107127827) (lf 4362575931) (lf 1826911) (lf 3277079)) (node (lf 56628003282983) (lf 141300197695665) (lf 128108608659625) (lf 3424597)) (node (lf 4228259887) (lf 1794253) (lf 132507192107217) (lf 3539325))) (node (node (node (lf 18143082831881) (lf 126459138850916) (lf 18143082831881) (lf 18143082831881)) (lf 9002857884217955877012) (lf 14295802005) (lf 9445872513900345131228)) (node (lf 122608365609119) (lf 106115557138605) (lf 53332689952801) (lf 3522857)) (node (lf 127005875298439) (lf 11953868503918762827780) (lf 1941613) (lf 3408225)) (node (lf 16040452239) (lf 15906611405) (lf 679987) (lf 1490998))))) (node (node (node (node (node (lf 1106053) (lf 1835104) (lf 1106053) (lf 1106053)) (lf 62125695688745) (lf 7449747535) (lf 2007219)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 9445872510601273245884)) (node (lf 8191075032088930599054) (lf 1135012671898730676) (lf 1585320401323032608) (lf 3326251)) (node (lf 26940786663461) (lf 125907571875973) (lf 68727060930605) (lf 3539297))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 53331750412361) (lf 16980549845)) (node (lf 3556941843) (lf 9076626847213796245654) (lf 14832853203) (lf 17248821441)) (node (lf 123156108132496) (lf 4228309039) (lf 1603336999258325028) (lf 3408193)) (node (lf 8560081976655523119240) (lf 12027736546106405347334) (lf 1135039063399170220) (lf 3309933))) (node (node (node (lf 10134610055) (lf 109964048269376) (lf 10134610055) (lf 10134610055)) (lf 3557187603) (lf 132506252353681) (lf 2056315)) (node (lf 10256777031044682629126) (lf 8254890043) (lf 68725718556749) (lf 3482023)) (node (lf 99517145063557) (lf 1441187619047702560) (lf 127008828350631) (lf 3490121)) (node (lf 7315234853) (lf 1477224663142154248) (lf 131407076245678) (lf 3539315))) (node (node (node (lf 900812293645844612) (lf 126458065109076) (lf 900812293645844612) (lf 900812293645844612)) (lf 11363464594523139899412) (lf 1744981) (lf 1711436586065559612)) (node (lf 4093861909) (lf 4362575925) (lf 53332690001951) (lf 3178789)) (node (lf 56628540137479) (lf 9445602264933327044768) (lf 128108608430249) (lf 3408215)) (node (lf 7449600047) (lf 6241787981) (lf 9445818464107210014928) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 2064508) (lf 1089541) (lf 1089541)) (lf 62125695672361) (lf 7449862223) (lf 2023603)) (node (lf 1543675923) (lf 11437260579116744491030) (lf 14430134423) (lf 210014909087838)) (node (lf 1318945) (lf 35738356244535) (lf 15101206689) (lf 3391797)) (node (lf 10920688686960707141640) (lf 954875284611965060) (lf 13429734148748914294828) (lf 3391845))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 132504104607917) (lf 62127843418185) (lf 16443416757)) (node (lf 5704425477) (lf 101717107974313) (lf 1810525) (lf 3187075)) (node (lf 55528357437477) (lf 106115691405471) (lf 8707908163813707907236) (lf 3522881)) (node (lf 385069) (lf 127007083520135) (lf 62129856897103) (lf 3285391))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 5839167571) (lf 1007707)) (node (lf 118209782210711) (lf 12819325083) (lf 139103053766869) (lf 3178761)) (node (lf 125905692565637) (lf 106115691421857) (lf 8781695141208057757862) (lf 3244363)) (node (lf 15906250925) (lf 14027399365) (lf 1657386792662171728) (lf 3219847))) (node (node (node (lf 9961593105864873598982) (lf 125358687682646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 103916265447589) (lf 1531270608053633044) (lf 141304224768237)) (node (lf 6241624097) (lf 8389140541) (lf 6376054863) (lf 3227943)) (node (lf 100617059377319) (lf 55530505183301) (lf 15638241449) (lf 3539287)) (node (lf 12819243183) (lf 7315628109) (lf 9445818464106941382832) (lf 86871082516496)))) (node (node (node (node (lf 2483200005) (lf 109961766567966) (lf 2483200005) (lf 2483200005)) (lf 62125695639569) (lf 14966989007) (lf 1859763)) (node (lf 82814444134824463330082835) (lf 105015777091735) (lf 1761493) (lf 1720442135247568958)) (node (lf 4362346513) (lf 35738356211743) (lf 6913040483) (lf 3522869)) (node (lf 1333091880732508168) (lf 47834058006599) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 53331750363153) (lf 16577781975)) (node (lf 117110136283269) (lf 12416639145) (lf 68725718605909) (lf 3252619)) (node (lf 55528894341157) (lf 105015911309471) (lf 1892455) (lf 3293509)) (node (lf 1532077) (lf 963883583378350214) (lf 7449927759) (lf 3441009))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 12550824083) (lf 5839151123) (lf 16980598971)) (node (lf 1269787) (lf 9224227824150620029082) (lf 1135030266232520916) (lf 3522833)) (node (lf 1026919682631049348) (lf 106115557171377) (lf 132506789404901) (lf 3211601)) (node (lf 15906349229) (lf 745551) (lf 1657386792661942320) (lf 3441021))) (node (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 9002857885867424759972) (lf 14295916741) (lf 141304224653501)) (node (lf 86441664369572614550798350) (lf 106115557187765) (lf 1843297) (lf 3424553)) (node (lf 127004935774343) (lf 55530236715013) (lf 132506789159081) (lf 3490139)) (node (lf 16040452263) (lf 14832738501) (lf 1007667) (lf 1294366)))) (node (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 106114751783081) (lf 13893165199) (lf 2007269)) (node (lf 14161207443) (lf 105015642742935) (lf 1745097) (lf 141304224686273)) (node (lf 106113677910161) (lf 34638576148511) (lf 1876069) (lf 3473719)) (node (lf 92919941079177) (lf 56629748359175) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 8855301943827497320592) (lf 114912858284177) (lf 2105589)) (node (lf 47830836371463) (lf 12953526441) (lf 6510321749) (lf 3326211)) (node (lf 10773348927599370608644) (lf 1581121) (lf 1612349146651181094) (lf 3375433)) (node (lf 3288703013) (lf 44535120453641) (lf 132507192058031) (lf 3539313))) (node (node (node (lf 92918464454789) (lf 138551887888456) (lf 92918464454789) (lf 92918464454789)) (lf 33538661720085) (lf 14698602707) (lf 68727732019293)) (node (lf 102815008776339) (lf 68723839311931) (lf 53332690034775) (lf 3326231)) (node (lf 30239321546759) (lf 7121298999747529801888) (lf 16175145191) (lf 3473749)) (node (lf 7449485359) (lf 1794255) (lf 141303419363505) (lf 3359103))) (node (node (node (lf 26940249612297) (lf 131956697071716) (lf 26940249612297) (lf 26940249612297)) (lf 9002857885867424645268) (lf 9003002017000365523092) (lf 9445872513900345131196)) (node (lf 105014032031895) (lf 139101174472885) (lf 1585320401457348688) (lf 3162411)) (node (lf 819750800968704134) (lf 11953940561512800755716) (lf 68727060930661) (lf 3440993)) (node (lf 8781505959783715618958) (lf 15906480269) (lf 1666398938913718322) (lf 1572928))))) (node (node (node (node (node (lf 1204357) (lf 1867876) (lf 1204357) (lf 1204357)) (lf 62126769446959) (lf 6375989319) (lf 2056439)) (node (lf 7674638256168252850316) (lf 1396149973036711958) (lf 1540278906820018198) (lf 8255299647)) (node (lf 8191210140627843104910) (lf 1135012671898730668) (lf 15101321437) (lf 3457327)) (node (lf 22542605918217) (lf 125908377247941) (lf 62129722466349) (lf 3228003))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 106114751766697) (lf 62127843434569) (lf 16980549813)) (node (lf 5704425491) (lf 9076653869361651826838) (lf 14832853147) (lf 141303419248833)) (node (lf 123158188531870) (lf 4228309023) (lf 1603340847750348836) (lf 3440961)) (node (lf 8560118005452542083208) (lf 12027736550504854511622) (lf 1135037413527748780) (lf 3342701))) (node (node (node (lf 11208417415) (lf 116561118134336) (lf 11208417415) (lf 11208417415)) (lf 3959873587) (lf 8855446076609906966728) (lf 1024123)) (node (lf 100615985488019) (lf 12819341499) (lf 6241820749) (lf 3514795)) (node (lf 125906229469349) (lf 11806208975238779502624) (lf 131407143297191) (lf 3539273)) (node (lf 7315365933) (lf 1477224663142137864) (lf 1974385) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 131955623329876) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (lf 6241345557) (lf 68723839311925) (lf 6510338127) (lf 3227941)) (node (lf 10846928735012546469894) (lf 9445602263833815416992) (lf 16175145189) (lf 3424599)) (node (lf 7449468943) (lf 7315529805) (lf 9445818464107210014896) (lf 3506559)))) (node (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (lf 62126769446957) (lf 7449731087) (lf 2056419)) (node (lf 1812111379) (lf 101717107957927) (lf 14967038151) (lf 210014909087806)) (node (lf 4362346527) (lf 35738356244511) (lf 17248821409) (lf 3424565)) (node (lf 1333091880732508196) (lf 1026932878649892996) (lf 13429788193594314162220) (lf 3424613))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 132503030833297) (lf 44535388905489) (lf 2023655)) (node (lf 5704687637) (lf 12416639157) (lf 53332555817045) (lf 3195139)) (node (lf 29139809902597) (lf 106115691372719) (lf 9003056068993060733092) (lf 3547567)) (node (lf 483373) (lf 127008023109831) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 40134925950983) (lf 126456722931776) (lf 40134925950983) (lf 40134925950983)) (lf 12148170899) (lf 6107603027) (lf 1007675)) (node (lf 118209782145159) (lf 16845889723) (lf 139103322218701) (lf 3293449)) (node (lf 125906229436549) (lf 106115691389105) (lf 9076843046387410583718) (lf 3293515)) (node (lf 12684992677) (lf 13490495625) (lf 1657386792662171696) (lf 3375485))) (node (node (node (lf 87420906365063) (lf 126458199326806) (lf 87420906365063) (lf 87420906365063)) (lf 101716973625493) (lf 12544200348022960848916) (lf 139105067180221)) (node (lf 6241624085) (lf 4094074925) (lf 6376054815) (lf 3309863)) (node (lf 127005338443943) (lf 42336097181701) (lf 128108474212521) (lf 3359067)) (node (lf 16040468655) (lf 14027432133) (lf 9445818463007429755056) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 62126769446929) (lf 16040730831) (lf 1728691)) (node (lf 10134659219) (lf 101717107859607) (lf 1843415) (lf 17249050865)) (node (lf 6509830161) (lf 4362592311) (lf 194620404039779) (lf 3359031)) (node (lf 1333091880732491784) (lf 56630151028807) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 4764852231) (lf 109963377180726) (lf 4764852231) (lf 4764852231)) (lf 132504104607889) (lf 62127843385361) (lf 16577781943)) (node (lf 116558232961156) (lf 106115288703145) (lf 6241869909) (lf 3260675)) (node (lf 55528894275589) (lf 105015642808479) (lf 61029808365607) (lf 3211591)) (node (lf 1532079) (lf 1035941177416278150) (lf 7449927727) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 125357748158536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 837769598330101906) (lf 6107586579) (lf 16846119099)) (node (lf 2080595987) (lf 1548349) (lf 1135028616763703500) (lf 3522835)) (node (lf 1368103) (lf 106115557105825) (lf 15638257893) (lf 3375445)) (node (lf 1433647) (lf 181425459019852) (lf 1657386792527724592) (lf 3473789))) (node (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 9002857885867424759956) (lf 14832804037) (lf 141304224522429)) (node (lf 86441664369572614550765582) (lf 139101174472891) (lf 53332690051153) (lf 3457321)) (node (lf 127005875364007) (lf 55531042086981) (lf 15638012073) (lf 3318163)) (node (lf 12819226767) (lf 15906480325) (lf 811091) (lf 1376296)))) (node (node (node (node (lf 11074084997) (lf 131951999451166) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 16040845519) (lf 2007253)) (node (lf 14161240211) (lf 7010591510958326464662) (lf 1843401) (lf 141304224555201)) (node (lf 123705863954577) (lf 4228341815) (lf 59930162520101) (lf 3506487)) (node (lf 101716705222823) (lf 56630687948871) (lf 139104127590573) (lf 3506535))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 132505178595473) (lf 2105529)) (node (lf 47832447049751) (lf 864792845495992488) (lf 68725987057741) (lf 3350935)) (node (lf 99517413531813) (lf 35738356260913) (lf 1612345298024710182) (lf 3408201)) (node (lf 4094042157) (lf 44535120437257) (lf 132507191861423) (lf 3359091))) (node (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 1387141674136125476) (lf 14430134419) (lf 68726792364093)) (node (lf 119859250946194) (lf 4094124085) (lf 6510338139) (lf 3359007)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 132506789404873) (lf 3490133)) (node (lf 4228243495) (lf 14631420108) (lf 132507057856721) (lf 3383707))) (node (node (node (lf 82209907429036952849072136) (lf 138553766936676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1499191) (lf 1761367) (lf 9445872513900345000124)) (node (lf 105014031999119) (lf 139101174472877) (lf 12986944728738600452128) (lf 3195179)) (node (lf 1035923583082487942) (lf 11953940565911115702276) (lf 62129722662989) (lf 3473761)) (node (lf 1450033) (lf 1695823) (lf 2023669) (lf 1638472))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 7449731143) (lf 2023651)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 1540282755446259734) (lf 8255168575)) (node (lf 8191210140627843072142) (lf 1135012671898681516) (lf 15101305041) (lf 3178801)) (node (lf 26940786663433) (lf 125907840311429) (lf 68726792429645) (lf 3342691))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 62128917192783) (lf 16443547861)) (node (lf 46732801122323) (lf 9076653868811560468630) (lf 14967070875) (lf 1157563658807279808)) (node (lf 1351717) (lf 4228243487) (lf 9003074085041039229124) (lf 3473729)) (node (lf 8560118009301034123400) (lf 127007486189767) (lf 1957999) (lf 3211631))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 3691405331) (lf 8265082710607389065360) (lf 8389615707)) (node (lf 118209782145171) (lf 12685107379) (lf 8389369941) (lf 3547567)) (node (lf 125905424130181) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3162443)) (node (lf 11879686309) (lf 13490512069) (lf 62129856946257) (lf 3449251))) (node (node (node (lf 112161729912964) (lf 138552693194836) (lf 112161729912964) (lf 112161729912964)) (lf 103916265447603) (lf 12544200348022960848916) (lf 14020088513050138345532)) (node (lf 4093911061) (lf 4362575917) (lf 6510338079) (lf 3309861)) (node (lf 10847144907794660253702) (lf 1613893) (lf 132506789388457) (lf 3473751)) (node (lf 91277957943850287122137102) (lf 6241755205) (lf 8892402629997261095088) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (lf 35737416572945) (lf 100949364644900102929432590) (lf 2056403)) (node (lf 3422724115) (lf 101717107957911) (lf 14430036119) (lf 210014908956734)) (node (lf 6509830175) (lf 4362592315) (lf 9445746397716005126304) (lf 3473717)) (node (lf 10920688686960707141640) (lf 1026937276964839556) (lf 13429788191944442740780) (lf 3457381))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 106114751733905) (lf 62128917192781) (lf 2023639)) (node (lf 46732801122309) (lf 106115288719529) (lf 68725987057755) (lf 3219847)) (node (lf 55528894308389) (lf 106115691372703) (lf 9003074083391570215076) (lf 3178821)) (node (lf 163831125229612) (lf 127007486173319) (lf 7584211023) (lf 3375473))) (node (node (node (lf 22541129293829) (lf 131954281152576) (lf 22541129293829) (lf 22541129293829)) (lf 12550856883) (lf 5704933395) (lf 8255135803)) (node (lf 963857191810515078) (lf 12550824091) (lf 139103053717709) (lf 3244303)) (node (lf 810742502202318980) (lf 141300197744817) (lf 9076870068535266164902) (lf 3342667)) (node (lf 11611185293) (lf 14027399305) (lf 13577312605488510795824) (lf 3391869))) (node (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 103915996881045) (lf 1531274456545656852) (lf 139105067049149)) (node (lf 1302559) (lf 68723570810925) (lf 122610245099679) (lf 3375401)) (node (lf 100616656707719) (lf 55531042054213) (lf 16175145161) (lf 3391835)) (node (lf 12819226791) (lf 14832771277) (lf 1007715) (lf 109960827043856)))) (node (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 91880723694654925561987088) (lf 14966972615) (lf 9224480056518695862450)) (node (lf 10403094675) (lf 105015642841255) (lf 1761481) (lf 17249050849)) (node (lf 6510092321) (lf 4362592303) (lf 15504023779) (lf 3408183)) (node (lf 97318121824421) (lf 56630687899719) (lf 139104396091597) (lf 3408231))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 7084346957107568115856) (lf 62128917192721) (lf 16577650871)) (node (lf 1237015) (lf 12953526453) (lf 53332555767885) (lf 3293443)) (node (lf 10773132750418941878276) (lf 864796144299327662) (lf 61029808136231) (lf 3227975)) (node (lf 12483674284) (lf 1646665) (lf 13503521126143398363182) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1482805) (lf 14698586323) (lf 138555311210682)) (node (lf 3959676955) (lf 35738222026805) (lf 1135030266232471756) (lf 3211543)) (node (lf 30239724216359) (lf 141300197728417) (lf 128108608659657) (lf 3391829)) (node (lf 3288719399) (lf 1695949) (lf 141303419363565) (lf 3506557))) (node (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002839869819446395028) (lf 14832803989) (lf 139104127525053)) (node (lf 105014166282391) (lf 139100906021045) (lf 53332690051105) (lf 3506473)) (node (lf 127005338427527) (lf 55531042021381) (lf 8855486620552901755048) (lf 3375457)) (node (lf 16040583343) (lf 13758931085) (lf 811059) (lf 1474612)))) (node (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 16040714383) (lf 2007221)) (node (lf 7748434236364146507923) (lf 9076653869361651925158) (lf 123159665344712) (lf 17248952545)) (node (lf 123708011454623) (lf 4228341791) (lf 1603340847750594628) (lf 3522871)) (node (lf 6789194545579406164104) (lf 56630687883271) (lf 130307497500845) (lf 3539303))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 3691421747) (lf 132506252353741) (lf 1908921)) (node (lf 47832446984199) (lf 4228358203) (lf 6510321741) (lf 3416479)) (node (lf 95119098552453) (lf 35738356260897) (lf 1612349146650951718) (lf 3424585)) (node (lf 7315267629) (lf 1477224663142154308) (lf 131407143362735) (lf 3391859))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136125460) (lf 14698569875) (lf 1711436586065690716)) (node (lf 2214813717) (lf 68723570860085) (lf 53332690001999) (lf 3440927)) (node (lf 56627600613383) (lf 9445602264933595545760) (lf 15638257865) (lf 3539285)) (node (lf 3154436111) (lf 1679437) (lf 132507057856689) (lf 3408255))) (node (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307680279) (lf 52232641372183) (lf 9445872513899808129212)) (node (lf 122608365592727) (lf 139100905971885) (lf 1585320401457348640) (lf 3244331)) (node (lf 1035927981531652230) (lf 125907840344261) (lf 62129722662957) (lf 3490145)) (node (lf 35737416622121) (lf 5436465223) (lf 2056437) (lf 1736788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1202442c3970901 0x2443c39d09be 0xa92444c0b9017e 0x9ea14ec29d0c16) (w 0xa82138c2710c06 0x191434742a58492 0x120a446c3251117 0x17c4232488f8896)) (q (w 0x1b0c3e9875b0cbe 0x14943c6878f0d82 0x1a3a448c57b06de 0x158c1e848938be2) (w 0x225e3e8878a912b 0x17fc33f48998f62 0x1f743b0467f8d06 0x121c44dc73b0d07))) (q (q (w 0xa1a44ec3970782 0x1e6c38e853d0bee 0x1d9c3b486c30d8a 0x227e1cb815d090e) (w 0x2232450c7dd0e29 0x1f443e748a389ce 0x197c453c779114b 0x14ac30085309153)) (q (w 0xc8c0ab82828a57 0x1b8c37f8139035e 0x1aa435886ab0d66 0x184c2a445318002) (w 0x16a434646e38c16 0x1a3c2f982849157 0x1b0436287e10e3a 0x120a456c7650ed2)))) (q (q (q (w 0x8fc14248af8bf2 0x112c23448b1817a 0x22d63ee87da9167 0x198c34788b78f9a) (w 0x22ee32284ed1173 0x22f622580bd0909 0x2f427688ad0905 0x22943d848bf8896)) (q (w 0x230e2e5865f1183 0x2316128824f01b9 0x1a42463c5ef0d25 0x2122464c6c90fb6) (w 0x2142424c6990d2e 0x232e42488770d46 0x6da466c6050cf1 0x14e2467c32b0662))) (q (q (w 0x126c3ff48d18a26 0x200a46ac7fd11a7 0x1d5246bc7fd093a 0x119c46cc7610fba) (w 0x14e2233c44b0902 0x1f4439148c7918e 0x23763e5874891b7 0x1f6c46fc7dd0eed)) (q (w 0x11aa471c50111c3 0x1ef42fd48e591b2 0x15e42e747bd8d92 0x1b243ed868e91cf) (w 0x1f1c38648e98e42 0x1e6c3db876691d7 0x23be2fa852291db 0x1e6436087e10d25))))) (q (q (q (q (w 0x23ce3e8875691e3 0x237c3b048f58ef2 0x1dda47bc48111bf 0x1e043bf48c99192) (w 0x140447dc72911f3 0x1c2a47fc34511fb 0xaec3fd490191b6 0x191434549038fea)) (q (w 0x241e0068260920b 0x982484c7c70eb1 0x242e3ae86c50e22 0x1204486c5f10d15) (w 0x24460a2852c921f 0x140a489c6c50fc9 0x1d5c35f89158ef2 0x2466471868e922f))) (q (q (w 0x1fea48dc7d10ef1 0x1a3248ec7f5056a 0x1c8c1a4491f8c8a 0x248e47e83489243) (w 0x1914492c3150d1d 0x24a63ee8720924f 0x1f6c3648721068d 0x24b63ee87cc9257)) (q (w 0x6da497c8a10e41 0x182c13a4931827a 0x24d611281b69267 0xa0a49bc23106c9) (w 0x17cc34549398e2a 0x24f63ee87ae9277 0x1864418493f8f2a 0x164433f49418c3e)))) (q (q (q (w 0x25163e887b09287 0xf5438087750e99 0x2c40044947835e 0x1024206890e9293) (w 0x243e118835c881b 0x18944a5c2fb0cf9 0x253e16a867c929b 0x1c0e0d786bd0e05)) (q (w 0x148a4a8c8930901 0x194c0db49538bee 0x255e270850092ab 0x1b6a4acc5a90d21) (w 0x71c0db46db8d7a 0x25763e8870a92b7 0x257e3ae87810e21 0x8fc485c90b08d5))) (q (q (w 0x1e3c3db875a92c3 0x2596291846b12c7 0x259e0b886350a9d 0x20124b4c16b0539) (w 0x24a43ed496b8af6 0x25b649586909253 0x11b24b7c9010691 0x11ba236c2630bf2)) (q (w 0x1e043ae4971922e 0x25d615c864092e7 0x19fa4bbc2310351 0x1f743ca49798af2) (w 0x1a3a4bec78912f7 0x1854151497f8c96 0x17cc34749818c12 0x25f64be853c9307)))))) (q (q (q (q (q (w 0x6ba4c2c5f908d5 0x24f43ed49878e02 0x1a444c4c5d3127b 0x263649e868c9317) (w 0x263e2b18173034d 0x1a424c8c6030cf1 0x17cc13049938b4e 0x1afc3ed870b0d1e)) (q (w 0x1c8439189958d92 0x4f40d44997868e 0x24ac4554999844a 0x266e44984829257) (w 0x69a4cec6370545 0xd0a4cfc5730462 0x23ac3e9492f925e 0x268e3e387d29343))) (q (q (w 0x25224d2c9a10cc5 0x25bc13249498166 0xd0a4b7c12f0422 0x1afc39189a7862a) (w 0x26a611f825f0e16 0x198a4d5c4c10cc5 0x22843e649ad8c8a 0x191418a86630506)) (q (w 0x1fe24d8c2e5135f 0x22e24d9c7f7055a 0xc5414148b98c8a 0x26de3908342936b) (w 0x24be18a892f0505 0x15ec4dcc5291009 0x236c3e749bb8af2 0x168a4dec34311b7)))) (q (q (q (w 0x129c27849bf87ea 0x41c0808417094f 0x27061c0852c89e3 0x24ba4e1c6550c2d) (w 0x269412e49c5822e 0x191417884c1134b 0x271617189c4938f 0x1d844e4c4e10901)) (q (w 0x17e412f49cb8d92 0x273e08487f2939b 0x2dc08581070fe5 0x175409389ba93a3) (w 0x274e2188211031a 0x1e9a4eac1110fe5 0x23762db83d511ba 0x1da44a849d7862e))) (q (q (w 0x1c7436086c50fc2 0xc5427082830e32 0x42c04387e892a3 0x1bcc3da89d293b3) (w 0x1c9439386c10d86 0x27763e3876493b7 0x278624089df8fc2 0x25442f985f9124a)) (q (w 0xb8c1a4495189c2 0xd1a4f1c1070216 0x1fcc4f2c1110632 0xb444e749e393c6) (w 0x112444986170632 0x1b243b087db0902 0x72c0db89e30e42 0x13842f585e303fa))))) (q (q (q (q (w 0x4bc2bc89b893cf 0x1ed40c685d5024e 0x1c9c36086c30de6 0x1f1c39f49b98e4a) (w 0xf0c4f5c77b13d3 0x26e44f149ed8a02 0x279c40484310422 0x5d4148828d0fea)) (q (w 0x26cc3fc82950566 0x278e0aa862d12a2 0x279e3f087c70e31 0x27624f7c68f0506) (w 0xf0c280804b00a6 0xf0a4ecc73b0eee 0x1dec02986c10e7e 0x46c28089f18fd2))) (q (q (w 0x1fca4f9c1070216 0x2dc4f989f5817a 0x27643648715050e 0x17ac40484e10862) (w 0x1fe40f781e9047e 0xadc158817b0fee 0x278c48187fb0302 0x1fca4f1c1550c7a)) (q (w 0x121c45180b713e6 0x276436487610fb6 0x5b40ba87f50ff2 0x10c427081ef03d2) (w 0xc7c19381ae93ef 0x27e602987e8864f 0x1cec4ec83c30452 0x27f63e286b093f7)))) (q (q (q (w 0xc9c4ffc0010dfe 0x121c34780910176 0x1b243b087db0902 0x6dc00581b913f6) (w 0x94412787f30012 0x13841c882a113e6 0x1754293896a864f 0xefc0fe85a306ce)) (q (w 0x1cec3d789d913f6 0x25ae40584310b8a 0x1a3c05b8309064d 0x1b243b087db090e) (w 0xe440c0817b12d6 0x191421884e10092 0x149c40243279016 0x15e42bd836712d7))) (q (q (w 0x1f3c39f865f077e 0x13044ecc6bf0d82 0x42c28087790ef6 0x2dc18487f3020e) (w 0x1f6c243868f1146 0x191421884e10ec2 0x16c40de821693e7 0x17542e5866100f6)) (q (w 0x1c1c397837d0af6 0x12bc1ea87470d56 0x140427d8011097a 0x1ebc3e683c3077e) (w 0x27cc364873b0eee 0x1ee322843109c2 0x149c29681d10b45 0x72c0e881a8842f))))))) (q (q (q (q (q (q (w 0x195c30b437d8b46 0x5c403d87f893e7 0x202c4fb83270fea 0xf5c23187fb0d32) (w 0x105c4f1864107fa 0x1ff41d9841b0822 0x1242a285430936 0x18742a0862d0722)) (q (w 0x6da03dc4931002 0x19d423d432785fe 0x19d613b82710c2a 0x27de0b889510ff1) (w 0x9824fdc1550722 0x1d8438584810bf2 0x1bbc37886c90d7e 0x53a500c12f031a))) (q (q (w 0x14b42ce8a03804a 0x1fdc50088050a4e 0x1fd41c880a11292 0x28163e386f29403) (w 0x49c2ea818d0f66 0x281e293852d0af2 0x13ec22484ab08f5 0x1b043b0877b0902)) (q (w 0x138437786f30d92 0x4bc33a87f69413 0x281c0c68805024e 0xc9e17b83268ceb) (w 0xe445008a090ce9 0x150c2a0804902aa 0x171419d86a709c2 0x19d63fa821109e6)))) (q (q (q (w 0xc24500c4f10fe5 0x224c05b810b0222 0x1dec24084870a02 0x1b2436087610fb6) (w 0xd9c1df873b0e7e 0x10c403d89fb0cea 0x105c4f1864109e6 0x1ff41d9841b0822)) (q (w 0x1242a285430936 0x18742a0862d0722 0x1ee249880109c2 0xc2418c810b1401) (w 0x121c4458501016e 0x1b043b087db0ef6 0xefc39d873f0d92 0x200427084f30722))) (q (q (w 0x34c08581048ceb 0x12bc22884a109fe 0x1e9c357874907aa 0xc6418b85b70fe6) (w 0x1f84445868b0612 0x191427087710ef6 0x44fe874a81a7 0x114404889fb87aa)) (q (w 0x1204243804d00a2 0x1b0439f87650782 0xe4433a842901a6 0x16da33ac80109c2) (w 0x1914445868b062e 0xa84462810893fb 0xa5c19989f2918b 0x1fe405d87f3118a))))) (q (q (q (q (w 0xa5e05b88890002 0xa5c444c0170321 0xf543a586b30d62 0x121c22484510122) (w 0x1b0437987650902 0x55421483bd01a6 0x34a379c80b09c2 0x441b683c313d2)) (q (w 0x1b243e6865e86db 0xf543ed83e707d2 0x1acc3d3874b13fa 0xa5c35686b10d5e) (w 0x191422484510122 0xf9c27d40919016 0x1b24360877701a6 0x34e27087610eca))) (q (q (w 0x34c2408091090d 0xe4433a86f306da 0x1fd4405880109c2 0x106c1fe83db0ffa) (w 0x27dc02483b3082e 0x202435086950ff6 0x19040aa853300f6 0x106c208841713c6)) (q (w 0x1ff424988010766 0x1242a285430936 0x18742a0862d0722 0x24645484fa80f7) (w 0x140c069c8a70cc5 0xdb64988276852f 0x148233ac389042d 0x92413b46f38bde)))) (q (q (q (w 0x23164e587549153 0xd9c1b7857912d5 0x1d5c3e8873c92d7 0x13cc23e849e9397) (w 0x24e24f1c3b700f6 0x12ec28149398d92 0x5c44da87f893e7 0x8f43fd815513ef)) (q (w 0xefc4b585d49403 0x28043fa896b8422 0x1b0c38a873f0f6a 0x1dec3be86c90d82) (w 0x150c2a083910eee 0x280640484310ff6 0x2014503c59b0a4d 0x14a2504c36706de))) (q (q (w 0x17dc1414a0b8b36 0x283e11f8282941b 0x116c3288a010c2d 0x28242324a018a86) (w 0x1afc3ab8a0107ba 0x12ec08b85030ef2 0x1fec1d685430a82 0x1ffc31688090862)) (q (w 0x18644f1880100f6 0x148a500c6950d32 0x23843474a11825e 0xc6427389189427) (w 0x40c16583369233 0x1af435d42cb820e 0x1af6126809e8d77 0xd9c1b789111009)))))) (q (q (q (q (q (w 0x25ac4fb87f49223 0x1b0c38a873f0f6a 0x1dec3be86c90d82 0x12ec08b85030eee) (w 0x20242188a010bf2 0x186434c86950ff6 0x150c2a081550722 0x26fa361c07b0ffe)) (q (w 0x6a429681cb0bc2 0x178615c81450a52 0x25ae1be82bb0d4d 0x8fc35089b10ff5) (w 0x28408589709363 0xb24353809f06b6 0x94c30b82cd05a2 0x27e0048489091e))) (q (q (w 0x14b40cc8197028e 0x25ac2cf83f5036e 0x6da2cfc04909e6 0x65c0a08147013e) (w 0x26c42cf85290332 0x55427985e10fee 0x1ffc40584b90092 0x42c48a409f8ff2)) (q (w 0x1a9c3e7835b0d7e 0x190c16682c90cbe 0x2424482530c2e 0x5040a38579036e) (w 0x14b42938199032e 0x13cc1b3836f100a 0x65e40584b90092 0x15ec0cd809f1009)))) (q (q (q (w 0x11942f8865f1376 0x1cf435f87570f9e 0xe444048197077e 0x27e3ff880b0972) (w 0x1d5c23285f90505 0x1cf436486bf0e2a 0xc5448883bf0e76 0x1a844d887fb0fee)) (q (w 0x12e40aa8391013e 0x27e3fc87ff1016 0x11940cbc5f50a3d 0x66e35f87570f16) (w 0x20241df857b0e7a 0x1fdc40289b106de 0xe4404f861f0c36 0x1ffc40584b902aa))) (q (q (w 0xbac1a2409f8ff2 0x1abc3d385b703b6 0x137427c83d50e92 0x1f6c391888b0d1a) (w 0x1f343e786c90d7e 0xc5432285790cbe 0x1a8411987fb0bce 0x10c421988090fd2)) (q (w 0x27c21084290846 0x14cc0b8816d0ff2 0x150c2a285410c5a 0x1ffc40584b91002) (w 0x7340db409f80f6 0x9dc13a8333068b 0x6ba2cfc249054a 0xd241878317040e))))) (q (q (q (q (w 0x167c3fb82e50686 0x13e43f980cb0c7a 0x1e9c38089fd09ce 0x1d243a686af0d72) (w 0x11bc22680a107aa 0x12e4316853308ca 0x1c8c35087fb0b8a 0x93c30b46b98fbe)) (q (w 0x6dc22d86550e03 0x149c2c9859507ba 0x1e2e1b3836f100a 0x1afc21484230d71) (w 0x1f4c36087590f9e 0x1a843fd82eb0cc6 0x1e2c1df84b90c8a 0x198c3e786bf0e7a))) (q (q (w 0x18b41c8817b05d6 0xeb42a185410092 0x1ec3ff84b91002 0x1fec4f1809f0fea) (w 0x1b0c40586450d42 0x140c45189d08d73 0x1c5c3bc87df0512 0x1f842db868c8f17)) (q (w 0xa0c27287190d82 0xbac331471993de 0x191425c89118f9e 0x108c26e88dc922b) (w 0x1e2c445868d0852 0xc5448a86bf0fbe 0x7c40f781750ff2 0x1fec32286b903aa)))) (q (q (q (w 0x55429985c50d42 0x1ec3ff880b0972 0xbac1a046b98d86 0x13cc19d86a6922b) (w 0x26c6247810692d7 0x26fe3f288f909f5 0x140a4e8c8a309ce 0x26c4085811b13e2)) (q (w 0x25ac3fd89d10fe6 0x7c40f781750ff2 0x202c25c88010722 0x2024218807b0ffe) (w 0x1b0c04f87f50d72 0x52c402496b93c6 0x14b24ddc9bb0af6 0xd9c1b788050296))) (q (q (w 0x1f3c35f873d077e 0x240db89bb0cbe 0x52e1c88251049e 0x13ec3bc89d90ef5) (w 0xa8419787f309ce 0x1914158848f0296 0x12e427983910d4e 0x5ec40484311016)) (q (w 0x12431686b912d6 0x1ffc40085430a82 0x278c361809f00f6 0x171c345409f8c76) (w 0x1f343f084fb0cbe 0x1d9436486c10eee 0x191425c84810ec2 0x112c34c880b09c2)))))))) (q (q (q (q (q (q (q (w 0x18ee3c087688297 0x45c27f46b98e3a 0x25ae40084e10d87 0x6da4ddc12f0319) (w 0x12ec4b549d9849e 0x12043b086c90eee 0x20240a587fb09c2 0x1ff41d488010896)) (q (w 0xe4403d87ff013e 0x198c19f888a92d7 0x1ddc3e687e109fe 0x1d843b286c90d82) (w 0x191425c833f8902 0x1a543fd880b09c2 0x2004225896b0d42 0xe4404f87fd0752))) (q (q (w 0xcfa04fc07b0ffe 0xcfe25c86450896 0x24424b5c4b90d85 0x13644b587790d7e) (w 0x1fec40584b90c8a 0x1ec3ff86a10d2a 0x191432f4911813e 0x278e18a8a0e92d7)) (q (w 0x1241db848d0765 0x1b0a4f8c09f082e 0x12043b086c90eee 0x1fec225809f09b2) (w 0x1ff41d488010296 0x1ffc488880913e2 0x201204fc39100f6 0x12ec04f414b8a5a)))) (q (q (q (w 0x185a04fc07b0ffe 0x2b423449118ca2 0x178c40449f18976 0x27f63aa89f093ef) (w 0x138424087610d92 0x1ec3ff844b0722 0x26cc4a887fa9403 0x1fdc30f8641056e)) (q (w 0x55431683911402 0x2452500c09f0a82 0x1794404821113b6 0x202248ac7fd0af2) (w 0x1e2c4e984210bd6 0x1f3c35f86f10f62 0x12e432289150cbe 0x1e2e18a87fd0ffe))) (q (q (w 0x19f427384a5139d 0x185c11e826713de 0x84438c42678ca2 0x42c35783470f4e) (w 0xf5439081070e92 0x139c27286c90fe6 0xa0c4f7871509ba 0x8442db4719862a)) (q (w 0x42c35783470f4e 0x1fcc1ea81070e92 0x1a3426e84e709ca 0x1afc3ed87230d1e) (w 0x11943aa87570d92 0xf7c50487190bf2 0x99e18a826707ba 0x11941b3836f0295))))) (q (q (q (q (w 0x1c5413486c90eaa 0x17cc32182830c2e 0x12ec18a82670be2 0x7bc0f4878b1016) (w 0x1fd40bd81d503e2 0xadc15682b90ff6 0x55429987f71366 0x1ffc2a185450092)) (q (w 0xea43fe83ad00f6 0x2004246848f0912 0x150431686411402 0x5544e2414b813e) (w 0x43c3f94267847e 0x1c6608581070d5f 0x1914273832513dd 0x140c48d870a8f17))) (q (q (w 0x2b4178843304be 0x1fcc4d8811b0fd2 0x55440584b90f16 0x49c1304915847e) (w 0x1afc402870b0a5a 0x25c43bc836706de 0x12ec05684330a06 0x1ff4083811b0fd2)) (q (w 0xdbc09785248e17 0x17942bc8591100a 0x202421885009237 0x1b243bb87891236) (w 0x139c19282830e2a 0x1c6448a870b0fe6 0x5ec0f881ef03d2 0x99c3fd89030576)))) (q (q (q (w 0x1240aa827d047e 0xea43fe85430a8a 0x2804400848d091e 0x27c2a0862d0c82) (w 0x99e03d87ff0296 0x84421889b90691 0x197c45385028e17 0xf74328880b0972)) (q (w 0x179421083f10af2 0x202a38cc6430bd6 0x72c33081b70ca6 0x27cc21085e30af2) (w 0x1afc36287cf0efe 0x7f41a487230e52 0x55438588090e32 0x1ffc1d487fd0a8a))) (q (q (w 0xb8c0b887f500f6 0x52c0ba82b10ff6 0xa3430b8643075a 0x18b404f84890c82) (w 0x150c50088010a82 0x1fe415887fb022e 0x1504316864104ce 0x5c43fa414b813e)) (q (w 0x9744d7812f0ff2 0x1f4c360870d02aa 0x17e432282e50cc6 0x1f4c360875908ca) (w 0x99e32282e50cc6 0xd8c083822f00ed 0x228c3f982830612 0x5b43fc848f091a)))))) (q (q (q (q (q (w 0x28443fa890302e2 0x1d643c684650bea 0x1b2436087150fb6 0x1240aa87cd0fa6) (w 0x99c3fd83ad013e 0x20041d487fd06de 0x186c40284b91402 0x1864405861f0fee)) (q (w 0x1de03d87ff0296 0x6dc158832906bd 0x7a4118822b02f6 0x15e42bd88090bca) (w 0x5b6331865f05aa 0x1b042fc875908c9 0x1240b687d300ee 0x191404f85450a82))) (q (q (w 0x1ff41b782670ff6 0x12e450088010752 0x187c3fb861b100a 0x1ffc0a586191016) (w 0x15e44fb407780f6 0x140c32f84210862 0x1afc36087790fa6 0x11ba0b6c7570eb2)) (q (w 0x1dc085816d015a 0x201425c864506de 0x187c30d880b0fee 0xea43fe814b0c32) (w 0x15142a08a011002 0x1de04f807b0ffe 0x1ee27f88fb0685 0x119204fc8f709fd)))) (q (q (q (w 0x112c240414b8bf2 0x8be4de866282db 0x99e12f89010685 0x121a244c0d309fd) (w 0x6740bd45418d72 0x236c330419d83d2 0xa1a2a1c2e50692 0x160c33046c98d72)) (q (w 0x1c663c087428e17 0x64c1e186f78dee 0x11923a1c2110862 0x187c4ba477f86de) (w 0x228e48487d28fb7 0x1d7433185f108d1 0x1c4436086c50fa6 0x1ac4000470d8e1a))) (q (q (w 0x1d6423446b18d66 0x97c3e985f90d82 0x149a359c70d0cc6 0x231423446c18c36) (w 0x10842f147598896 0x17ac1f885a4914f 0x15ec42c45a58bca 0x139c40a48c590aa)) (q (w 0x116c4e1481589c2 0x209c1b7882a91ef 0x246e38187ac922b 0xa824bac3e90cbd) (w 0x26e60ba89b193b2 0x185a4dec24904e5 0x1b1c37c49c3859a 0x1c7e363871e8df3))))) (q (q (q (q (w 0x20942bd86a1105d 0xc2434649c59056 0x274e21883c2939f 0x6ba363c6c70e25) (w 0xab4454471393fe 0x27664f585029153 0x276e2f9870d04bd 0x11a237fc6ff035d)) (q (w 0x147a4fbc65f1146 0x1d2c1ea49ff8bde 0xbce17981b68e97 0xdb630882c906d9) (w 0x1f3c23285f10cc5 0x1ed2500c6bf0eae 0x28263be87b58f6e 0xefa50ac5030baa))) (q (q (w 0xdbc50bc50313d6 0xdbc1df4a198862 0x287625d89709437 0x9d250fc2111375) (w 0x73413a4a21804a 0x1d063db87409447 0x11aa4f9c43113e5 0x17cc4924a259396)) (q (w 0x10c421b87ee944f 0x1afc3ab846e8fdf 0x28ae15689bc9453 0x14a2516c2ad0549) (w 0x12ec27f4a2f8b3a 0x28ce25b84649463 0x1aa635586a90001 0x1c22355c4bb0eb1)))) (q (q (q (w 0x1edc37a4a358d06 0x1da4489868a8deb 0x28de22589c89227 0xcfa51cc6c90909) (w 0x2dc243433f89c2 0x1afc3e789ac9477 0x1f3e4d386bf8e46 0xeca51ec4e1013d)) (q (w 0x74c1804a3f8936 0x16dc187891a9483 0x290e345868f03c6 0x14b2522c23f050d) (w 0x1b143eb4a478712 0x292609781908d8b 0x1402525c5f30cc5 0x185a46fc48711be))) (q (q (w 0x28fa526c45904a2 0x19143324a3f8926 0x1aae05686aa8ccb 0x1bba527c73b1435) (w 0x17aa38ac7150fba 0xc9445f4a518d2a 0x294e02583c2917f 0x16da52ac57b0cbd)) (q (w 0xb7c20181e31236 0x1a2c44581c50b8e 0x1f8432f866309f6 0x1f743e387cd0eee) (w 0x191451b87610eca 0xb3c30b491b8972 0x138448d42cf85a2 0x160c177866085a3))))))) (q (q (q (q (q (q (w 0xa2c35c84849237 0x1ae63eb8a548517 0xc12179c2f905e5 0x6d41824a57839a) (w 0x6cc18343058362 0x130404843038606 0x10c42bd8645060f 0x24f42e64a5989c2)) (q (w 0x16c41018a5b8d16 0x187c156864094bb 0x2986451846494bf 0x1a3a531c7dd0f11) (w 0x1aca532c4ed0632 0x1482533c2f1098e 0x29ae1308a698bee 0x22cc536c8a30cc5))) (q (q (w 0x29be17880ad098e 0x29c619280bd0515 0x14e24c6c98d0b99 0xbca539c4850bea) (w 0x29d61b1835f043e 0x9ca53bc0950169 0x72c33d8611038e 0x29b6536846894f3)) (q (w 0x29f63228a7b898e 0x1a2a53fc06f010d 0x131c2344a818b52 0x26264c4868a9507) (w 0x1902542c7c70fc1 0x18b42ad8a878d3e 0x6c40d983389513 0x155428b854c9517)))) (q (q (q (w 0xc0674a8d8c5a 0x272c1e24a8f800a 0x268e4d1878c9397 0x2a4e2928a918cc2) (w 0x28861248a211455 0x197a54ac0c70011 0x1f844454a978bde 0x11a254cc7650f8e)) (q (w 0x14fa54dc88f11b2 0x24b43ca4a9d8b52 0x144c2bd853b0cc2 0x14fc4768484925b) (w 0x92c0a88272953f 0x1f443cb4aa18366 0x11c02482a29547 0x2a9e0938270954b))) (q (q (w 0x251a554c4190b81 0x26b2555c5b30b6a 0x17d429e4aad898e 0x2ac644d83c0955f) (w 0x1eca559c5170a91 0x1e642e687b38f8e 0xc8c2748946956b 0x10041f28583063a)) (q (w 0x174c2e6868d0d16 0x1f743e387af0fc2 0x57429f87950f32 0x174a3cac5a90c8a) (w 0x2ad429d4ab78f5e 0x16a44964ab58af6 0x2364242492d8c8a 0x2ae622583971166))))) (q (q (q (q (w 0x2ad628985a91569 0x14f2446c4ed1119 0x1da42fb87810f3a 0x2aee2d485388ed3) (w 0x2b417884c708d9 0x2af62f7853888db 0xa2e24287690515 0x1e32333c8a30ccd)) (q (w 0x258c28f47698f8e 0x2afe2bc867a8f1b 0x14e2542ca850f31 0x19144c448f191e2) (w 0xd9411588ce9313 0x1edc3cd4ac186be 0x2a8e55187568f37 0xedc225891508d5))) (q (q (w 0xbc426388ba9587 0x2b162bd86609177 0x5542d383910aa1 0xdbc2bd8a92958f) (w 0x1d6c387846c9527 0x55405b82a288db 0x2b2e3db878e9593 0x9dc13a82c514ad)) (q (w 0x1cfe3d9873e94af 0x14c21a83c50baa 0x233c0f483628f67 0x233a566c2f905e6) (w 0x2b3e1af83650452 0x233c10f806f03f5 0x2b3c17c82f3159a 0x2b36308827483f7)))) (q (q (q (w 0x11ac25580a10cfa 0x2afc2924ad188ca 0x9ec13a81270c22 0xcb411581b6957f) (w 0x2b4e1af83650652 0x2b560aa83910a99 0x1e042fb871104c5 0x11943c7875d1422)) (q (w 0x11b426380ad0f6e 0xa7a236c12f06de 0x2abc242478f82ea 0x2b6619481b695af) (w 0x9c256dc9df111d 0x2a9a56ec01b003a 0x164433d4aa78142 0x21bc1cb885895bf))) (q (q (w 0x148c531876090b3 0x144c1cb836f090a 0x256e0f5895a94c7 0x2f42768adb1119) (w 0x2b6e020854c911b 0x9d413d824b12b5 0x1364083427b86ca 0x2b863ef868c92b7)) (q (w 0x2b8e300861304e5 0x9da572c4350789 0x2573c6010c26 0x14c1e246bb8d76) (w 0xb54184835e95d3 0x2bb611082f295d7 0xbca577c1790545 0x2bc61b28363065a)))))) (q (q (q (q (q (w 0xce2036c06d010d 0x131c3314339858a 0x18a40a6827695e7 0x119407280f095eb) (w 0x1f1c3aa86df08d6 0x120c3b087650fba 0xa7a36fc44b06de 0x7bc151476183e6)) (q (w 0x6dc3b2c249054a 0x14ea57bc6050ca6 0x18d43c74af98a26 0x2bf631a82a495f7) (w 0xa9615287650671 0x9da19cc9450ead 0x28941e047579446 0x554184829c928b))) (q (q (w 0x1cae396872a9447 0x28961cb85130a79 0x120a57fc10d0dbd 0x13b45328b0193be) (w 0x71c11c4b038c8a 0x1d942cf82a4960b 0x2022583c24904ea 0x2a7a584c7e90426)) (q (w 0x29f2585c5a9072e 0x233c1b14b0d8896 0x2bfc4024b0f823e 0x1c00180b495ff) (w 0x2c4e022829e9623 0x1e6258aca850d21 0x10d43f447998f8e 0x164c1bf8526886b)))) (q (q (q (w 0xbf417a81b68f8f 0x2c660e5867a962f 0x2a6a58dc0ad1505 0x19145374a9b8896) (w 0x1d74362866894df 0x1b163228a928cd3 0x21023aec64514c9 0x2bb45694a9385d6)) (q (w 0x8ac1b24af195e2 0x9ec1af4b1d85f2 0xdbc43e427b85f6 0x13b44454b1f90b6) (w 0x840e781509643 0x28ae30f8a2a9647 0x22a2516c6311459 0x18c452f48a98c3e))) (q (q (w 0x263e02c898e94bf 0x282a4ccc2b51331 0x189c4e04a0b8c42 0x28be3108a2e9383) (w 0x291a510c2ad1441 0xbfc53c4a478c4e 0x26e631a89b894f3 0x299a1b6c5ff06d9)) (q (w 0x46c56745ff815a 0x1036275840c94cf 0x1eca33ac6270ce9 0x46c0fd42138426) (w 0x167e3b2859e83f7 0x2b422f0c61f0bc1 0x189455f47b38c4a 0x1ade35b8000957f))))) (q (q (q (q (w 0x2356c6ad0001 0x1b5404940018d6a 0x1ad637d81ae8127 0x79a0d7c6fd035d) (w 0x1d1c1ea41e78e0a 0x1bee3a483d48dab 0xf5237ec74d07a9 0x1d4420743d58e9e)) (q (w 0x1c163b684a0881f 0x12823a3c76f0941 0x1dc425047498ee6 0x1d363c285148943) (w 0x17ea28ac7870a29 0x1f0c2fd474f8f7e 0x17ee3e085fa8ea3 0x103a36ec7dd0db9))) (q (q (w 0x1f74382440f8fba 0x1d1e3e887468e0b 0x79a3a7c7d10e9d 0x1e0437041e78f6e) (w 0x1d263c087488dc3 0x24a369c72d0da5 0x1f2435a40938e5a 0x1b563e486d48d6b)) (q (w 0x6ba356c7cb0d59 0x1f2c37d41af8f96 0x1b963e286e48df7 0x1cc2375c7c50dd5) (w 0x1f1439b472d8f8a 0x1cde3e2874c8e63 0x1b32000c7ab0001 0x1dd436846cd8eea)))) (q (q (q (w 0x1cce3ba87328da3 0x1bf235bc7750d6d 0x187c51046fd8eea 0x1db63128a788e9b) (w 0x24623b7c9b90539 0x15ac2f047718222 0x11b6178846c8bc3 0x9723b9c12f14d5)) (q (w 0x1c4a3bac12f12a6 0x97c09682430482 0x225c3ba478184ca 0x225c290477592ba) (w 0x1da4534825c8f0b 0x19843ec87d30d8e 0xa123c3c12f0af6 0x1532189c313017a))) (q (q (w 0x1ede0b887ab8c6a 0x1f9c3dfc71f0509 0x16840e9867c8f83 0x6fc1f489468f87) (w 0x20b23e2c5210a46 0x1ac23e4c827072e 0x120c24384530732 0x20bc2d4882c8f97)) (q (w 0x1f760a182768fa3 0x19e248cc6250492 0x22b444747c38f86 0x26e6565852092a7) (w 0x1e1c12e85ef0e1e 0x2b62510c57b025e 0xd941af821f0452 0x29ae196836294d3))))))))) (q (q (q (q (q (q (q (q (w 0x29e65348b17043e 0x1e1e3c385f31441 0x92c510c02504e5 0x7ac0db8aa19542) (w 0x9ec1b2835f0eda 0x2b3e397837884f7 0x225c4528a970a41 0x113c22689fa952f)) (q (w 0x2b6621883c495a3 0x148a4ecc9d90789 0x2842fa8271024e 0x1682592c46f08ca) (w 0x225c5924b2783a2 0xfe45934b2991e6 0x19ec33e827307f3 0x1242595c6050c16))) (q (q (w 0x261412f44d989b2 0x25524c2c95d11e6 0x255633f867d0396 0x1c4a359c9db0d65) (w 0x9ea4edc15902be 0x54213dc2fb0c4a 0x9cc13a802503a2 0x2cb633f867d0c22)) (q (w 0x9d2597c1550319 0x6da550c24b1542 0x22210fc229043e 0x14ea044c1950096) (w 0x8a628985a902ba 0xf524bfc4dd12fd 0x172a598c427085e 0x57457c4b338afa)))) (q (q (q (w 0x2cde01380b4966b 0x2ce62e986890a01 0x2ce259dc2110691 0x163a59cc7830f76) (w 0x13fa59ec6fd0f46 0x12b426e897f11c2 0x2d061238284967f 0x32c5a1c32f0541)) (q (w 0x2d1631b82490552 0x26f25a3c4dd09fd 0x224c2344b498552 0x1de43bb88f3116a) (w 0x7b45824b4b89fe 0x2d3e329867c969b 0x19a5a3c4b1168d 0x57429e4b5187ee))) (q (q (w 0xc94273869096a7 0x2aee2898aba96ab 0xa1a5abc5f30505 0xaa41ad4b5982b6) (w 0x2d6e15482a086b7 0x1a3a1adc32f06b5 0x12ec5a5431f863e 0x2d7e2bd851e96bb)) (q (w 0x2a5a5b0c6451589 0x198a54bc57b0972 0x15ec4b54b638c92 0x2a560668a9492d7) (w 0x2d960ec81db0d19 0x1b5636a87a10b19 0x1ad43834b67837e 0xc7414142198432))))) (q (q (q (q (w 0x2da60df858c8e0f 0x9d2383c2450e0d 0xc9a5b5c2490552 0x17dc29e4b6d83e6) (w 0x161c1ba819a96df 0x2d8e16d8b6296e3 0x2be25b9c0390a79 0x2daa0edc1db03ae)) (q (w 0x2dca5b5c62505f6 0x17dc1424b73806e 0x2dde289851e96eb 0x10a45bcc4230e95) (w 0x189417d89bc96f7 0x16644674b7d8552 0x9e4308867c96ff 0x2e0e38187a49703))) (q (q (w 0x2e16187864d0d1d 0x2e025c3c3eb0a3d 0x144c5b94b818c4a 0x2e2e28885209713) (w 0x1a2a5c6c5790cf1 0x2e3e27285010806 0x2e462c481bd0cc1 0x19825c9c30f0685)) (q (w 0x9245ad49ff93fe 0x2e56014800896b7 0xc3616d830d0685 0x6425cbc59902a1) (w 0x18dc5ad4b998026 0x2e76184868e9737 0x16da5cfc1270a49 0x193434647a98f52)))) (q (q (q (w 0x273e2d389ce9743 0x2e8e37e87a30b15 0x2e4a5d2c2e90e25 0x81c4c34b9385b6) (w 0x5d42a44ba783fe 0x27ac1e24ba98b76 0x26b25d5c50113d7 0xbac2444bad85aa)) (q (w 0x2ec63958342975f 0x251a474c8e90685 0x289c1424b85970a 0xd1c39088a1116a) (w 0x268e4d1851e944f 0xf862c383e10cbe 0x2ece11a811b06c1 0x144c59a84070a79))) (q (q (w 0xc8c4c34bb582ba 0x2ee62d3868a976f 0x15342a381f3036d 0x19f42cc860d0ca6) (w 0x194c33d4bbb8cfe 0x26f43a68150977b 0x19ea5dfc2ad0c3e 0x2f060db83270b32)) (q (w 0x139c5e1c6450911 0xa945458bbe978b 0x1c7c3cf42a5945a 0x8ba5e4c283178f) (w 0x1bf2117c4c105d6 0x1d2a5e5c4e509ba 0x11aa5e6c4e509ba 0x24e43774bcf91e6)))))) (q (q (q (q (q (w 0x2f4647d84fe9273 0x7ec53a81f705e5 0x13fa0fdc11b14ce 0x8840db4a758972) (w 0x1cd41d2422b8456 0x27ae4f584fa874b 0x2f4e59482d51401 0x2f5625c857b0335)) (q (w 0x5ea5ebc8970a3d 0x2f662a6854703e6 0x25b2513c315144d 0x11a25edc31909ce) (w 0x2f7e27f8bdd91ea 0x24aa510ca2104e9 0x60c2e6492b8c8a 0x2f863da852115f2))) (q (q (w 0x13fc5f1c8e10d15 0x2f9e32285a917cb 0x9ca3c7c3350f1d 0x182c33d8a21172e) (w 0x10542e04b978c0a 0xefc202850097d3 0x161c28f4beb8846 0xec1d04bed86d6)) (q (w 0x1e444b984648743 0x2fc60b1828697df 0x19825f9c16b053d 0x26c2304bf585ca) (w 0x135c1ec84d297ef 0x436c80c089a7 0x2fe6219850089af 0x214043801900cd)))) (q (q (q (w 0x19e08b8a308033 0x28c60aa80b70539 0x2fee2d486451185 0x296e2d4864514b5) (w 0x26362bd86451319 0x43418c84ed0dbd 0x2ff62c886788dbf 0xbd458b822b14d5)) (q (w 0x1f943484a6b95a6 0x2bbe31a8aee97ff 0x27b256dc03f15b5 0x1a0c24149ed872e) (w 0x300e27f87771803 0x22e626082f11171 0x1240f9854502f9 0x29ae34d8a6a980b))) (q (q (w 0x14e250ac4371429 0x140a2d5c5ab072a 0x25c2603c5d31412 0x2e5c5954c0986de) (w 0x302e1c88546972f 0xdea606cae70a59 0x5421bdc6a90e5e 0x251a397c2770eae)) (q (w 0x1a3c20385b10c9a 0x1a0c45a84810d22 0x304649f853e981f 0x14a2557caaf1109) (w 0x1902609c5950292 0x156c3204c158c5a 0x112426c4c178c5a 0x151c03b85488893))))) (q (q (q (q (w 0x16a431d8bfe89b3 0x138c2804bff910a 0x145c2944c198222 0x30762b286409837) (w 0x307e2aa85170d81 0x7dc3b04c218af2 0x31406480088ec3 0x30960bc8a8c9847)) (q (w 0x9243188b131459 0x307634a8c1c9627 0x1dc43bb85f11801 0x10842f447718a02) (w 0x309e022817c9803 0x190c509ca1309fd 0x155428b84d89853 0x15543204c2b8c5a))) (q (q (w 0x177c1ae4c2d8c5a 0xe4c206840e8bbf 0x103645a86830b5e 0x103e320861d093d) (w 0x121c617c8ed0a71 0x16444668c1c9863 0x144c5af48cd8c36 0x30ce476853c96bf)) (q (w 0x20a600c5a71801 0x30d60fa815115ba 0x259249ec93d0b95 0x29ca61bc51306de) (w 0xf0a539c68312f6 0x2a143464c398e76 0x30f63c6846a9877 0x19ea090c12114f1)))) (q (q (q (w 0x112c5854a79864e 0x31061b7846e987f 0x24da621c5130a41 0x145c30b42b5856a) (w 0x8fc12f49378c36 0x311e18a8284988b 0x14f2624c2e50f0d 0x1192625c71b0f36)) (q (w 0x9345ca4c4d91e6 0x22b2627c27104ea 0x19a628c4e1062a 0x1a644a5406789c2) (w 0x314e4af825e9297 0xb8c4d3c117134d 0x315e1d3854698ab 0x1daa62cc0ad04bd))) (q (q (w 0x1cac1a447bf8f7e 0x3176363879298b7 0x317e3de870904bd 0x1c5a630c2b704e9) (w 0x1b8438e4c638e9e 0x147c44c85ca98cb 0x319e13585289133 0x26d2630c61f18c1)) (q (w 0x2542634c79f0e3e 0x1384493495182ba 0x31b6171825e98d7 0xa125fec62117f9) (w 0x2ef2632c0f118ca 0x145c2964bbd8b22 0x2b7e3108ade98df 0x99a638cc5308d5))))))) (q (q (q (q (q (q (w 0xba43854c7385c6 0x311e11f8c468e17 0x1f0a63ac1d30b45 0x19142ff47c38992) (w 0x31de10885d28bff 0xe2c339802704e1 0x124c29685291416 0x31e630c82b9028a)) (q (w 0x9d263dc8e30d21 0x190231cc60b0c72 0xd0a63ec61f056e 0x5cc0d24c7f822e) (w 0xb8c08b89b69903 0x307630d8c1c936f 0x692641c1550325 0x12ac5c64c8582e2))) (q (q (w 0x9643a74b8d8a3e 0x186434a8640990f 0x322e0508a1c9913 0x3222646c1710545) (w 0x18a413b4c8f8ab6 0x73c0a74c918492 0x36e06d82d29927 0x324264ac2ab04e9)) (q (w 0x14b264bc2ab028a 0x1740d2447988f2 0x22bc143405d8ac6 0x26bc27b89ee9933) (w 0x13de18a8645125e 0x9ca4d7c1ed0b81 0x24d264dc1450496 0x18d414f49358436)))) (q (q (q (w 0x327e0c283c0993b 0x1c02650ca25072e 0xc8c4a347018c6a 0xa40a74ca3863a) (w 0x14a436081cd194b 0x250c33c860d194f 0x1eda654c6950b22 0x19145f24cab8a2e)) (q (w 0x2bc35d4cad8972 0x12e45004caf814e 0x74c16281b69963 0x67a659c67d0cf2) (w 0x26aa012c0250036 0x198a4d5c64505e2 0x15646554cb585de 0x32de1ff83a29957))) (q (q (w 0x32e618a84e11335 0x121a531c44b14c5 0x32ee1cb8a2511da 0x223c341877700cd) (w 0x13045d74cbd89c2 0x32fe2738cba975f 0x2fca012c1c90049 0x2cc3ee4cc1865a)) (q (w 0xdbc2914cc38c56 0x50c00d81a4998b 0x2ace0ba8ab2998f 0x332625d810f1695) (w 0x120a486c90d0905 0x52451746c98d92 0x333620f85c09997 0x14ea0f6c1ed1551))))) (q (q (q (q (w 0x279c3464b15962a 0x33461fa838a999f 0x25ec29d4cd3803e 0x19142708a8099ab) (w 0x1914270868a99af 0x336e260850299b3 0x152466ec4190765 0x189c1c0847a99bf)) (q (w 0x3386127829e8c4f 0x19143de87cd1589 0x3396363825c99c7 0x13ea673c2d512f1) (w 0xe5c3554ce989c2 0x33b623a8c1e99d7 0x2722677c60f08f5 0x33c65c783ff0be2))) (q (q (w 0x992559c6351565 0x10542e14cf385c6 0xe2a67ac5e50bda 0x39c27f4cf78052) (w 0x2a1454040ed81da 0x2c4e1568b1299f3 0x136248cc2ab1231 0x18d43c744d98c5a)) (q (w 0x2ef63108bbc8f1f 0x233249bc62d126d 0x187c4a548cd8d2a 0x326e3148c9a9297) (w 0x2dc231cc5fd0c71 0xaa45784b718986 0x2cae2fe8b2a95e3 0xf82117c117045d)))) (q (q (q (w 0x17f45cb43e187c6 0x2cb63128b2c972f 0x4825edc11117b5 0x186c65441218d3a) (w 0x2f063128bc09953 0x31e2206c4eb0819 0x13843b84c798ad6 0xa9615682a48ee3)) (q (w 0x152e2a586070a9d 0x10322a7c5651951 0x18c4152440d884a 0x12b425b83d4854b) (w 0x33ee2898a109953 0x1c4a4fcc9f90ff9 0x76415f808b16e6 0xa1c0c6826104ba))) (q (q (w 0x1c7c37c86c7141e 0x97267ec15d047e 0x1b1c67e818d037a 0x6f60ae823f0df2) (w 0x76c0f189390319 0x1ada0edcb3502ba 0xa1c00a8b730116 0x225c45082610a46)) (q (w 0x8fc37886ef12ba 0x24e60ae812f0a26 0x8fc36389070379 0x191c2278750837b) (w 0x17245b486b706f2 0x1f1400883b907d2 0x6f43c985230a42 0x24e40c8818d005e)))))) (q (q (q (q (q (w 0x261c35a87330f42 0x144c0ae853d176a 0x2cd4097823f03b6 0x193c22a875083b7) (w 0xde4568875088ab 0x1d2c36a872d0c92 0x1134567437987d2 0x193c22a87510d52)) (q (w 0x17240df81db06f2 0x148c29083b907d2 0x2cd45da81bd0f26 0x14f40c8802f031a) (w 0x1cda0dec51302ba 0x78c15f86ff1556 0x197c445868b038a 0x22943a787470fca))) (q (q (w 0x23444787630c76 0x23622582470172 0x222c0e282bf176d 0x18ec45287e50cbe) (w 0x71437f43798ec6 0xc8c3de87cd0cbe 0x1d2222ac27f057e 0x1a3c3f283d501c6)) (q (w 0xe4c1cb851508aa 0x1adc35d83790902 0x128222ac0bf0d62 0x162c2d786fd01c6) (w 0xafc19186b50f42 0x197c445868b038a 0x27741bc88a50fca 0x115444787630c76)))) (q (q (q (w 0xdc41b7844b011a 0x14543de408d86d2 0x2e413f86bb01c7 0x120c4458399072e) (w 0xde634188b50902 0x1d54331808d08d1 0xdbc1b883790f9a 0x15ec2db408d8896)) (q (w 0x17ec38187ad0a2a 0x9fc15f8323038a 0x197c3318393072e 0x1204241888b0d16) (w 0x25cc34188b50fae 0x112c04684650eaa 0xafe09a8260811b 0x19021bcc9cb08c9))) (q (q (w 0x99222ac6310566 0xb5423485fb92be 0x1ad633c867b0956 0x322236ac5b909b1) (w 0x2a8c512472d8ae2 0x2b2c65085228e67 0x1d543ad897b0e82 0x1cde289844b0efe)) (q (w 0x32623a4c3f50cfd 0x33da3a8c8a10d06 0x1f1629487a187e6 0x241e2c888cd0a4e) (w 0x148a49cc57108a9 0x29b24afc26118ba 0x14ea4e5c5f30bf2 0xe5c29c4a0d941a))))) (q (q (q (q (w 0x19fa567c51314db 0x12125b4c59905fe 0x15f428f4bb5872e 0x11ea5dbc5f506d6) (w 0xa1a62ec949078e 0x119264cc0b9048e 0x229447984c312ea 0x198c00a8ba499fb)) (q (w 0x2294479846908ca 0x43c08a87ea974b 0x8fc17284f68fd7 0x75c0f085d289ef) (w 0x340644b877299ff 0x172c2e981bf1679 0x238e4718a809a07 0x30a64ac2491929))) (q (q (w 0x34161428283006e 0x14841f4857f128d 0x2f41444d078a46 0x13a43454d09864a) (w 0x1ce41d14d0b8c96 0x13a427589469a1b 0x1f6439583409a1f 0x14041f184fe9a23)) (q (w 0x345621189469a27 0x21e268bc4931001 0x147a68cc5610ad6 0x1a5449c4d1b86d6) (w 0x260c08882669a3b 0x59a133c31909ce 0x1aea68fc6b70dda 0x28c07880f30062)))) (q (q (q (w 0x100c1ea80a901ca 0x1b7427f85011a26 0xd0c39488f90e42 0x139c4bf86910222) (w 0x3222018c2670632 0x3963fc880b0c62 0x21fa078cd170ffd 0x15c42b0857510b2)) (q (w 0x99e37182a281e7 0x145c0b885590a91 0x170e2e185e68dbb 0xc42f3cbb10fcd) (w 0x2c52018c1110632 0x1b2a58ac5130b52 0x1adc3734bb18d52 0x186c49c41398272))) (q (q (w 0x3486420887d1106 0x59637f86eb02c9 0x1a42375c6191a39 0x10c42e94d1d89d6) (w 0x349607386629a47 0x23cc4528d2788d2 0x19146568cd90fbe 0x27ea694c4e10896)) (q (w 0xdd4045803907fe 0x120444784fb002a 0x277447c846908ca 0x1f7c3f087e511e6) (w 0x2e9a1ffc4e10896 0xc2e1a183490616 0x9cc56e824d0011 0x1fd448e890e95bb)))))))) (q (q (q (q (q (q (q (w 0x333c507490f8676 0x24760b085b50646 0x13421f9c3f30e91 0x1d2633d867f0ca2) (w 0x8fc5d3c12f04c1 0x1fec15889030ff2 0x69c00e81a0999f 0x264630889909a57)) (q (w 0x10d640484350ff9 0x97412f80130271 0x6c40da83008273 0x34be15589bc9a5b) (w 0x18cc0b983b10a99 0x137c26d874a82e7 0x18ce1718c5889b7 0x323262cc36913f5))) (q (q (w 0xaac6614c8d8c6a 0x34c60aa85489987 0x34ce1e286f70329 0xeca69ac6350db9) (w 0x138404640418082 0x574507408d8c8a 0x34e632288aa9a6f 0x16a44c64d3b916a)) (q (w 0x14ac1b3846e9a7b 0x35062c189469a7f 0x76a6a1c5f714d9 0x34dc12e831d038a) (w 0x25ec450895d047e 0x1bc444b85210dde 0xa820edc513025e 0x1cda613c29f184e)))) (q (q (q (w 0x76c0c6473786de 0x343635d8d0c9a8b 0x28ee15383911475 0x32962948ca50a4d) (w 0x1a026a3c0b90905 0x110c2f14d4989a2 0x2f40888a269a97 0x25c0044a2789c2)) (q (w 0x13143a54097804e 0x26d26a6c6b1096a 0x6144da4d4f8bf2 0x125424e83b29aa3) (w 0x3556124829e9aa7 0x355e16b82e10e05 0x1a0c45a88931109 0xd026adc7211ab3))) (q (q (w 0x180c14f49019202 0x5740978d449abb 0x357e1b78cfa9a8b 0x15a557c397155d) (w 0x2fc56b40579762 0x2dbc1414ad7873e 0x2ec638f897b16df 0x1242672cce50fcd)) (q (w 0x9ca4c0c0cb1302 0x2aba6b0c5fd0c16 0x29b2557c68312f6 0x238c3bb85ef12f6) (w 0x13842d484310a02 0xa1404581389ac7 0x58c11f8d3704be 0xb944f1870b158a))))) (q (q (q (q (w 0x1f9c363871f0c8a 0xc5469c87df114a 0x35962578aaa8e17 0x1e6462181830a75) (w 0x1da45f04183912e 0x1f343e987d512f6 0xe5c55d4be18a26 0x22142fa8a6c9acf)) (q (w 0x1f844ee87991ad3 0x33a26b5c4e119b2 0xcf44554d6d8862 0x1ebc3f18ac50b9a) (w 0x1e5c4bd879b114a 0x35be32285a90af6 0x348a5e8cbd10691 0x15f44a3473f8e7e))) (q (q (w 0x22bc3e04d718afe 0x228e451877e8f83 0x27845404d738cbe 0x35d66b78aba93c3) (w 0x1f842fa879914d9 0xe5c2d48a8113c2 0x35e6097825c9aef 0xd026bdcd111589)) (q (w 0x11aa6becd391252 0x22944d54d7f86de 0x13942d9868a9b03 0x114427484809b07) (w 0x276c29e4d85872e 0x4ac10381949b0f 0x4c41bb85229b13 0x363647c89569b17)))) (q (q (q (w 0xa7a6c7c30f1741 0x114c3584d9182aa 0x192416f86609b27 0x365e2d886fe9b2b) (w 0x172a6ccc6451501 0xdac1df4d9b87d6 0x367e25b85029b3b 0x10062008405077d)) (q (w 0x368618b830f130d 0x14fa6d1c44b19f9 0x17bc29d4da582aa 0x36a62d48a811b4f) (w 0x1ac26d5c15d155d 0x58c56b4dad817e 0x7740f1853a95af 0x36c600f838a9b5f))) (q (q (w 0x2ca2361c4ab0d85 0xdbc4774db386de 0x140a6dac77f11df 0x2bc3584db78956) (w 0x4ae09589869b73 0x2bca6ddc0e70681 0x2fc35d4af385d6 0xdd45c384649b7b)) (q (w 0x12042038904970f 0x32dc2404dbf89d6 0x370e2c486609b83 0x6440ca81d702d1) (w 0x371e01d81909b8b 0x340a324c6490cc1 0xc543464dc98b52 0x441dc837a9b97)))))) (q (q (q (q (q (w 0x33ce0978cf28773 0xdea6e1c2e91b85 0xee41cb815d1112 0xdc41c989fa8773) (w 0xbec34e83649113 0xb0e16187bc8d3b 0x288e6d48a2312b1 0xa826e6c1790a99)) (q (w 0x2e763028643173a 0x373e194832d036d 0x15e45cf4dd18542 0x35325cfc67f1702) (w 0x345cc4dd38156 0x3400981949733 0x37163748dc48027 0x1fe26eac36907a9))) (q (q (w 0x80437f4dd796d6 0x4a417082648403 0xc7e326831e9bb3 0x101c6edc64b07a9) (w 0x6526eec6910d1e 0x4a42984ddf837e 0x1bfa6f0c12f047e 0x1d2a6f1c20b0406)) (q (w 0x8026f2c4c30966 0x15c0c842018412 0x1ac437f820103ae 0x1ef2104c9db031a) (w 0xdea327c6ff0c9e 0x276e234846b07ce 0x22226eacdd508c9 0x371a444c3690732)))) (q (q (q (w 0xac0c84dc7805e 0x371e6e38485006e 0x992010c0211925 0x14fa649c12905da) (w 0x379e0ae8d370d12 0xa140ae868701c5 0x1341e040e3850e 0x57429f46878732)) (q (w 0x37ae0528dd29bd3 0x2d026f6c5530a4d 0x16740a74b418172 0x37b628b8dec9bdf) (w 0x15c0c387070401 0x91416140578d62 0x4ee0e1813a830f 0x1fca100c08b09ad))) (q (q (w 0x1752161c803023e 0x375c40547078422 0x4aa6ebc7fb0fee 0x3540494df18d6e) (w 0x37d61c884849be7 0x2ed26fbc8f30efd 0x16542944df991b2 0xf0a6fdc5670282)) (q (w 0x47c1af4dfd8056 0x24ce2fe89329bff 0x3032700c5f304b9 0x1564637456d8ada) (w 0x4e40dd8340981b 0xb844c3413984ba 0x380433141bb85ae 0x380e1cc84849c03))))) (q (q (q (q (w 0x294a702c5130a45 0x2b43fb4a538842 0x10ec1d388949c0f 0x10ee05f8e02874f) (w 0x149244acaa3159d 0x5146064e038af6 0x89c0db4e098c52 0x47c408421d843a)) (q (w 0x18a40a28d2e9023 0xcd419981b69a5f 0x382e0e6867e8667 0x1d1a2b6c1450ad9) (w 0x90c6f946478c8e 0xb84099825c8e8f 0x38361248c8c9be7 0x158c64686130f6d))) (q (q (w 0x25641408da89c1f 0x384e0b88c9c9c23 0x2532408c8111071 0x2b3631282fb159a) (w 0x25a6193833312d1 0x375210ec21d034d 0x2ac0528deb0d76 0xbd449a8b0e9bab)) (q (w 0x7840b34e1585fa 0x31661b88c589c2f 0x32543ab8c2312d1 0x2248cc6251232) (w 0x24644054969818a 0x2e1a48cc7f30492 0x386644b88f30a26 0x1b72637c14518dd)))) (q (q (q (w 0x1b7631a8cab1552 0x32341e4824f0439 0x8762b981711c1e 0xd022b9c1c304b9) (w 0x16c42e64e0f96ca 0x387612b8e069c37 0x1a4270fc6c70c65 0x199a70bca0f1c2e)) (q (w 0x199e58d84c705e2 0x38865da88ed1449 0x337e2b08cdf0a99 0x2072711caa90a91) (w 0x298c362881b1512 0x206416a80b71026 0x9d4583849d024e 0x187c4548249192e))) (q (q (w 0x308a407c80f0c62 0x187c454859f0286 0xcec4078e070c62 0x138440180a109da) (w 0x28448c8e06901f 0x2ed2407c4ed101e 0x28242e9481991da 0x207616a8aac9037)) (q (w 0x2ab630f824904ea 0x21f643e8b1f0a45 0x185c5fb83d90f85 0x1a5c52f85610a32) (w 0x190c2f7887d0dd6 0x187c318824908c6 0x1f0c53289188f87 0x325c23e849d155a))))))) (q (q (q (q (q (q (w 0x1f9445288a9024e 0x223c3b188970c76 0x18c430f8b07016e 0x200a3e1c33b0142) (w 0x1a0c3bb87c300ce 0x187c58380b7111e 0x203c19d80a10c62 0x203e0fb8aa88f87)) (q (w 0x223e1c7c31c0d 0x21f628c86170136 0x50c3f98c230b3d 0x13b4318861f1152) (w 0x374458349198142 0x375a556c2490eae 0x223c3b188a5103a 0x187c13a8aad016e))) (q (q (w 0x9f412489190c62 0xbca40ece070142 0x1f0c40e49199982 0x19c25d8bdc8f87) (w 0xbac53d481d8896 0x2c0c3f94a7b8c8a 0x16bc6834b038896 0x1a442f7864b0b62)) (q (w 0x225c3f28a65063e 0x202444787630c76 0x20143f986eb09da 0xc241998b031016) (w 0x9243ab8c97016e 0x2c7e45481270c3e 0x5ac0b8836d10f9 0x50c58f8b13053e)))) (q (q (q (w 0x92464b88a904ea 0xcca1b6c61f0c62 0x29ea012c29b004a 0x1a7c690429b8896) (w 0x216c7108c3f1106 0x220440e8877093a 0x5ac0b883270536 0x2a3c012829f02aa)) (q (w 0xdb404a80b50e9a 0x9f4225847d08c6 0x2dc31882490f86 0xdb634f8938804b) (w 0x16a469c8a850a7d 0x21f662c846a90ef 0x185a441c29b1015 0x4f428c809915ee))) (q (q (w 0x1d345158d2f016a 0x1d945568883064e 0x1f0c23180251c1a 0x9630f86310492) (w 0x220e13a832714ad 0x1d5c1798dcf17e5 0x187c318824918c2 0x246612489189273)) (q (w 0x25448c874d0169 0x18c423187fb1272 0xc9c53e88509273 0x6da428c44b05aa) (w 0x4f428c80991386 0x1d345158d2f0012 0x383430f888310a2 0xa8c0b78765145a))))) (q (q (q (q (w 0x28aa0b7c2490c62 0x5bc48c8dd1027a 0x92401286311272 0x1040d340258f86) (w 0x10640db8227043a 0x1b8c3db81f71552 0x93c309829d0ac2 0x21f20b7c6310546)) (q (w 0x2a8c55d421d91e6 0x1f244158ac30a33 0x209c2b0856b105a 0xdb424e8455105e) (w 0x20a44a088310d2e 0x1f0c225881d14f6 0x273c2f247c9804a 0xb54118857106ba))) (q (q (w 0x27142bd8663105e 0x27dc45a87d70af2 0x2a0c322875512e6 0x186c4a0882b098e) (w 0x15ec4154851904a 0xdb422a882f0ad6 0x1a8422a436d8d46 0x33646cc80f30fa2)) (q (w 0xdb441484e10eb2 0x19143aa89f7116a 0x112c23e84c71506 0x225423540f3905a) (w 0x15d44158915104e 0x1bac22a87d10ad6 0x20b407988310d32 0x12ec54d40f38896)))) (q (q (q (w 0x1a8c41484e106db 0x5c40b78455016e 0x11f442880f30ac2 0x943e488250896) (w 0x158460a40258f86 0x96159802481e7 0x26b23e1c8c11589 0xbac3e4c4c71146)) (q (w 0x1d8c4528d248fa3 0x12e454d888f1806 0x2096322844b09c2 0x37d2413c5bb0a91) (w 0x13cc46b48298d06 0x20b62de85e89057 0x20be3bf8431122d 0x23cc44b8b871bb9))) (q (q (w 0x2ac3bc85ef0d76 0x13841ff8a3d0d1e 0xc5440e8067167e 0x19e08b84bb0896) (w 0x20c665e80b9017e 0x21462708c51111d 0x21f62258df90efd 0x2cda44ac4e91ba9)) (q (w 0x2b8c139852f049a 0x198c2bc82d504e2 0x1914314846313ee 0x230654189730fae) (w 0x14a248ac5a91579 0x6da48bc5910ace 0x158c6404919945e 0x326c57189189273)))))) (q (q (q (q (q (w 0x6940d481e9064e 0x228e45186629233 0x1362046c4b90119 0x2b5c35d49418b76) (w 0x1f32443c88707aa 0x334429449c39a76 0x12ec08b882e938b 0x146628c846a905f)) (q (w 0x1eca4e7c72b0f75 0x35324b1cabf12c6 0xf043bf8401001a 0x1a0c38c897302da) (w 0x2e405f87890f22 0xe5c61b8a630a46 0x10061b7844b0a26 0x152252bcbef0a45))) (q (q (w 0x1dfa531c68d0b4e 0x23d46b64a8591ea 0x24660a289189547 0x1e5c3a786451015) (w 0x2af628988091576 0xe5c42c8ce310b5 0x8f44038513157a 0x11f4138827705aa)) (q (w 0x25ec55d880890b3 0xdbc1cb846b0eaa 0x201c3fe8abd8896 0x1a7c42c8abf8142) (w 0x2162561c61f0896 0x1f6c2b88abf0896 0x2166402861f1586 0x210441a87d11065)))) (q (q (q (w 0x187c2b08c150d46 0x210626388a28fa3 0x202c3e4c44b0f91 0x2afe13882d50ffa) (w 0x3c2d38c0b0781 0x144465181370d1a 0x130c25986e50382 0x29546f28ac50a3e)) (q (w 0xdbc322857b1c06 0x1f5c404840d1016 0x25cc45a87411596 0xdbc23587550eb6) (w 0x4de2b081810896 0x4dc42d8a7b1085 0x112c3e88abf0142 0x30543518a89004a))) (q (q (w 0x201442c861f0ac2 0x7062b88a86826f 0xb5426386691505 0x1b964768ace8cd3) (w 0x127a3e8c08d1015 0x4de23e8463026e 0x2b3c1df85a7114d 0xb543e44859872e)) (q (w 0x28414d47c99016 0x8c417c8b0e914f 0x223440988a71086 0x1a7c3e4883510b6) (w 0x187c30582771ac2 0x15ec55e887e8f93 0x1f5c3ad8acb13fe 0x112c1b7846b12e6))))) (q (q (q (q (w 0x20d455e8880906b 0x216c4628668906b 0x9422587c9106a 0x2846b082d50c5a) (w 0x187c09b860b04ee 0x11f42318805093e 0x19a62008806826f 0x22d43d88b651c35)) (q (w 0x130c2598c0f1a1e 0xb6c1748789112e 0x1b147018891062a 0x112c40487fb0af6) (w 0x3054351864506de 0x202c30f86690ac2 0x4dc09380250ff2 0x187c0e088050ffa))) (q (q (w 0x49c33487f88d8b 0x4dc01287fd0c5a 0x11f424f88050d8a 0x3cc403413788c6) (w 0x374a334c61f0d2e 0x1f8c3bf843b1a3a 0x1e743cd88f30c76 0xc542d48abb0f2e)) (q (w 0x202405283970896 0xbec30587fb0e5a 0x112c050896304ee 0x19a430f869706de) (w 0x1adc3d1858c8d8b 0x2e400783e50b8e 0x2ed456783c1077e 0x1a0c4bd87410876)))) (q (q (q (w 0x30f43aa875b0386 0x100409386c508d6 0x144c1b786590896 0x1fe424f8669072e) (w 0x4dc012847d08c6 0x14a209bc8050ffa 0x31bc07985e119a6 0x5142b5861f0a2e)) (q (w 0xfd40e085a28387 0x14b4294860b03a6 0x187c573827704e2 0x3342200c1450ad6) (w 0x16362968529004e 0xc543cd87e31a71 0x20242d487fb14da 0x1ff43fc880b100e))) (q (q (w 0x14440e087db0d46 0x187c200858d0c0e 0x118c0e181450ad6 0x182c2c682768383) (w 0x1a5c0e041c38c0e 0x5140e187db093e 0x11f423181370ad6 0xa2a09bc61f004a)) (q (w 0x4da0e0c39f02c6 0xddc5e9428b893a 0x249c20387df1a1a 0xcfe27084b9067e) (w 0x22d43de827f1115 0x1a844048a550f9a 0x1364288833f0ff6 0x187c225880701e6)))))))))) (q (q (q (w 0x2fc05c864509c2 0x9fe25c8d290b4e 0x1f7c4528b631749 0x266219fc645124e) (w 0x8c42d285eb079e 0x202419f87fb0d42 0x169c13f85b50b52 0x138469480b9017e)) (q (w 0x15d41db844b104a 0x201401287f9026e 0xa2c401880b0972 0xcfe02c893884ff) (w 0x45c03380bf1805 0x138422584bb014a 0x1006418880480cf 0x12ac184810b1695))) (q (w 0x19f4050890f056a 0x31f430289331656 0x10043fd82fb0d32 0x15d430f818109c2) (w 0x943fc880304fe 0x13fc28b026e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(9,1333091880732368901),(12,62871669684270893737582734),(16,98967322140813),(18,824251646380515380),(24,436884902009806879),(32,963883583378350217),(43,6287725257122212911461088991690756),(46,69822882502617717389164677),(51,30528956005479587502284821),(54,62870636594538024132477063),(59,127006949040225),(61,29319919527907518889558048),(68,6004108278935876837928930164154404),(70,4612122915425703501879),(72,37783433354953239219109968),(73,130869245464505973024653331),(75,108312298430598),(79,29319919527919614859722784),(105,1589839396126556220),(109,75564874335441879278280851),(113,68629671273067622827868845546506887190),(114,1085495065894158390),(118,1585320401457094677),(120,704596),(121,1153055660529090729),(144,9335065917328413089937),(149,14905424107008606674981),(155,60453080197795030976077876),(156,435612606965040863805064487948814198652934),(157,10773389486384832880644),(165,1531274456545656883),(178,17531416839961858464342022),(182,1540282755446382662),(183,69823362117971330620244118),(185,8560329705974398263431),(193,8539926918379562255679575762018345),(195,15237452002731642806327),(203,1603340847750471748),(205,15385071001765033975876),(206,833265998501306502),(215,216057927548972),(221,1819489987679658030),(222,59488956659663841706005026728650768388),(224,31133049957874784706674695),(225,5010359356967280961596457462702244),(237,10957829906074121445417),(243,128452426897000134244352014),(246,131957435982001),(253,9445602261634590695569),(256,1992383480595245744132),(260,49183525110511960124471845369342377988),(265,4169450589554852831249),(267,623995533130310267332200071364),(268,33852284393686771224117264),(270,8457987659622517219395348409237510),(271,106115355779217),(276,13208377720165559099433),(277,132504104681649),(279,563017030140698686),(307,609138438975003848568770707606),(312,846777897163456660),(317,633901773084789919550507647136),(319,68915560935097435199021108),(331,37783433305410893599178784),(333,562997787881906196),(334,855785096552431766),(338,68915856092016416312770710),(351,11363649242107861958661),(353,106113677393950),(357,549703412597448901392638066830),(359,9076897086833086128283),(360,37782695435645196773670965),(377,106115557138606),(385,138551351550132),(386,138551351550127),(387,4612235516962065334352),(389,122113313990051685577596960),(390,11806479192865621934111),(393,11437373174605322534943),(399,210013029621791),(403,139100905971886),(409,105015642783903),(412,3023189),(415,8523301086745326813319),(418,103916332499109),(429,58337607596435821894566047),(438,3579091736499086082068),(444,27808430166968156451012616),(445,30225949719762040749342724),(446,623994324093810174514053849224),(464,12027664488512367419431),(466,14462706768234515324934),(467,69823103940122639177228424),(476,402911438273293256436712191392706933702662),(490,224306412503116),(496,4612235513113841639501),(505,1153060606586691772),(508,1080994217999442085),(511,115758373907303380237869141),(518,1860048774350102601),(519,77380329298378805495791800),(538,131954818285649),(541,12617964804669790674951),(548,9076766467046702309459),(554,1153055660596191401),(563,28413151353713249686683668),(566,37782658488111104241606697),(572,73753035317191154666340501),(580,37783433305411993916112928),(592,126941712488478997090025498),(595,1008928926440472731),(617,138553499295956),(619,1992383480595044417540),(620,1071984270166999137),(621,1783478785128718412),(632,554661822473859659052858130574),(635,4612122903329062166566),(650,224307217989731),(652,279805582444976172770781593620),(661,1062977070777794724),(664,51509613221243524374061317447175159812),(672,1400671166997774358),(673,37783433354935644281241632),(677,1071984270166769830),(679,9335137994716076212392),(694,604183957590912435996446761108),(697,11363685274753373192237),(710,604184865318429938479321612437),(719,609140250592629665003423842452),(722,633901471333153050184327233708),(725,13208377720165357969481),(737,596758434119235748101247860910),(751,633898146639552617923256746168),(752,77682782100701645718757512),(755,1724914395572043808),(765,1535760461839237140),(767,8389304373),(787,8449599694789079015572),(793,1387155418836803634),(796,135802303979668),(797,3514711),(803,126035128804232467466305562),(804,1711436585125773371),(807,1022658159721837666451467911212),(818,1711436585126035516),(819,4612235516961259929653),(826,623994323909329235074650570885),(831,1153060608667254972),(833,3383639),(835,12101455965657785245703),(846,76472859994754359898800288),(852,213856219611140),(853,436896998315573301),(854,216055242866692),(855,10603995169),(856,218254266122244),(857,4612100396326377136148),(858,42540427933790804630471768255534235668),(859,222652312633348),(860,15790975944126590918748),(861,224851335888900),(862,7748447747163028619411),(863,176480005619772),(864,1062977070778040516),(865,1585388571379613761),(867,3547445),(868,28412966863738020437475350),(870,3318025),(872,3318031),(873,3547409),(874,8892375605650315141217),(877,3350807),(878,8855477612800871088297),(879,30528587061584316986548246),(880,3514655),(881,1071984270166614182),(882,12654961887155390701641),(885,139104395649193),(889,1603349094557589540),(890,3481897),(891,2695465),(892,3547433),(893,216060075294796),(894,222657145061452),(895,217707194990636),(896,75566866777478066511241399),(897,224854020571180),(898,124826092304153396034289690),(899,13577312604387119996969),(901,4612194981814492127285),(902,11400650838089163833364),(905,2140029502323630850052),(906,2548009),(908,3514697),(911,3547447),(917,3547457),(918,1139545961829695657),(919,604183654732200676539210301572),(920,3252551),(921,12581143384562709635110),(923,31133566511758590756855849),(927,12138466567738427514928),(928,3481929),(929,279803768023161519357078847496),(931,130869245478019520685834259),(932,633901773675279406685503455420),(933,217709342736460),(934,103366375415941),(935,1878068121400131634),(936,15237433991081509568534),(939,9002839869819446468756),(940,3579082729299831734292),(942,1720443782971269151),(944,9076874545743393079471),(946,9076626847213997645974),(948,3449189),(950,9445872477612233072813),(951,8523251547150365327510),(952,29319661219447289413885974),(953,107605761626495690282967060),(954,15385039458423552778281),(959,12544240884268099321929),(960,762589200042650530363560067078),(962,1878060425020194852),(963,4612194980714644938793),(965,4612122897831168360479),(966,1535786853340037188),(967,8523224525002509770911),(970,309519165776170312837313724457),(972,3449191),(973,3481959),(976,995412079304810661),(980,14610325770565971460142),(981,8560329705973257527462),(985,6896653167013176954001666823831620),(986,3481969),(987,8560329705973257527465),(990,1860053722890649650),(991,1544768760739938326),(992,115767265224433358701256726),(993,13614260143428863828028),(994,4949492321115697447302158857339077),(995,73753367372096930460573897),(997,119998505593084561550655492),(999,4612100385331260874784),(1000,9297595910147929612343),(1005,1153056760107802793),(1006,73751264213560905203613829),(1013,86871083065377),(1015,900799097895395409),(1031,131957435982015),(1032,7121262956101197283358),(1034,117658348167263),(1036,13245226163519336554518),(1037,1589832798251384880),(1038,436896998315532308),(1043,74357830281905344559308966),(1044,1860096053350121494),(1045,1843272),(1046,77380144848943670346776751),(1047,34155881083312062117519425),(1056,37783433323421443952287804),(1060,141304223498304),(1064,3579060210200840953878),(1068,487338852971504678199287786194376615075908),(1083,4612194981814827728934),(1086,31133566511758590756855830),(1089,604172774658092074357392523412),(1090,12618036868861838114889),(1091,487341176016932061580903537168952846336004),(1092,27204041057644087159070738),(1093,210015110283326),(1094,562997787881824287),(1095,1540282755446382614),(1097,210013029818430),(1098,6896254500146305058843066741465094),(1099,3416421),(1100,34156213174253781957345348),(1101,2810185),(1102,31133308234815862963617800),(1103,31133308234815862091358230),(1104,3383607),(1105,309521885785499995704404811836),(1106,3416445),(1108,100617461989524),(1109,1720442135448969278),(1110,1544786353395785750),(1111,1540282755446104086),(1112,11437373172956055117855),(1113,1531274456680013844),(1114,3383679),(1115,3137917),(1116,563003286044000309),(1117,4612077878328374501407),(1118,12617964806318856790047),(1119,47834460512287),(1120,4645127415880633979643766971711508),(1121,37783433377478385121067088),(1122,8855464086055177527368),(1123,115465624137406452391788606),(1124,194071185047614),(1125,141295566454848),(1126,1139543212245614776),(1127,106115691282591),(1128,1612349146651205702),(1129,1646676),(1130,688200),(1131,786504),(1132,2810197),(1133,3121473),(1134,33854018585810625662386222),(1135,29319919505397767626555414),(1136,3137889),(1137,36876406926330942429200416),(1138,1544781406935744532),(1139,13577871053491706396720),(1140,4501428928088392564768),(1141,3449141),(1143,13134536690778379984932),(1144,36876296245867049927622718),(1145,3416405),(1146,2892117),(1147,74357940935341591244529842),(1148,3514721),(1149,2892097),(1150,1445708813008764960),(1151,240188780329896536974230421536),(1152,1391648023146627120),(1153,12415664168),(1154,210015110414430),(1155,5132053817309384835312988066480312),(1156,3449173),(1157,25692699239112873404039188),(1158,14094852763866106617878),(1160,76473634987712128990462130),(1161,188574432346206),(1162,1612356294147891270),(1163,76473561187226685007012004),(1164,76473118411300978417803400),(1165,14020088513050473570349),(1166,549495783079452719),(1167,210015110414398),(1168,1873533183140954144),(1169,29319919473864323226796064),(1170,1720442134173589559),(1171,1720443783441031223),(1172,3137857),(1173,37783101291024319976439840),(1174,4612194981816908087334),(1175,2398346975799809458208),(1176,837769048171552933),(1177,1112492474403037332),(1178,106115355779241),(1179,1126026915805282482),(1181,210014103650355),(1182,1724940787072729168),(1183,3023207),(1184,8892375605650314879073),(1185,9445872508951536042172),(1186,25692699261640218597556232),(1187,3320765255823988736044),(1188,117110136283270),(1189,1139548159443738805),(1190,9445872513898734166197),(1191,9445872513900344999997),(1192,31133418915278655752429609),(1193,3468379745758382317590),(1194,77380587606836832189685934),(1195,1585320400987488288),(1196,1720437186975481918),(1197,7010483411371250794591),(1198,3416373),(1199,30528992813381748808515604),(1200,25692699239113973116993556),(1202,30528992889958886600376340),(1203,8781695141206178586793),(1204,824246153117745284),(1205,1711436585461653596),(1206,4058707070319363227680),(1207,279804976653788186213557207060),(1208,29319845709414273399390228),(1209,3514709),(1210,14020088513049064480837),(1211,72846340790327503502999688),(1212,1153060607593250925),(1213,3383655),(1214,1607841698397339686),(1215,210013231210558),(1216,609133602644387472758243901599),(1217,210013029646387),(1218,15384967400829514850324),(1219,222105241501740),(1220,4612194985664729186352),(1221,4169459608299785142320),(1222,4612194985665198800944),(1223,8523301086745796616327),(1224,1153060608667254963),(1225,210022760693822),(1226,126045754128802428943106068),(1227,232752374717855211716054614036),(1229,14094852755069543628822),(1230,7932928714643804045462),(1231,72845197092194933510815880),(1232,3121461),(1233,1715930838434857028),(1234,37783433282875301464260644),(1235,1441205211435073591),(1236,2398346975800010735636),(1237,208915598680117),(1238,208915598639164),(1239,131957436039345),(1240,74355948497810652302508182),(1241,12415582260),(1242,1396151622304153638),(1243,1855536377153175605),(1244,1914089222039158820),(1245,10920927384338698674214),(1246,9002857885867559002276),(1247,1724931989905834064),(1248,8560320698775009566884),(1249,1715940185089040446),(1250,4949482416688578056022604863799428),(1251,563003283292438564),(1252,1540284404713799750),(1253,4612100396326377119764),(1254,1387154318989631508),(1255,3023169),(1256,4612122918174146879519),(1257,12101573072442572193800),(1258,86867928686625),(1259,277332120254960645426268086335),(1260,29319845686892426971840520),(1261,6896266878942124277306173086023684),(1262,3449175),(1263,3137879),(1264,36876406926329292692013126),(1265,1396151622304178214),(1266,1441205211434975263),(1267,3137847),(1268,3449161),(1269,29319919527915765965029384),(1270,255044968012293734397047472136),(1271,4501428926438655279142),(1272,1531277205324841013),(1273,12987016787981436002336),(1274,86867257516055),(1275,37783433354950489835978772),(1276,109960826789897),(1277,3320765255821304053764),(1278,1855536378495516725),(1279,114861087508179586625601596),(1280,15385147558010427047996),(1281,810742502202318997),(1282,3449129),(1283,76473561146694288360972484),(1284,3023201),(1285,9335097462319832735908),(1286,108210298332287599078989862),(1287,1396149973036736550),(1288,13134536697924198768681),(1289,4501442454832206561312),(1290,34156139337732940059901969),(1291,29319845686892427106353184),(1292,279804977834523939713378205728),(1293,12101519022650443767878),(1294,3579051200253008281620),(1295,89464680070542517336350758),(1296,9002857885867424759941),(1297,945894395664112099661947134046),(1298,13208332683068834390054),(1299,3579060199205053530143),(1300,1878051627853185044),(1301,103366375415972),(1302,104465887043734),(1303,9335097462319832473764),(1304,855785096551391255),(1305,12544222866021097775172),(1306,2810165),(1307,1540284404713824326),(1308,26297162157928486757777430),(1309,6937193211099269804917620864696407),(1310,3579082729299630407712),(1311,117111814414470),(1312,1067458677488173236),(1313,945823066384058867567972327468),(1314,1396146124611698710),(1315,8560320698775009263749),(1316,10920927384338228887560),(1317,1711436584052031539),(1318,75566940623001156706558099),(1319,15200572027033648439366),(1320,9335137999664684073136),(1321,1477295585937137734),(1322,14020088513050473963612),(1323,30528992921485734199197732),(1324,4612194980717128245321),(1325,4612194984565821653040),(1326,4501514520122959978537),(1327,140753059111093),(1328,1715922041267961924),(1329,945860547512266535688284880958),(1330,1720442133703827487),(1331,9445602263833815277713),(1332,77378373745326616365760657),(1333,9335137974922451017888),(1334,13208364209366475923529),(1335,68725315903541),(1336,26297162157928486757777439),(1337,15237506057473788264470),(1338,12987070831177568526368),(1339,116558367203460),(1340,77380587633871627314700462),(1342,562996688168910868),(1343,62870636662092569238446216),(1344,1720442135448969310),(1346,13023856230184547663945),(1348,1099010815733539000),(1349,105565935476894),(1350,127008962560166),(1351,117658348609669),(1352,1607853794636169276),(1353,1135007166018068534),(1354,118209782145156),(1355,126035128889805808591347748),(1356,188574633541694),(1357,3468402264857574031380),(1358,1612350795918393382),(1359,33249260460539738727956502),(1360,73752887558569537844977832),(1361,12581188418360295743561),(1362,9076694401758298259591),(1363,846777897162416149),(1364,131957435981998),(1365,4095641104608263618604),(1366,74357940746170613403664532),(1367,15237474527328594370598),(1368,1544774809060671496),(1369,8781695141208258961583),(1370,4612194981816907989030),(1371,1855545176266244144),(1372,31133234447846165530722324),(1373,1612350795918647366),(1374,72539349661068331475083284),(1376,77380144655277889709932703),(1379,9076838540031285583911),(1380,9076626847213795205143),(1381,3481957),(1382,77380587498735597457416340),(1383,13208364209366677250121),(1384,3136320334185749331972),(1385,77380144655277889710121120),(1386,9076843046387409543207),(1388,12101573072442572177416),(1389,9076843046387410083975),(1390,73751411801025942693945478),(1391,9445872513900143747260),(1392,228706606759998),(1393,1022420481855627428),(1394,12101573059248096681992),(1395,1022418282630906004),(1396,12101424440460393652241),(1397,9445602261633180622909),(1398,1085473625753428145),(1399,8523224525002509566087),(1400,9445818439364641202336),(1401,1711436586065502273),(1402,8449437547608159715461),(1404,1612349146651205670),(1405,8523251547150365376687),(1406,8523251547150365401238),(1407,4624622148657239360060880589152278),(1408,1724930340168548374),(1409,5829734125080100216854),(1410,8855301943827497287845),(1411,609140250887782074883392061588),(1412,131951059410985),(1413,34155954825250710810312726),(1414,562997787881865236),(1415,77379554359465331444252831),(1416,14228299911),(1417,104465887043719),(1418,4169428086951623770150),(1419,139101174472878),(1420,77380587633871624093442221),(1421,1531292598487629877),(1422,77380144655275690485457056),(1424,1720443782971244575),(1425,125355601207437),(1426,7221379674953011468425913254453316),(1427,1080994217999302821),(1428,1032498819066746063026261762116),(1430,633901773084911518939671339176),(1431,1333157302144147492),(1432,1837530776884428881),(1433,13577312605488041033805),(1434,13208364209366676987945),(1436,130568157919433757775233056),(1437,11806425149670160670752),(1438,37480722248671019093557292),(1439,436899197338763296),(1440,1396163717401862163),(1441,74356059178275094828146838),(1442,968380035039142047),(1443,193520556793888),(1444,9002880406064719110308),(1446,8855513621256522236069),(1447,9445872510600199241915),(1448,108313439215748),(1449,13208332681418425950249),(1450,1720435537305067551),(1451,1396183508611162150),(1452,11437229051169969717255),(1453,9076667383459068944534),(1454,3579091735398031032340),(1455,13134644792563942072388),(1456,1711436585461653564),(1459,37480832969667857997201457),(1460,9445872508950931742893),(1461,1139516820879220884),(1462,1139542110049312935),(1463,108210298300744259745538086),(1464,1878069770868924493),(1465,1612345298024325127),(1466,1396170314471628822),(1467,1603340847884836932),(1468,14610258205025279508553),(1469,1783478784793124937),(1470,1139516820879220900),(1471,9335137999112310874271),(1472,77380587498732848476881044),(1473,200664764760108),(1474,945814603091556729632995000364),(1476,1612345298225651719),(1477,1603406269162233892),(1478,7221171720673891347221960878432324),(1479,14094897806459651350560),(1480,14020088513049668231213),(1481,1441220604597854240),(1482,108312969494662),(1483,633901773785923822537653264552),(1484,1333088032240345093),(1485,7932969250889076744342),(1486,115461676867485037076070494),(1487,7221171720672784290419942993207364),(1488,210014103388219),(1489,33853944789827131569438764),(1491,11363649242107862130708),(1492,74357830281905344559374511),(1493,29319919473868721810046984),(1494,208919893876828),(1495,4612235510914549817376),(1496,130881457447797740938911782),(1497,77380144655278989489987729),(1498,12618036865013211799574),(1499,13134590742770001485897),(1500,210022760923230),(1501,42540427923887284501318277863484997820),(1502,9445872508951535780027),(1503,8412562074958963245224),(1504,77380587633869974691815598),(1505,4612122919274463854624),(1506,4612122918172804513823),(1507,2941239),(1508,1616826354777866278),(1509,222657614962764),(1510,217709812637772),(1511,1878047779361161236),(1512,29319919527907518755242016),(1514,126035128889805808591347780),(1515,1878060425020194884),(1516,609136625549358428175966994566),(1517,495449289687171103),(1519,29319919527918515347783700),(1520,115154353777909426801123369),(1521,194071990485086),(1522,4501501003276764282912),(1523,37783101291041914310328352),(1524,131957436063918),(1525,106397573627092320303743008),(1526,13134644785966536564809),(1528,11437445226701466550279),(1530,14020088513050138124341),(1531,981902380739747991),(1532,12986944728737324990481),(1533,4612194984565821636688),(1534,9445872513900143747292),(1535,34155954856778657585242174),(1536,9445818463003670863953),(1537,29319919527919614859411478),(1538,131404995559591),(1539,34156213124709237045723168),(1540,250093207781356229803358027796),(1542,9003051565391419875492),(1543,8376914969170095947767647966838828),(1544,1661888742552027174),(1545,73753367372096930460377261),(1546,1153055660596584632),(1547,1153055661200564408),(1548,12986944724889504325663),(1549,9003074085041173471396),(1550,1139545961830064312),(1551,129757876101316),(1552,127008962543725),(1553,100615985488004),(1554,1040457421293019271),(1555,609136019573626447386241253544),(1556,9260702425849270878240),(1557,130857387728993),(1558,1153055660529459384),(1559,1544795152240623686),(1560,33249260510085932839911446),(1561,1544791303614152742),(1562,20828717869472982687118714755260691850276870693004),(1563,31133566480230643780583444),(1564,1855527031841275912),(1565,197370525368382),(1566,32644723813297375276466196),(1567,34155954825252360077754390),(1568,12544240884268099248148),(1569,1603340847884836900),(1570,1387141674270367764),(1571,1396151622304178198),(1572,4612194980714980483113),(1573,1400676115538296870),(1574,1878051627853299780),(1575,73751743860435318383739014),(1576,12654903331561725681686),(1577,1535760461839351828),(1578,1441205211435032629),(1579,74357719601440902302261449),(1580,27203967239142594794635270),(1581,1950094376806252576),(1582,604181237950603220591672991878),(1583,36875853429412795251048468),(1584,869298094323679380),(1585,1400686560898859058),(1586,232751467765222564116929134614),(1587,604186074354943536045479108789),(1588,1616828004045307942),(1589,14093875475599671697463),(1590,1387144422915194900),(1592,25692699239116721896177684),(1593,2398355981899552522260),(1594,1135039063399170237),(1595,13577312605486631624745),(1596,636377653200402804079133630633),(1597,4058720597062372016160),(1598,1153056760107901109),(1599,1441205211435089980),(1601,1333157302144147464),(1602,70126220762173494038659208),(1603,126035018141776923609833493),(1604,1139545961830088888),(1605,5497566629863914766368),(1606,8523224525002509721750),(1607,1139545961830080696),(1608,8449437548707872800916),(1609,1387137825308483604),(1610,9002857885317668872340),(1612,1396163716931960851),(1614,8523251547150365376678),(1615,99134610748323713983504421),(1616,7261914757906635710466344683380773),(1617,3320765255824324354092),(1618,604186074354943536044875022504),(1619,604186074354943536045479067816),(1620,1837521980522930254),(1621,1040457421293019305),(1622,4612181467719021535264),(1623,1842018980395655174),(1624,15385147560759206117436),(1625,77380587633871626241040558),(1626,14020088513049064284205),(1627,12027736547755672788998),(1628,115465033783040500491018262),(1629,31133566520765789206003734),(1630,436896998315532310),(1631,255046177048793809617839972374),(1633,7859137233649826865285),(1634,13134536697925339783204),(1635,70124486754712069675851909),(1636,3579091735398031024148),(1637,9335097462319832539309),(1638,131957435777167),(1639,11364027570865779941396),(1642,1860047126156558374),(1643,14093875484396838723671),(1644,1720443784515035223),(1645,1585335794821365792),(1646,1076477972109123718),(1647,609136323133382041684688552070),(1648,9076653871010986516646),(1650,1724911646188912676),(1651,1153060607592603709),(1652,1585320401323090000),(1653,3800466176182483230773),(1654,1062976521022185685),(1655,9261364524271848161428),(1656,945892588104166460805685567520),(1657,11363649248705133223956),(1658,77380144848956866029813934),(1659,954875284611965093),(1660,1616859344019447902),(1661,13134545706772720951337),(1662,15385147574503101579341),(1663,1657386790648406055),(1664,126041880375618785197236244),(1665,7464233777429770628539699872514124),(1666,767606847874518221259964399634),(1667,7220817623877866079342033702862884),(1668,1396163716931960863),(1669,210014103625815),(1670,30830486416546749686530052),(1671,3505273228957730586668),(1672,1715907196317302832),(1673,1585320401457225760),(1674,240187571441019956135555612716),(1675,1744982),(1676,128104446869604),(1677,13134568224772871266377),(1678,1720435536634175550),(1679,30829305680793252013326340),(1681,13577312605487772540976),(1682,14020088513049064120341),(1683,940937193163791760568351342625),(1685,8560118009301034123397),(1686,105565801316527),(1687,1031427681043259561),(1688,9076870068535266394151),(1689,24181209923198510780678152),(1690,1071983720276615337),(1691,11437445230550093045801),(1692,1720443784716410942),(1694,4612194981816908103728),(1695,841870561897736514734740119572),(1696,309519165997544756920166334510),(1697,13208364209365737611315),(1698,3800484172986658979881),(1699,12617996332616565317651),(1700,5132068673496698176017452230082748),(1701,77380144857966264442429585),(1703,1396161518579933222),(1704,93694149344588813329276937),(1705,123708884181126),(1706,9076653869361651949734),(1707,1842007985816510510),(1708,15237474527328594370622),(1709,11843273617766036873278),(1710,9076901570639759335590),(1711,107598198429891477224464425),(1713,4169428084752130842656),(1714,309518561313305554164793163820),(1715,13208377720165559361609),(1716,108211478923908318638039113),(1717,4612181471017757761609),(1718,12987016787981905879113),(1719,13245325257006199382081),(1720,34156176249234388490338350),(1721,309521886043794948981476966473),(1722,4612194981816908169281),(1723,4501514517374181236809),(1724,11363649245956354228265),(1725,309521886228262374873621823536),(1726,37783101291024319976538160),(1727,12544240880419607224340),(1728,229256563793973),(1729,1720442134777831503),(1730,1540287703517159497),(1731,7261357683376656186071449692422148),(1732,10920927390935567114248),(1733,13134536697925339521029),(1734,1932097572295016480),(1735,210014103412795),(1736,9076653869361651925031),(1737,1787976886391980036),(1738,1711436585125765173),(1739,1783487582295244844),(1740,1720443784716410974),(1741,13577312605487504162893),(1742,12101519019901463371846),(1743,12986944723789992796192),(1744,222105711403052),(1745,15385147574503235821645),(1746,1612380483202375750),(1747,1612356293946564646),(1748,14094924823110016024614),(1749,124825391327875845084078121),(1750,14647106637931078631428),(1751,1612345298024652847),(1752,954875284611965065),(1753,1032498819066746063026261762121),(1754,107606942186586264648097828),(1755,1585388571379499040),(1756,14647097629632178044934),(1757,11806208975237974073365),(1758,15089828495700107870212),(1759,14094852772111974023247),(1760,6937391252185562132846348513902598),(1761,14020088513049668362285),(1762,970634455073768626038872539142),(1763,103374078441400680801665031),(1764,7464233777429512374122667938791500),(1765,1720442135247331383),(1766,74357498236005667501957255),(1767,106115691372716),(1768,74356059178275094828253334),(1772,11363487112520941248532),(1773,224308627095628),(1774,15054263590886797008958),(1775,10920963408737201324040),(1776,6287690594801260494776427457069060),(1777,1783487578738401321),(1778,1783494178157273166),(1779,886458763679809570224178896937),(1780,13208364209364596613161),(1781,418881499824300038),(1782,9003096605238333579460),(1783,76473302878739515617616004),(1784,250081419057316350360830394372),(1785,11363649248705133297709),(1787,15385039471619370270793),(1789,9003096601389706879145),(1790,12101424440460527722503),(1791,77379554359468630784540831),(1792,114859316620739711664037924),(1793,13134644792563807584292),(1794,1603338098971279396),(1795,12080291861),(1796,1040457421158785193),(1797,9445872506202152607909),(1799,115464222238879153125818415),(1800,115465624150917251273777175),(1801,8523251547150365376681),(1802,633901772974109457857230741663),(1803,63476925073646439125459124735344705542),(1804,15385048483766427336781),(1805,1657386792527462447),(1806,5704687637),(1807,1950105372258115634),(1808,31133566489237843035340822),(1809,609139043437913678974176051366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d4138824b1261 0x252c30286408517 0x178215ac61f0d32 0x5142b68ae7079a) (w 0x10062ba87db0c3e 0x15b62d681610a75 0x1002334c5811a81 0x51430f82770c16)) (q (w 0x200c25c88c08803 0x28424e81451016 0x9fc09b844b0802 0x138425d807a8803) (w 0x1fec18a81131006 0x2b743f482d505f6 0x17c24e81450ff2 0x9fc200891900b2))) (q (q (w 0x187c01281370aea 0x337c0018152804b 0x17f40d281a7038e 0x1e3423240598c02) (w 0x25cc2f786b880f7 0x4de2bd846500f6 0x1fda0d2c9cf068d 0x2e342324025804a)) (q (w 0x9615c802484ff 0x112c3bf88d90875 0x46008846a8803 0x1ae621d83991561) (w 0x1fda362c38b042d 0x1f944634025804a 0x12043b3863b0f36 0x1e361ce84eb0b66)))) (q (q (q (w 0xa123d1c36f00f5 0x1d9c38f879b1a86 0x233a3e4cbb50ed6 0x209633d835f0b3a) (w 0x148a418c11f1c2a 0x225c3a7846b04b2 0x4d44b0425991e6 0x216e4ef816c906b)) (q (w 0x383a43fca6f0049 0x81470d4881862e 0x229e2d3854a9123 0x30c20b7c17102dd) (w 0x202a460c4eb073a 0x1b1c09c487f90fe 0x5c466f41398e56 0x23b64ae863291b3))) (q (q (w 0x8fc18a82850e2e 0x246639e8a1a921f 0x310a498cc3b15f1 0x1b944424939824e) (w 0x252e55280088dcb 0x944b1c0ad1039 0x277e09c87e69333 0x251a537cc4d0fbd)) (q (w 0x4da53dc4c30966 0x2e0c2c5413786de 0x33642e389f69507 0x13ec25c844b0c8a) (w 0x1d5447988b50ef2 0x2a1e25c844b08d2 0x30ba558c3671841 0x35dc1cb88850bde))))) (q (q (q (q (w 0x2a1e2708a86957f 0x2b0e49a834f19c1 0x31aa21fc43f0715 0x13ea562c9ad116e) (w 0x23d427d4ad79b82 0x191433348f588d2 0x18c446c4add8896 0x15ac30d845491b3)) (q (w 0x2c7e1718c7095ef 0x5c446c8adb00b1 0x3cc30086310566 0x16657b82b30ac2) (w 0x190242cc57110b1 0x2cde2b58b2b8c36 0x4da5a5c4e11535 0x18b466f4b638972))) (q (q (w 0x1edc1e481a696cb 0x49c1314b8382e2 0xe7c1ce89fa970f 0x2e960568024971b) (w 0x2c7a453c391114d 0x2f4e11f836f0896 0x14c4007c00f0781 0xb8416b871f0e82)) (q (w 0x11ac638875f0eb6 0x35da298c23f12c2 0x14c462c84e90c96 0x1e343e480bf0172) (w 0xc5422583970b52 0x22d43748e168f93 0xdc438486ad1142 0xc5411f896104c2)))) (q (q (q (w 0x261c0998d0697bb 0x1e6c37e864d0ada 0x12dc25688970e9e 0x2a6c46087630ece) (w 0x8fc270844b111e 0x221a460c5a90a26 0x27743cc82bf0c96 0x1f843638e190e9e)) (q (w 0x112c4ac87e70fbe 0x2e4289823f09c2 0x10dc2e948879182 0x276c00b846a886f) (w 0x23064ae88f304c2 0x30f41ba83771719 0x2e36289844b1ae2 0x347c3f187b519fd))) (q (q (w 0x1ba418a89e31c2e 0x12b44444bef8d5a 0x20d61bb883497e7 0x193a3dfc7bf111d) (w 0x37cc56b851302c2 0x1b1c34187790506 0x1d7c3aa88f30e3e 0x14dc70b464f847e)) (q (w 0x1a0c45a8a370d22 0x1c7c35689e30dd2 0x25843af8755026a 0x2fc18a844b08d6) (w 0x11a229bc8510172 0x316458f464f8c9e 0x58c1cf8a3892c3 0x15461d9855082c7)))))) (q (q (q (q (q (w 0x16bc68e89e717dd 0x6042568ca91662 0x2b5e35d8315004a 0x190c16a89df1249) (w 0xc5411f8bfd1286 0x2c7e2558bde93bf 0x2fbe43f86971005 0x2fba0b7c2b302dd)) (q (w 0x21fc34c87fb1332 0x221c46087de9333 0xc5411f844b12b2 0x30ac3ef8992910f) (w 0x172a4acc8051182 0x20224c9c40d0f5e 0x16a455f4bef8dd6 0x16602c8806957f))) (q (q (w 0x11f4605c3b7093d 0x10b402a4c2189e6 0x1b2c1ea83c1077e 0x23b435486bb0e7a) (w 0x8fc62c8531106a 0x2fc05c847f085b 0x112c27584e9121e 0x14c65d280250302)) (q (w 0x1d3c349853513c5 0x18ec325871f0fca 0x5b4216876b0ec6 0x1fe2216c3970f1a) (w 0x14d643f8bef0a62 0x1452354c23f12c1 0xdc41b786cb8d76 0xb8c3a7cc7118be)))) (q (q (q (w 0x387c3b548ed8c96 0x23b4354839302da 0x2e405f8ba50896 0x9418a823f0f7e) (w 0x1efc05f80b9085a 0x2fbc3fc823f062a 0x2e9401281810896 0x258c46b853510fe)) (q (w 0x193c1ea442d804a 0x1ac41ba87351952 0x20d429b86ad0d76 0x2fc18a84e10896) (w 0x1fe229ac8510172 0xdbc28c405980b2 0xe5c3fc8af7100a 0xedc225847d00b2))) (q (q (w 0x2e944cc802504ae 0xc0433e4519885a 0x2aa41ee81b50ca2 0x2a342a48b65075e) (w 0x14b42ce859b0332 0x11a41b384ab183e 0x18b4225847d08d6 0x145c30c80f30ac2)) (q (w 0xebe2318c208333 0x944b1851911ad 0x278c4488d1e8a33 0xe2c38f87b50016) (w 0x282c3af875b0af2 0x145c0cc852d0a52 0x2f740938807100a 0x2f4c05f80b91a32))))) (q (q (q (q (w 0x118c2988abf0f7e 0x186412b81810896 0x2e9419d899910fe 0x9418a823f0b8a) (w 0x2e1db8519085a 0xffc6ee419991ae 0x1aec1ba83d30eb2 0x20d429b853515ae)) (q (w 0x2e4443880712b2 0x6642708851017e 0x146411f83150016 0x6042258ba5085a) (w 0x2fbc3fc400b804a 0x23cc44b827e8333 0x964321827e87a7 0x234212cc8f3112e))) (q (q (w 0x1cf43cb8a1b0b8e 0xdbc2898c3d04b2 0x1e5c2bc885884ff 0x282428043ff8e7a) (w 0x9fc402442d8b96 0xe5c3fc8af71c3a 0x235c0cc83b700b2 0x186412b844b08fa)) (q (w 0x144c1b7825880b3 0x11542ba849e8333 0x118c02c84f30ff2 0x2664012861908fa) (w 0x11f42318c0a80b3 0x2f45808b5484b3 0xb545c3427f89c2 0x181c3028adf122e)))) (q (q (q (w 0x146470888088a33 0x1d54363897b116a 0x12ec4f88a9b0ebe 0x8fc12b844b1c0e) (w 0x7dc58b451989c2 0x10841b283630bd6 0x8c45ef84fb0216 0x20242b68b8c8a63)) (q (w 0x1de4325864d0a62 0xe7405c897b0f7a 0x1aac54d875511e6 0x112c70384bb13e2) (w 0x9411f82571332 0x1464402851309c2 0x1fec3fe85750c82 0x3cc01283af100e))) (q (q (w 0x18644cc81811206 0xffc61e43af80b2 0x144c1b78199157a 0x8720ccc6190896) (w 0x1dac3b184b50e8e 0x22f455c81c10f1a 0x20c43f980bd064a 0x6644028b370c0a)) (q (w 0x9412b844b1c0e 0x26640798807072e 0x240c3fd88030c32 0x1641d788d70302) (w 0x6665dc84d880b3 0xddc10ec97b0379 0x76c130895f0e12 0xebe11f812f0a26))))))) (q (q (q (q (q (q (w 0xee44b984b708d1 0x112c12f8c710e22 0x4b46f043b9847e 0xd740fe818d07ff) (w 0xc2418e83b905aa 0x1bc43b18d371392 0x2e405f88c10e2e 0xebc0ae823f0896)) (q (w 0x1fd40ae86c9015a 0xee611f844b09c2 0x235a0b1c0bf02c5 0x12021dcc0590772) (w 0x2284341897b1bce 0xd7c0f589548a33 0xb54255853186ca 0x2b430c825f08d2))) (q (q (w 0xb0c28c87090eaa 0x33ac3fa815d14e2 0x16422583b9072e 0xdbc48543b9847e) (w 0x30b44384535825e 0x30b4403453790e6 0x18642258535100a 0x15b605687f5047e)) (q (w 0x192c34188891391 0x97c638874f0e12 0x2fcc23545758896 0x1a0c4b989c908d2) (w 0x193e22587090e22 0x1d5438f818707fd 0x14544f881878ebe 0x193c130812d0d76)))) (q (q (q (w 0x14d405c80bf0aea 0x13841b6844b047e 0xee402c856c8a2b 0x1c444b989f08adb) (w 0x4b436581868aeb 0x1d7c363825f04c2 0x193e4f88187847e 0x193c097857504c1)) (q (w 0x2fc05c823f0896 0x201c2af8c148c9f 0x193c1b646a98ffa 0x235c3fa80ad09c2) (w 0xee602c83b90ada 0x276a2b6c44b0ae9 0x333c1308187025a 0x112c05c80bf0ada))) (q (q (w 0xee446b8903047e 0x381c46b84e106da 0xff41ee436d84ae 0x19fc62c86510b36) (w 0x11ac25584b50cfa 0x15b6402818708d2 0x15d60ad83991471 0x324c16083230e05)) (q (w 0x24c14280e304be 0x1d7c3aa871f0d8e 0x8fc22584691536 0x5541c88a388127) (w 0xf72071c5490a8e 0x193e0db82c18b7e 0x1944329859d0b36 0x24c255867d0cfe))))) (q (q (q (q (w 0x38c2ba86190ada 0x14d440285550a2e 0x112c11f88070c5a 0x1c244148a8c8127) (w 0xb5458b825f03e6 0x155431680e30126 0x8fc29a88050a2e 0x143a049c8070896)) (q (w 0x354c071c4170822 0x16740a7800317b2 0x12ac1b386c10a5a 0x61c161846908d6) (w 0x24c05c80bd017e 0x201440185550a2e 0xdb470e85350a2a 0x186422588070c5a))) (q (q (w 0x8fc13e825700b2 0x42049c3b91206 0x644388805712e6 0xc741ff8261031a) (w 0x230438b86f11a6e 0x461d7815d047e 0x2e436484e111ad 0x8fc0b18e1d0022)) (q (w 0x14b2008c15d0896 0xd9c33e860d0c7e 0x11ac16a81270956 0x2b412f826108d2) (w 0x1d543c48d5f100a 0x441cb85190e12 0x112c1dc89030126 0xb2a008c23f0c32)))) (q (q (q (w 0x15e2df841d083e 0x7dc0fc84f11519 0x1fea049c5c103e6 0x10d469940118022) (w 0xdbc09089f91612 0x157c402849f025e 0x201c35485550ab6 0x1864158864108c6)) (q (w 0x2dc51141638c62 0x1a0c4bd88b50906 0x127c2b7880913fa 0x112c23184f309c2) (w 0x18c430c82b10c82 0x30da0c3c47d02c6 0x13a459e42cb825e 0x173c094836909d6))) (q (q (w 0x1ee40ca846b0902 0x1c6437c88f30d06 0xf0c3a2873d0e76 0x202458484350b52) (w 0x27e41658805183a 0x235c24e8121072e 0x58c70e81871006 0x1fd43fc86310562)) (q (w 0x48632c844b08fa 0x2b920b1ca8509f5 0x10cc574418780a6 0x112c55184688597) (w 0x4402c812086db 0x1be410e40118ff6 0x4bc29087930f12 0x274a090c23f0a26)))))) (q (q (q (q (q (w 0x15bc1fc421d80a6 0x184463e867b0ad2 0x2b341388c611266 0x1fdc3fe82b705f6) (w 0xee600880a10c32 0x9ec596810b163d 0x190446b856909c2 0xadc3fe86190896)) (q (w 0x42c50a43f985f6 0x7ec41287e91612 0x20242d4827f0fe6 0x2b7c255857911ae) (w 0x2e5c4a6867b0ff2 0x1aa41fc86050c62 0x1fd43fb82b705f6 0x1641dc86190896))) (q (q (w 0x1424596427f8022 0x233a1dcc2fb04f6 0xb0c34e835f0eda 0xfe627982fb0fe6) (w 0x5543fc83091aa9 0x1f9429f8de9118e 0x12043b3863b0f36 0x16a41cb83f909da)) (q (w 0x30742aa8809100e 0x11f4320849f0772 0xadc3fa83b70c32 0x2c2c05e83f88773) (w 0x2b7c0ae8809093e 0x18c45cb88070ff2 0xbec1dc86050c5a 0x11f43fa87f7056e)))) (q (q (q (w 0x112c231827f076e 0x463fd801100b2 0x2f6202cc0570125 0x1a643fd409399ba) (w 0xa8a008c01104ff 0x6c405a817d012a 0x17dc4b243b99622 0x4bc1b7853507f3)) (q (w 0xd8c17a821e882f 0x13c6197811b14d2 0x2e5a28aca771ba1 0x146634c82b705f6) (w 0x14d61328ce70ee5 0xd722b4c36f1879 0x241a2b6c67b16fe 0x226c0b645758c32))) (q (q (w 0x2b420b45cf8782 0x2fc0ad86c88c7f 0x149c6f7852c8d3b 0x53429646ab8c42) (w 0x1142a646c98706 0x1b2e49a81a6808b 0x1c661c181471819 0x36a23a3c77909f5)) (q (w 0x15323a7c97b116a 0x168434047599c46 0x1dce25d8bde8d03 0x225c3bf84ab173d) (w 0x8aa412c36f11e6 0xdfc5034829977a 0x20d62cb85ec9063 0x194c26c85bb036d))))) (q (q (q (q (w 0x29fa42cc5990c1a 0x18d413348718446 0x21ce2dc8c5684cf 0x179243fc9630021) (w 0x16ec413888783d2 0x21fe43f88d69113 0x221a2dec5bd0bc5 0x24a44c1488783e6)) (q (w 0x224618a892f0686 0xf2c44dc1c70bd9 0x307c1e5cca50a52 0x307c3e285650a2e) (w 0x2b7a3e2c5650a2e 0x18843028607194e 0x22f62b286950b22 0xf2e2b283cb0d81))) (q (q (w 0x14a243fc87f0fed 0x361a44dcca51136 0x23062fb82430482 0x231e23e8463093d) (w 0x18fa476c39712a1 0x1fdc402887f0896 0x14a41f98cf68c7f 0x186456f860d0d82)) (q (w 0x241e2b285910d2a 0x7c1ee841f0101 0x49c295838b0046 0x17b435a81c9046e) (w 0x14247038d2d0bc6 0x127c26684c90a0e 0x4419d844b08fa 0x1a5430c85650b22)))) (q (q (q (w 0x153c23189070cde 0x9f44d94081876e 0x1a5430c8641046f 0x22f43208081057a) (w 0x4419d863f0aca 0x1fd434a861910fe 0x18fe6ec87808103 0x662337c5531835)) (q (w 0x1dba0ccc60d0c86 0x1c5450746b58666 0x1c561888157143e 0x1e0637887631b8d) (w 0x201a411c9631045 0x243e2d385a91856 0x245e33c860d1949 0x30aa494c7b50e0d))) (q (q (w 0xf9459e405980b2 0x255663b85cd1267 0xd1a4acc0390401 0x1c840c5806900f2) (w 0x1c6c45086f503ce 0x1b3c2d8815713c6 0x84435b86b10376 0x112c3b94069862a)) (q (w 0x2074008407989c2 0x18cc1b888c08317 0x1b1c4c2879b1bb2 0xb8c3b587630ece) (w 0x29b42fb863283cf 0x1d7c3aa86c712f6 0x190c4a746339166 0x10346ec89468d9f)))))))) (q (q (q (q (q (q (q (w 0x37644aa47738d8e 0x1d7c3ad86c70f6a 0xe2c35548c18422 0x1a1a4aac003129f) (w 0x49c31f852d06ce 0xb8c1a08265062e 0x1d6c39586c70e82 0x186425588b30ebe)) (q (w 0x105c40285170aaa 0x4440482110896 0x151c0bc83b28c7f 0x253a459c5c10a92) (w 0x22cc1ed8461000a 0x166c69683010e02 0x145c33c867d0b3a 0x16747058a2e8603))) (q (q (w 0x166c1608ab29167 0x194c4598917036e 0xaf431f83010ca2 0x20142aa8517182a) (w 0xcec23e84630c5a 0x4420b83b70c32 0x369415342c18896 0x6dc3d782c712f6)) (q (w 0x32cc2bc859d0b9a 0x14ba163c6790cfa 0x6dc2ce867f039a 0xb1e163860d0ca6) (w 0xa9c2e681551821 0x19f433f86110af2 0x2dc1638d2d066a 0x11ac5da863106ce)))) (q (q (q (w 0x1f2446081e70ff2 0x13ac27484ab0fe6 0x16a455f863309da 0x20241088807072e) (w 0x1864008833b0cb2 0xb04402844b082e 0x293a0f3c44b082e 0xb061c98425081a)) (q (w 0x79e3fa80ad03cd 0x21d2163c04d13a5 0x79c34b801112c6 0xc3c18b87728603) (w 0x348c4c587bb0f5e 0x10c41088805121e 0xdb425b84ad09c2 0x200c22584170022))) (q (q (w 0x16bc55b43358d2e 0x2a321b6c425081a 0x31dc1c883bb1906 0x1be44ee87b50902) (w 0x342c3f387e10fc6 0x2b419a44178422 0x6ea180c1e70602 0xc044114335840a)) (q (w 0x79e00881e70d2e 0x1efc3b185f707a5 0xc061b7844b111e 0xf4e4f288fb1831) (w 0x4c212c6f715b1 0x79c3fb4013801a 0x972040c08110fe 0x12a423041e78252))))) (q (q (q (q (w 0x1c04169809d813a 0x240412f44a9849e 0x1542256c23f062a 0x1ce03a807303f2) (w 0x330a25bc02316a1 0x17c1d3452f8492 0xad615b82b4874f 0x2ea22a8c6290d91)) (q (w 0x157443946338c6a 0x18fe31b89808abb 0x1dc2364c55b10b1 0x18ac62e46f78222) (w 0xd661ac8ac28e03 0x2e0a0e1c5fd0385 0x2fc0e045638ac6 0x15d62b285748383))) (q (q (w 0x2e72039c1f100e5 0x4bc0de41f18c22 0xf2e30d83ca837b 0x32223b8c62d191d) (w 0x25415047738ade 0x9d40a480b50666 0x18c415689bd0e9a 0x181c2ba47bf8492)) (q (w 0x1ccc6bf4575983a 0x62c46b47338896 0x9d41dc8bbe8317 0x92431882ad0e9a) (w 0x16446338ade8773 0x19441bf83dc8f93 0x16443e4855d183e 0x18b430c8695183a)))) (q (q (q (w 0x19ba1bfc5170abe 0x208e2c8890704d6 0x112c61b81850e65 0x207640e8802830b) (w 0x4236fc0b70dbd 0xe5c4a2481d903a 0x2014403836f030a 0x112c23185750ee2)) (q (w 0x141c0444185876e 0x2cb40938b23160a 0x1e3c08e8327137a 0x1b7c3f940898492) (w 0x61c3f48089054a 0x1d7c3ad86f90e82 0x1554402836f1afe 0x84430c833b0896))) (q (q (w 0x1a5c52f81851012 0x4440e82571366 0x2dc0aa8b0a8113 0xc9c1998765053e) (w 0x13b43f987bf05fe 0x2242bb8807157e 0x92452f81851012 0x186422584630c62)) (q (w 0x1a5c12b89b3076e 0x15a2044c7f9103a 0x1444fd41859ae2 0x25143dfc42b0dbf) (w 0x1d6c3a0836f1436 0x1be4597481d9afe 0x24942d387e70a92 0x14b43258417024e)))))) (q (q (q (q (q (w 0x18b4225836718b2 0x8441b685170aaa 0xc544a980b9017e 0xd04075846e882f) (w 0x1f9c3ef872b11e6 0x1b7a42cc69112da 0x119c2e784c5096a 0x21642d385470722)) (q (w 0x254c05f80b9082e 0x145c2aa862d062a 0x316220bc21106da 0x1be43418b411b8e) (w 0x112c3dd87af0e3e 0x2d0421d8c58896b 0x65437788a10d06 0x49c25a8707077a))) (q (q (w 0xd9c360852d0af2 0x174a1dec2110896 0x1d6c3da85cd1266 0xd1c17380eb08de) (w 0x2f3c39140eb8682 0x2e462c80eb81d6 0x2ffc2d48b0b09d2 0x37c225ac15d0382)) (q (w 0x26d46c5896502ae 0x13162f985ef0c9a 0x64c2bc8d4b13f1 0x152c28881550ad2) (w 0x1a4c1c885a70a8e 0x1d7c37c83b702da 0x35fc3aa88b50d06 0x17dc6a846df8896)))) (q (q (q (w 0xf541f285690a4a 0x25141df80510d76 0x1d043af871f06de 0x1eee6bf875b1596) (w 0x16ec306857914f1 0x17dc2a5854d0ad2 0x11fc144828502aa 0x13a427587bb0722)) (q (w 0xc543af871f1682 0x1d54341843b0022 0x1fa22b4c44b1afe 0x7f41078a510886) (w 0x15a434986df0b4e 0x2b2c5a0843b098a 0x1d6c38f8683116a 0xdbc6bf875f0eaa))) (q (q (w 0x4418a86190896 0x15a62ad862d0d2e 0x1dc42b488231009 0x15a61db861908c6) (w 0x201c402815d0e65 0x1b7e04482590ad2 0x14f42558a290f2d 0x1834288836717fa)) (q (w 0x14a4295815d072e 0x1644483826b100e 0x15a436f85750aca 0x2241db861908c6) (w 0x6122b4c2590d2e 0x11fc14285f7048a 0x24942d884e9103a 0x2d0421d84c50d1a))))) (q (q (q (q (w 0x1c7c34188b51596 0x35fc3af87550eb6 0x2014108836d06de 0x4418a844b1012) (w 0x105a0c2c5690112 0x27e220bc0110c32 0xd1c0c9810b0032 0x6223fc72b0df2)) (q (w 0x1d140c387e9023a 0xf5c208807508fe 0x1241d9819d02f6 0x169c2a4854702aa) (w 0x105c27483bd01d6 0x8441b688bf0fe6 0x145c60a8ccb1012 0x11f432c862d0aaa))) (q (q (w 0x9f41db86190896 0x1a5c0088089062a 0x61428d856904b2 0x8441b684b480eb) (w 0xc542258809100e 0x15a40c2851b00ea 0x1fd400886590112 0x4203ac0810316)) (q (w 0x1d603a80898016 0x20fa075c2b30ff1 0x1bd40de417b8aea 0x1844153418592f6) (w 0x16a468641878c0a 0x2ec43aa418b8b5e 0x1efc1e042598ebe 0x265437743bd877e)))) (q (q (q (w 0x200a20bc12f0de2 0xab455680b7197a 0x186403a80a10c62 0x11fe1db887f0022) (w 0x19e00880671009 0xb541ea83df0e91 0x22441ce86bb167e 0x5744a880ab022e)) (q (w 0x19c1bf8591100e 0x214418a808b017e 0x118c4d987f509c2 0x1a5412b80110c32) (w 0x45c448408b9006 0x1fd435484e102ba 0x18e416a87f91006 0xedc30c80a10ee6))) (q (q (w 0x22e04586950022 0x5de1d581771519 0x844487811712d9 0x1fe418a84e11012) (w 0x22c3fa87f900ce 0x21fc23f88030022 0x19e46383b700ea 0x2a72045cdbb068d)) (q (w 0x2a821bfc39702ba 0x65223fc62505ee 0x38844024425884a 0xa7c0aa88071056) (w 0x6dc54783330f1e 0x11fc3ab8151016e 0xab412488a9155a 0x284225847d0c62))))))) (q (q (q (q (q (q (w 0x20430c806700ea 0x2dd403d41518ff2 0x209425585790e2e 0x12d61b7867d0cf6) (w 0xa0a262c66d1111 0x1ec2fb85111a62 0x14242bc83dd00ae 0x19ec25584c9099a)) (q (w 0x9f430c86970cfa 0x15c1ee407b8c5a 0x55426685090a92 0x17dc5658283173e) (w 0x9f43bf8a570eb6 0x15a6412871706de 0x19fc1fe859707b9 0x49c2b484ab1bd6))) (q (q (w 0x1834308865104f2 0x18b4412871700f6 0x1ff4402836f0ab6 0x28430c8697093a) (w 0x9140958a5680f7 0x327c52b412b8bee 0x209c2a585110722 0x1d04095828302aa)) (q (w 0x1dfc3af875b0e3e 0x4ae2dd81d506de 0x27e4221811d10e1 0xe4c27585cf0096) (w 0x1ec193812b1bd6 0x112c05b80bf0d6e 0x18b400883150676 0x2ac402836f0ab6)))) (q (q (q (w 0x1ee24e87fd014a 0x18341448ad50909 0x209425a87170ec6 0x1adc09542458896) (w 0x1ae2095c44b0802 0x18342624289809a 0xa246f584eb0602 0x1ec12283270256)) (q (w 0x20141b780ab014a 0x4418a844b0ab6 0x1a5c24e87fd0c5a 0x1c8a03dc0a10c32) (w 0xb040458deb1bee 0x20241b782110512 0xc54225807b100a 0x1ee24e87fd0022))) (q (q (w 0x1fcc27680bd15fd 0xc5424e87fd00f6 0x235a03dc7f50022 0x7043c68deb0e6e) (w 0x1fd403d8805100e 0x1d42258151062a 0x204008806709e6 0x13a462c83bc80f7)) (q (w 0x2afc1b6815f0e76 0x16a41088b0b14e6 0x201c40480a5072e 0x2ab460e8555016e) (w 0x18c41568a5f1056 0x28422587f50ff2 0x4ae00886190d2e 0x133428385bd07b9))))) (q (q (q (q (w 0x14a43068bfd0992 0x15942ba832704d6 0x186434b8591120e 0x374039810282a3) (w 0x13242828509036e 0x9e45c0824b049a 0x37631686190d2e 0x7dc0fc895b02d9)) (q (w 0x152408e83911552 0x6540aa89f9151a 0x155428b862d031a 0x15240ce80828207) (w 0x10d4001801f00e6 0xe2c19385a70842 0x3742e68707096e 0x49c09d852d1416))) (q (q (w 0x146c12b847d0206 0x544404821104fa 0x145c665801108c6 0x1a5c31685550c82) (w 0x22544a940738c32 0xdfc40340dd8896 0x1b9c06e80b700e6 0x28143da843b0d6e)) (q (w 0x1c9c341897b11e6 0x1fcc39087230e4a 0x84445f808b06da 0x20ac1db81511012) (w 0x1fd418a80ab014a 0x28422584630256 0x204008806700ea 0x1e6c5b7401180f6)))) (q (q (q (w 0x19e3b587670e3e 0x22aa039c7b50e35 0x22400840759b4e 0x1ee193828a8023) (w 0x145c33781cd1949 0xa9c18486908103 0x15342a586130b4e 0x27242418391016e)) (q (w 0x138431a8683116a 0x1ee312807a8113 0x18941938b4f036d 0x1834300867c8117) (w 0x3760fb86dc814b 0x275a081c01111a5 0x344c449868b171e 0x4762f887830fce))) (q (q (w 0x4bc4ae88970a69 0x14041dd8a488257 0x1bd447c89c902aa 0x1c3c38886830112) (w 0x4bc17182650e12 0x1b1c08e413b89c2 0x4ec2fc845104c2 0x138409785c50a66)) (q (w 0x156c24c8803022e 0x1fd440287fd0ffe 0x40e00881030fee 0xcec08182bd0ee1) (w 0x19f43ef81988207 0x2574680413b8256 0xb6016816882a3 0x2ce413085c71275)))))) (q (q (q (q (q (w 0x1be44ae8151116a 0x5b609786f10dde 0x5b450f802d0329 0x265c18b81af0dd2) (w 0x4bc4b782d705c2 0x1ba4016416d8422 0x45c0b6402d835e 0x200a0b6c53309c2)) (q (w 0x1ffc0b6818d8932 0x774016416d8022 0x2022016c2d705c2 0x1fdc3fa880502da) (w 0x16441e541038206 0x127a0b6c5170d2a 0x7062c8854f19da 0x153c0e084990f89))) (q (q (w 0x255a0e0c6950b22 0x174c3dc88f9022e 0x30ac10884310b4e 0x1ff40e088031012) (w 0x1fd43ff849b0932 0x4430c847d0206 0x73640d85008207 0x22bc33d80b703e1)) (q (w 0x994130857905aa 0x1b1c0a88683116a 0x14043c187790eee 0x4543f44151825e) (w 0x7c635784f103bb 0x5a403586d10dd9 0x63c01981df0812 0x27e4584807d043a)))) (q (q (q (w 0x10c43f984f10fd2 0xce3fc81f11012 0x201427081f102a1 0x202440184310aaa) (w 0x1dc424c86a90c82 0x1ffc3fd82b10d32 0x18b43fb87f50ff2 0x40c00886190a66)) (q (w 0x1f6678850080d7 0x36841a18335068d 0x41c20980868207 0x158422a407180e2) (w 0x236402387b682a3 0x244c240418f8ac2 0x68e4d781a283bf 0x243210ec1eb036d))) (q (q (w 0x152c34188b50b4e 0x237c28083910eee 0x1a5c0a8424589c2 0xb0621585ca8513) (w 0x3ca180c69902a1 0x368219ac2bb0d32 0x1b8c51d437f841a 0x1a2c18485a70a96)) (q (w 0x138404485f11126 0x22645a86830c6a 0xa4c199813f1909 0xef606480c50012) (w 0x261a06ec0dd1a69 0xd221e5c2d905ce 0x12821bfc34306fe 0x100627484510c96))))) (q (q (q (q (w 0x342c1ea857d0581 0xb7417689868583 0x11445db874a85bb 0x138420684830f96) (w 0x6ac0dd44138d06 0x22081c10306fe 0x32406287e900b6 0xa7c3f98119077a)) (q (w 0x10c430986f7048a 0x200c0c787fb016e 0xc0440488d502de 0x3ac37582890936) (w 0x18d40b886230ac2 0x11f403587f90ffe 0x834256405b8022 0x12643ff406b85c2))) (q (q (w 0x2722122c01101d7 0x347c1c882bf146a 0x2fc0aa81e10a96 0x14cc62389e31682) (w 0x7862d38315047e 0x78438b895d18d9 0x1a442d38c2b100a 0xc54270823f1126)) (q (w 0x1702144c5610302 0x1b2426c810b00ae 0x19f433f80a5068e 0x347c16a81d503ae) (w 0x29629982bf04be 0x9844ef81270345 0x2a345b2841915b6 0x29440285171856)))) (q (q (q (w 0x1384316827d08fa 0x443ff86230936 0x1b1c39585610302 0xc4c3f983151682) (w 0x311c05f80b7047e 0x1f9c38f89e302aa 0x23e436187fb0512 0x1fec27082890fca)) (q (w 0x22845a08068814b 0x654384815b00a2 0x4bc5d384ad143e 0x20141e9836d082e) (w 0x20242aa84310422 0x1fd415e87710c82 0x9f424d87fd014a 0x443ff8623047e))) (q (q (w 0x91440184e10c5a 0x16c3fd83150fee 0x2fc05c86b680d3 0x257431d82bf1972) (w 0x20140f087170e3a 0x16c4487806b130e 0x249444986910c9a 0x60418a84e1047e)) (q (w 0x1b1c63640a58ac2 0x200c11f80a50fce 0x1c3a052c8090ff6 0x2cc45d38d711252) (w 0x16bc0358703100a 0x1a4432685b1121e 0xc5411f892512fe 0x2dc02c880480d7))))))))) (q (q (q (q (q (q (q (q (w 0xd1c6238ba70216 0x1f9c395871f0d8e 0x84451387f300d6 0x1a5440480a50fea) (w 0x11f43fd831500d2 0x13843fb823f04fa 0x16602d82451006 0xdcc24086bb1bb9)) (q (w 0x1c244af868306d6 0xffc6158261100a 0x17bc326869d0b4e 0x1a3c44986911682) (w 0x14b2034c4e1047e 0xb54093867d08ea 0x15540cc825f04c2 0x188c5d388050a2e))) (q (q (w 0x17d41b9895e80d7 0x1a0c27084830826 0x2963878acb0e12 0x29246f180510d61) (w 0x2fc05c82811376 0x1c3c37a823f014a 0x1362052c12f063a 0x15e42dd85210a22)) (q (w 0x1a6409d8679162e 0x17aa09dc55b025e 0x10842dc87e9046a 0x13fc27d83dd022a) (w 0x4ec25584cb099e 0x294404855b0332 0x1c3c565849b0ffa 0x1fd4035871111f2)))) (q (q (q (w 0x138434c8623066a 0x29600887ff047e 0x10346b68d9b1a05 0x169c4048d0b0862) (w 0x11f44028c2b0382 0x1c2424d87fd0cb2 0x1c4447c870f0f6a 0x188c19a87f500d6)) (q (w 0x200c27080590d32 0x443ff823f048a 0x1a209dc05b0fee 0x1c2409d88a1014a) (w 0x200c270823f00d6 0x16c19a87f5048a 0x1a6424d87fd0fee 0x443ff862300b2))) (q (q (w 0x1ae459891680d3 0x35b42e584ab0af2 0x7042d388090862 0x201428b85551856) (w 0x1b1c3da88f9174e 0x1a43f387e30fca 0x1a643fa849b0ffa 0x8fc23e8059066a)) (q (w 0x443ff86230fee 0x16602d82451006 0x1814306864314c5 0x1a61c283dc80b7) (w 0x1ea2052c1710111 0x121c48687cb080e 0x666023829c8277 0x224a0d1c6ad1b89))))) (q (q (q (q (w 0x4ec486848303c6 0x31444f3899a8277 0x7862708315188e 0x4ee34188b50275) (w 0x114409d89590901 0x365a122c68309d2 0x10ac2ea85d30b0a 0x1f2a12fc74b1bc6)) (q (w 0x1bf2144c6b10176 0x344c2808b47084e 0x351a081c1170206 0x2d1c5bc42bf88a6) (w 0x40a180cd130a02 0x1fec081c7210eee 0x188c2b08335014a 0x1ffc24c880309c2))) (q (q (w 0xdc3a140a58022 0xc4e1cc804d090e 0x2ce2009c0150025 0x266c171811718b6) (w 0x1a0c45a83130402 0x4c21883d309c2 0x202427081030422 0x1ba42d881688027)) (q (w 0x378c35681cd1376 0x28c20982890176 0x27a4019831f0152 0x1b4c44b8683116a) (w 0x1ddc3bd812f0df2 0x140440287830ef2 0xac432081f10aaa 0x1fd400987fb0d32)))) (q (q (q (w 0x18b43118533014a 0x200c21883b709c2 0x202400887ff0932 0x4e02c87f704fa) (w 0x1a440aa88a71391 0x1a0c45a89b51126 0xce18a84e11142 0x158419a87fb0206)) (q (w 0x126440184e10c46 0x8fc40480110ffe 0xc7412f40a58ff2 0x20144878d0b0d22) (w 0x1b1c3da8d790177 0x3a46b687830efa 0x40e11f84e101ce 0xb046bc85b105b9))) (q (q (w 0x1df436387b50176 0x1ac408185010f06 0x10c427086bb0d6e 0x1d4205dc0a9047e) (w 0xafc05d80bf02b6 0x138434188b5081a 0x1ffc24c88031012 0x3a428040bb8022)) (q (w 0x1fd405d87771ada 0x200c21884e1014a 0x202400887ff0932 0x1fdc02c80130ff2) (w 0x472009c01111aa 0x1344e481910df2 0x9140aa84d70732 0x14cc34180890276)))))) (q (q (q (q (q (w 0x3452044c27d09c2 0x344c18b830f040e 0xd0c1a48b470a02 0xc404487210eee) (w 0x2a405182e3022e 0x7043fd8805025e 0x11f437582b10fea 0x126440184e10fee)) (q (w 0x23542ad85c500b2 0x443ff86230936 0x26da044c0130ee2 0x29611f83150066) (w 0x23e42008b7b09f5 0x39c6bc871111d6 0x2ee27080e901be 0x37e1918157141d))) (q (q (w 0x1e0c3638d7905ba 0x1adc35880bb0602 0x1384450813b017e 0x2ee05180a9047e) (w 0x1c243bb80ed1af1 0xcd40e088050176 0x8fc05287fb1206 0x235424d80890ff2)) (q (w 0x4c2e287710ab6 0x188c3fb853308fa 0x1ffc24c880309c2 0x248a009c0590022) (w 0x1fb202cc4310422 0x1ada044c211042a 0x93c52040a5809a 0x61c153867d0cf2)))) (q (q (q (w 0x39e05f8b588177 0x19ba074cdcf0edd 0x24046bc40ed8c42 0x4ee16a8d788207) (w 0x2c5c33b83551059 0x2e9c05481bc82af 0x1c6c4ae86f50f36 0x121a0adc23f0e2e)) (q (w 0x2020b4caaf1462 0x324a040c5910aa6 0x1e9c35681af0152 0x17c434981e50b6e) (w 0x121c2418409006a 0x1b8431d87e701ea 0x1c7c06a80d712ba 0x22c463287170e3a))) (q (q (w 0xd611f8325017a 0xc9405e85411161 0x35e2148d9c81ab 0xd6270810f0069) (w 0x1c408084a7020d 0x11441ea406f80de 0x201c44f87fc80e3 0x1fe43fa87f3017a)) (q (w 0x40615d8b3681eb 0x34220c3c5df0cf5 0x1fcc0ae880502b6 0x91640387f503cb) (w 0x1be43638b99174d 0x4bc0908c430f26 0x912090c15d047e 0x91631887f90c5a))))) (q (q (q (q (w 0x1fd40f280350fe5 0x17e44e440358b8a 0x1e2436386831af2 0x2dc65d41e58f26) (w 0x97e14f82a102aa 0x133c1ee843d02ad 0x15e412f89910996 0xb541a581e51886)) (q (w 0x55e1cb8a6b025e 0x10f42f485a711e1 0x132c267864307ba 0x373c2cc867f0cf6) (w 0xe5c0ab835d0612 0x1dcc09187fd046a 0x1fe428982b114d6 0x20542798623100a))) (q (q (w 0x91401a87f508fa 0x201c158877082af 0xd40ab82458ff2 0xac40e080f4806b) (w 0xd445e8c1d0936 0xd6311847d102a 0x1bfc10c804f0d61 0x39c06f81bf063a)) (q (w 0x48450781911932 0x5740ed8d4502b6 0x2e2a027c12f047e 0x179426c8acb0af2) (w 0xd4c12e85bb0e1e 0x156c3b882d5162e 0x14443c2877881cf 0x45421984d909fa)))) (q (q (q (w 0x2ecc1ee87e90b72 0x19f446784ab0996 0x15e436485970b32 0xf7207ac55b0c46) (w 0x132c267860d0daa 0x39c07a867f0cf6 0x13c403855b11aa 0x4440284e1025e)) (q (w 0x8fc19d85c50c46 0x1b1c09d404f8fea 0x8f43088745030e 0x10cc1cb825f0786) (w 0x19043f489f911aa 0xac419784f10936 0x20143fc84e10c62 0x13c3fa86230022))) (q (q (w 0xf72027c04f048a 0xd4c2f685e5082a 0x11d4293860d15be 0x22f460e84cb099e) (w 0x188c2a785910aca 0x39c027803481cf 0x13e23a86c0806b 0x2ff2073c591119a)) (q (w 0x16e423a80690ca2 0x3d62c88c2b183e 0x28e414385f51895 0x55e593867a8277) (w 0x16642ee8c350245 0x2c8c33d856d1782 0xd7463082710c22 0x2cb463e822b08ee))))))) (q (q (q (q (q (q (w 0xadc13d851908fe 0x39a0adc62305f6 0x61e60e80e78c0e 0x1fec15b815b0aca) (w 0x9c43088156837f 0x2cb4267847718c2 0x55e31182fb056e 0x148a0e0c15d1449)) (q (w 0x2892098c13106e6 0x1a0c4bd84871592 0x13b406a4245872e 0x153c3068c6681ab) (w 0x16445fe88cd1286 0x2da4045427b8aca 0xa261108b16850f 0xf2a160c5970031))) (q (q (w 0x2da4045830b03aa 0x108c25584b10dfa 0x45c28084ff1a26 0xb761e5830a8117) (w 0xc0621484bf0a05 0xc44185c1ff068d 0x28467742dd85ba 0x4ae311812b0cf2)) (q (w 0x266a188c2fb1659 0xc9405e88ad0f82 0xc2e18b830a863f 0x2afa1a5c223036d) (w 0x1d3a1a9cd770be2 0x13b418f435582ba 0x1441b98ad8863f 0xe6615f8dbc86ff)))) (q (q (q (w 0x1f645a868300f9 0xf0e17382070691 0xf4e34581e30b6d 0x36b21ffc10b06c5) (w 0xeec24344018172 0x102618084db0a02 0x11141f883ed0a4d 0x201c0e088048827)) (q (w 0x105e3fe87f50ff2 0x299427685f11109 0x135a213c8b50d06 0xb8c3ba442b88a6) (w 0x10ee06482a6886b 0x25ec53982810a7d 0x10ee0bc843a887b 0x213a23fc1b5050d))) (q (q (w 0x1384426884306a6 0x121634a88490d32 0x22142438b890855 0x1d8c3cb87df14ca) (w 0x188c33c812b0c86 0x144215412b872e 0x65444284871712 0x25ec2138d59067a)) (q (w 0x1e240f286f90d06 0x13841cb812f0f26 0x16cc5b38c5a83cb 0x272437284b10ed6) (w 0x13841a98397147a 0x11445b3433d822e 0x45c19e83fd17a2 0xd4c01a8808867b))))) (q (q (q (q (w 0x201c40187fb09c2 0xd63fb84850ffa 0x201a1fec4e106a5 0x1ff440187f511da) (w 0xb8c19e4427806a 0x12ac26584cf07ba 0x15e41b3836b0256 0x79462185230262)) (q (w 0x2014289812f09c2 0x1fd440385c50cb2 0x7961fe88088257 0xd4401812b100e) (w 0x1a540f24035884e 0x200c40380350257 0xd624c87f70ffa 0x2a3c043803d00c5))) (q (q (w 0x1d940fa81eb024a 0x2da414387e90666 0x140425584210866 0x97c122877709fe) (w 0x26cc3fc82490c62 0x201408b84e112a2 0x1fd40df815b1006 0xd41cb825708fa)) (q (w 0x45c6c6879c80c7 0x200c3fd84170862 0xd452f81571012 0x200a01ac0630aee) (w 0x1ff440380350256 0x1b3c49240358932 0x1ddc39588b50686 0x3622031c3150f06)))) (q (q (q (w 0x28144e48b850776 0x4742118683116a 0x344c39087250e56 0x18c0458b470a02) (w 0x45c2e2828703aa 0x12c4382406389c2 0x1a146b8845301b2 0xc4c1bf87070d62)) (q (w 0x27a43da86ff068e 0xb9c16c872b0d06 0x1ddc3bd877d0b62 0x14040e680590f06) (w 0xdb42708431022e 0x260c01940598422 0x12ac27f8777116a 0x26cc08b831500c6))) (q (q (w 0x95c3b88533100a 0x138434a855b0026 0xd431187f50ffa 0x16440240339006) (w 0x1663fa87fd1012 0x26ec1df8ac71a45 0x10c4378873d0f62 0x22e3ba892080c7)) (q (w 0xce01980591005 0x55c3fd405984fe 0xd402c80330026 0x1a540df801280b3) (w 0x126401a803300b2 0x6bc16b825c8067 0x59c68f86e9026a 0x2d0414280bf1be6)))))) (q (q (q (q (q (w 0x8fc38f86c7141e 0x1661b78bd4806b 0xdbc4af85f912c9 0x8445ed40d9825e) (w 0x4ae1588b42823b 0x340a0abc9cd08d1 0x1a5407a415b8f6a 0x1304178848881eb)) (q (w 0x6be171803082cf 0xbac08b84c10f9d 0x7561f4858a837f 0xeca0f2c1190a01) (w 0xa8c2dc848f154a 0x24c2122c5490a9a 0x2c3a0b0c32302c2 0x9fe58e8ac115da))) (q (q (w 0xa160568c531635 0x2002173c9cf0ba1 0x7dc19b43138022 0x166417e867e866f) (w 0xdae2fe8d5c867b 0x69a1b6c89716ed 0x2dda1bfcd2b00c2 0xc4c07543bb86de)) (q (w 0x311220bc49507d3 0xb6c6874427815a 0x15542a3442b85d2 0x1f82242c62d0a2e) (w 0x16a452d87df0306 0x60e2bd85131b32 0x36a250c2fd119d 0x79a06dc65305ea)))) (q (q (q (w 0x2b9c52341e785de 0x12bc1ea44a7829a 0xc543228d7a895b 0x1c0c3d2858e8963) (w 0x12de2178b32896b 0x14b225fc6a115e1 0x22dc66c44c58aaa 0x7dc13344c99356)) (q (w 0x132e0d881750ede 0xd02266c2e50061 0xff446a44cf85ca 0x13c66c087de89b7) (w 0x3212282c095019d 0xdf2284c2b30ac2 0xfb42e1437d803e 0x15c44bb43ed87ae))) (q (q (w 0x3642fa8d7e8a33 0x14fe2b28b2a8a6b 0x150669b8bc70381 0xefa076c59101d9) (w 0x10144a3454f872a 0x154e0538db8880b 0x348a08ac11517f1 0x1643a341a5834a)) (q (w 0x2e822b4c4310972 0xc8c334456d863a 0x14ec1d085388b0b 0x14e62f789b88743) (w 0x8fc38481850e1d 0x19143e185cc830b 0xeca2c7c57b0b52 0x25e428f40e381c6))))) (q (q (q (q (w 0x251a2cbc5f50956 0x7cc2e045b78b56 0x1d6a0f9c54d0a8e 0x14e623489f70a72) (w 0x16621880591231 0xfc40a7801d07a1 0xfc610b852703a2 0x197c2f885ef0f45)) (q (w 0x170e1cd8ad08b7b 0x173e38689cb04c5 0x25744528a4b1af1 0x25744528e008bbb) (w 0xa1617882848bbf 0x23cc44b88ef08c9 0x188e03d86a68bfb 0x6c40e381d119e9))) (q (q (w 0x19a60ae8a448c73 0xac4337c6a10a7d 0x164c29346778c62 0x69610881a48a4f) (w 0x4ee0ae83970275 0x1312022c04517b1 0x25f2262c61b0a2e 0x1a162898cfb02ba)) (q (w 0x35e434283730309 0x3843314185847e 0x1a162708bc281c3 0x34f2348c3151af9) (w 0x1982354c58f15d6 0xd8c16a83091386 0x15ec35481fd06ca 0x30ec59a46a98c8a)))) (q (q (q (w 0x1f4c3b483ba8d5f 0x1b0626387368d73 0x230c3d885ef17ad 0x318a361c57b0b96) (w 0x91e1238c9908a6 0x1dfa364c1f7036d 0x192c54046cf8bf2 0x1cd439886fb179a)) (q (w 0x5745ab86ae8da3 0x1abe59a879f0e3e 0x99a220c4411069 0x132e24784cb1552) (w 0x2832369c4e718f5 0x1b2236ac71f0f32 0xb142f685eb03a6 0x1b761cd83c08d93))) (q (q (w 0x14a429683f506f9 0x180426c4147828e 0xdf6316855b0c82 0x1b7e25c844b17bd) (w 0x34e25c80d309f5 0x329204ec09d059d 0x1b8646181b10af2 0x1a343f386d50fc1)) (q (w 0x22141cc80708dab 0x18c4065812a80e3 0xe8636883a08dcb 0x16f2368c97b116a) (w 0xb545d946b98d72 0x175610585d48dcf 0x30b2374c5f51345 0x12407146ed8c36)))))))) (q (q (q (q (q (q (w 0x155428b84850a92 0x672242c62d093a 0x1262a385490092 0x6761108b171051) (w 0x2fc2110c1b504a9 0x1a6c0ce46f796e6 0x185414c8490833b 0x1c161b48a328533)) (q (w 0x13ea1e9c3d30d1d 0x5ca347c4e50846 0x31ea0b9c5170ab2 0x31c1514559864a) (w 0x1d2a383c63704a2 0x13842d988851b26 0xdb61b687b08e1b 0x59a38ec93f0b95))) (q (q (w 0x27344f841678c8a 0x23cc3c186c7015a 0x22944ff47258ef2 0x7dc2e04731912e) (w 0x16a41b685cc8e67 0x8c1fb838a86db 0x15ec0cb8d7e8b9b 0x65e44b88f306de)) (q (w 0x87203ec4e100f9 0x22a20e4c2c50392 0x5c41558561198e 0x45c5d7421d8286) (w 0x11445c4870c8e6b 0x148c442848706e6 0x225c4ee879917da 0x144c27087df0fc2)))) (q (q (q (w 0x3a39bcd6b072e 0xdc228870d06e6 0x2214567848717da 0x13841cb8737144a) (w 0x27a44ee87df112e 0x3e28987e10f32 0x112c53a84b91a4d 0x1f7c45288f311aa)) (q (w 0x138432287e511f2 0x32c646400f801e 0x18d41d58dcc8e1b 0x15762ae83dc8e6f) (w 0x9d414887330a91 0x1d0e12486350952 0x92413a82950d79 0x2acc0fb82a68d7b))) (q (q (w 0x1d0a3a2c63502ea 0xb141ee83b30f8e 0x18d43d582a70832 0x1c31482490a2e) (w 0x26422e84590c1e 0x9d23a1c45f0136 0x1d1e12482c50522 0xe2c2aec55d0b45)) (q (w 0x9ac296852907ea 0x18d42548afd05ee 0x6cc00286290a2e 0x26c22e84590c1e) (w 0x1d0c2a4445988be 0x18d404c84590e8e 0xeca04cc6290a2e 0x2aa406383dd0f8e))))) (q (q (q (q (w 0x1eac2a482a70832 0x185c1668655000e 0x18d428b82490132 0x157222cc1b50c52) (w 0x1634296852907ea 0x2c404a8afd04da 0x195416684590d7a 0x185c16786530592)) (q (w 0x145c31a81b30132 0x28aa04cc6290492 0x6dc0a4852903a6 0x264314851702ea) (w 0x14a42ca87328593 0xa9c15181b704da 0x18a412480950e8a 0x15243d584190132))) (q (q (w 0x9b631a85170592 0x52429481d304f1 0x19441ee41d38c52 0xf1c10b42cf9062) (w 0x185c167865707b2 0x1d14063809b0766 0x9b40e981b7104e 0xb243d585490832)) (q (w 0x145c31a80070132 0x2bd2003c6290492 0x18a40a685510b1a 0x163439b80088133) (w 0x5240e9852d004e 0x1c31482490a2e 0x1eac1568aa48137 0x92428b863502f2)))) (q (q (q (w 0x262063c0070012 0x92428b80c7055a 0x31e3148c128133 0x115c034852707b9) (w 0x11c15382cd0c2e 0x18a412485450766 0x145c31980c7036e 0x1a62dc86350132)) (q (w 0x5e4063c14d0011 0x9b6523800883a7 0x15340e9c17903a6 0x26428b800700d2) (w 0x53413640698c6a 0x74c2a4426d8012 0x18d404c80070a2e 0x11c3a28aa883a7))) (q (q (w 0x145c13681790f56 0x74c04c80070492 0x1cdc2a880088133 0x145c0e9809900d2) (w 0x1c1364069800e 0xec46e640998a2e 0x16e42d141d38c6a 0x9e429483dd05ee)) (q (w 0x240138b95070e 0x14b2013c6290a2e 0x6dc47b8027018e 0x15342a381750136) (w 0x1c31482490c6a 0x145c03481d30132 0x209c33685a2804f 0x116c0db861702ea)))))) (q (q (q (q (w 0xe1c13c83dd11ee 0x53429685290b1a 0x92431a809b0012 0x74c04c80070c52) (w 0x9c1d683a90a2e 0x116c488400780d2 0x202c17587fa804f 0x195c1ed85c080d3)) (q (w 0x26e31a843a8133 0x373c17981491691 0x33457740c78c52 0xc4c3ff40cd8012) (w 0x1e2aa800684db 0x307a13cc44b0509 0x274a164c3fb07ee 0x20244fc8b090e7e))) (q (q (w 0x2d3404142cd8ffa 0xb362d387f5059a 0x16446f687a101d9 0x14042578d1481db) (w 0xefa167cd1309fe 0x1034201858b06e6 0x37f435842f78dfa 0x114c4a382f70806)) (q (w 0x2414243848108a2 0x1c0c37f8d0f0f4a 0xbde45a8683130e 0xd02189c5fb08d5) (w 0xf6618a82eb0d7e 0x20c219ac6190669 0x2cc25343f78c42 0x100e15d851887f7)))) (q (q (w 0x36a095c6310255 0xcb406340db8656 0x2063108080818f 0x1b2213dc61b04f5) (w 0x8fc0de432b8392 0x9fe352827e837b 0x17f21f6c3f507d9 0x18843e4440d86de)) (w 0x1ae310806a8877 0x9121dcc61f0771 0x2458c6a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289377796),(3,127008962437301),(5,92914571714625),(7,14130768967046565470295),(8,16979255381),(9,139103724535895),(12,62871669684270893737582734),(16,98967322140813),(18,92914571714612),(19,76473634987712128990503090),(22,252559415383350816358554460169),(24,436884902009806879),(25,9335079439123485098071),(26,71946534327728328561881216470743367720),(32,963883583378350217),(34,609136625549358428175966994583),(36,609138438975003871658649239729),(39,8707908163813708112085),(43,591805161882311353947127013526),(44,37783101282034714451451974),(45,14094443003379419758654),(46,69822882502617717389164677),(49,4638889877529462299552326303376174970816561193),(51,12654930343813439741990),(52,16913006653),(53,5192923327529889708911492072898728),(54,62870636594538024132477063),(55,37222724788103240020365959704943403144),(56,56826586140753354088953917465688203268),(57,3023159),(58,115465624150921100168511526),(59,127006949040225),(60,436896998315261972),(61,9334881263145949929620),(62,15238595925285077114912),(64,76473450461726243993059496),(68,756683909819277361),(69,250084442072927238925756735520),(70,4612122915425703501879),(72,37783433354953239219109968),(73,40878608940755437874414784485063458950),(75,108312298430598),(76,9298289548613519884462),(77,8523251546600273862791),(78,74357940935338842264133787),(79,29319919527919614859722784),(82,14942191485018731257860),(93,348491185552484628286462855087042275360918),(99,1031430430359216309),(102,69823399011459478643163268),(105,37783433305411993446514748),(106,391851654179627039),(107,12101519029247312207942),(108,30528992889953937791459348),(109,9334921798841399500947),(110,8855477612801408032937),(111,1396146124611772457),(112,14020088513049064120347),(113,633893310308999296356407574662),(114,1085495065894158390),(115,76473671867692776733450424),(116,8523265057949247438998),(117,1843284),(118,626471413245770012429454573768),(120,704596),(121,1153055660529090729),(122,9335137995816192090209),(128,1153056759906574505),(129,250083535267882063511752671273),(138,1585320401457192977),(142,4169459609948045778975),(144,3984960646211910934569),(149,869295345343127702),(152,13134536697924534214661),(155,37783101282031965672456265),(156,71946493673769882459112421467768373254),(157,31133049917338539434254358),(163,5111771407403501709985381642215557),(165,1531274456545656883),(168,1153055660529082537),(171,102770058275970783923052564),(173,8620331124837915842704693195817036),(176,4501501006575768625199),(177,250093207855174734044971270217),(178,17531416839961858464342022),(179,563003286043926560),(180,68628332336953563078063060272816922694),(182,76473450461726244798365864),(183,1040449173949063318),(185,1040457422433755271),(187,1040457421494280327),(189,626466878703895664964817256502),(193,4612194981816908365865),(194,255046176163273525740431646761),(195,9335137996365947904184),(197,34156249905595844747378692),(198,1744992),(199,69823804974946435258982551),(203,126035128889805807785943060),(204,7342659926432953974919),(205,15385071001765033975876),(206,1139543212245393585),(209,6003845798770920023015486570676228),(210,279807697917532493240246542368),(215,53330676457503),(221,1819489987679658030),(222,886454532439467932373360123908),(223,68725986828343),(224,108202661339699891323461673),(225,611612505554079163135789801636),(228,12819341489),(230,34156213124710336557350944),(233,8560329705974398378119),(234,13429734148748914237484),(237,10957829906074121445417),(238,9664471073),(239,4501501001627026997318),(240,3579060199205053571094),(242,12986944728737795022865),(243,11363757328498919055401),(246,131957435982001),(248,77380587377133459648290849),(249,74357793388417197140459718),(253,9445602261634590695569),(256,1992383480595245744132),(260,49183525110511960124471845369342377988),(265,4169450589554852831249),(267,623995533130310267332200071364),(268,33852284393686771224117264),(270,1040432131384615045),(271,106115355779217),(272,819754100241850514),(276,13208377720165559099433),(277,132504104681649),(279,563017030140698686),(283,12416639028),(290,4888635188482085900506085136416934),(291,4501446954581060010003),(300,12581143367518601535526),(303,40877614983828106289944744062851145801),(307,71939646596753318401589398),(310,16980295892),(312,846777897163456660),(316,562997787881807922),(317,9445872508951536042152),(319,72846082535910472374550687),(322,562996688168853554),(323,9445872508950931742894),(324,1139543209829441713),(325,73751411801025943365296276),(331,37783433305410893599178784),(332,74357129229051205103542439),(333,562997787881906196),(334,855785096552431766),(338,68915856092016416312770710),(346,1139538263839088821),(351,1540282755446136851),(352,5132046388459337620980700883853454),(353,106113677393950),(355,99136086609449551411879943),(356,127008962617485),(357,12101501001654058950673),(358,2676414768330436041903656266501253601455513670),(359,7139717694815128776633433838682144),(360,37782695435645196773670965),(366,14906410399175895490592),(371,11843318662559812943920),(377,106115557138606),(379,562200971036788620874247733978734998700076),(384,1585320400316342304),(385,138551351550132),(386,138551351550127),(387,4612235516962065334352),(389,1441187618040913952),(390,11806479192865621934111),(392,633901773084911521688450408616),(393,25692699239116721896062996),(399,5838921759),(403,139100905971886),(405,9445818460806795747517),(409,105015642783903),(410,139103724642473),(411,1076465876877131958),(412,3023189),(414,9445872508950931841197),(415,8523301086745326813319),(418,103916332499109),(421,1085469776657350801),(425,508963389050642505),(426,15237519568273140015145),(428,77682560577619534850367654),(429,58337607596435821894566047),(437,1103486374659940518),(438,4169450606049742061616),(444,27808430166968156451012616),(445,30225949719762040749342724),(446,9445818464106874077281),(447,574464631308591724591334948998),(460,123625283051928447866822660),(464,520010941900190010312086240899802986020936),(466,14462706768234515324934),(467,8523328117690751852689),(471,31133566480215799031472148),(476,69521647298005276479103144),(477,13134568225872584286281),(478,574474000741979680196294533256),(481,1441187617906696224),(485,222105711386670),(489,115465919339359775612452942),(490,224306412503116),(492,563000535318716464),(496,4612235513113841639501),(500,16980386006),(502,72846340956972236466946222),(504,2810226050486519311394213848618445100086001829),(505,1153060606586691772),(507,9335097462319832735945),(508,30528513261094473547677716),(509,8560320691626237665413),(510,508963389251969097),(511,9445602264933327044641),(512,1787976884513071108),(513,1085473624411111560),(514,28715308972093318854197292),(516,8032705816200455032851036486418441),(518,15385039471619370197028),(519,77380329298378805495791800),(521,4949502224636011730346007116497096),(523,2072801),(530,279803768023152502811975254024),(531,1387155418501275701),(533,37782437136186119910039598),(534,34156213174251582665654304),(538,15385039458423888322601),(539,13577312605487772336145),(541,5192923331761462132468469508546741),(542,124825649622825273462874167),(543,72846082621492610465308804),(544,77380587593332631518183569),(548,9076766467046702309459),(554,1153055660596191401),(563,28413151353713249686683668),(566,37782658488111104241606697),(572,73753035317191154666340501),(575,9445872508950931792053),(578,633897239723808981262551138464),(580,37783433305411993916112928),(592,1139516821416157343),(596,41543324348218522390642658449754120375),(598,15053106167432971141196),(600,37783101282017120587538480),(602,37480722248663321169739820),(603,13577312605488041173069),(607,1085473625350774944),(610,127008962543780),(612,563010433071112245),(613,594281345077884325831166582950),(614,563003284097769503),(615,11806479192865823432752),(617,138553499295956),(619,1992383480595044417540),(620,1071984270166999137),(621,508963389251969108),(632,210564866121781),(635,4612122903329062166566),(642,963857191810539654),(644,1040432130579267720),(650,4989997707412427948009163727216772),(661,1062977070777794724),(663,959367338091946117),(664,633901773675207332047424520352),(666,102762421292392473237463060),(667,77380255475351715889053792),(668,309517654545131344502293037076),(671,1153056760712175800),(672,255046176679795871702692831273),(673,37783433354935644281241632),(677,1071984270166769830),(679,12101528027100852330564),(681,1787975784867209222),(684,33249039131134951086620703),(689,69823804916390844010201257),(692,37783101282034715055530057),(694,210014103363639),(697,11363685274753373192237),(698,9335137994715539505336),(706,309519165997544756919293919287),(710,604184865318429938479321612437),(711,4612194981816908087344),(715,881490688558545325553915420740),(719,609140250592629665003423842452),(722,633901471333153050184327233708),(725,13208377720165357969481),(731,59485244978705468047328414006407184428),(734,114852565035852490252918857),(737,255041340828965986292243947524),(742,116561655931021),(743,37782326446705681499455508),(746,13577312604387119833129),(750,126035128835757662777286697),(751,15385147558008749203492),(752,77682782100701645718757512),(755,1724914395572043808),(767,8389304373),(785,5213173547064266558391782328311956),(787,8449599694789079015572),(793,8892375605650314944687),(796,9445818460808271995045),(797,3514711),(799,67103315980377507874783391),(803,126035128804232467466305562),(804,1711436585125773371),(807,8818584118607547416748),(818,1711436585126035516),(819,4612235516961259929653),(820,11437445226701668032534),(823,1108018014853800120),(826,623994323909329235074650570885),(827,132506520658103),(831,1153060608667254972),(832,5132068673496845767985539390603436),(833,3383639),(834,4612122918174616682528),(835,12101455965657785245703),(839,1585320401323024457),(840,37783101291024319842279472),(846,28412966863738020437499911),(852,633883637574033570398586331237),(853,626467786025566774630070681732),(854,216055242866692),(855,4058747622507218919465),(856,218254266122244),(857,4612100396326377136148),(858,8523224525002106986646),(859,222652312633348),(860,37782916823603376103792713),(861,224851335888900),(864,37782732347147742702280745),(865,37783101322569310590861380),(866,41875631369449486008200261808541991044),(867,3547445),(869,70124818818631641123307656),(870,3318025),(871,12544240884268099248179),(872,68623687467059436676054417600586285128),(873,4058720589364582416415),(874,4501501006573151379494),(877,3350807),(878,12101528023251822903303),(879,37782510954693660795731988),(880,22290487167475501496618226698650834957497245859920),(881,1071984270166614182),(882,968380035039117471),(883,77380144655278987543715901),(884,1715930838434734148),(885,139104395649193),(886,140752992379064),(889,1603349094557589540),(890,3481897),(891,108210298300759652438523911),(892,3547433),(893,216060075294796),(894,222657145061452),(895,217707194990636),(896,66498779337646440900370566),(897,224854020571180),(898,12544222866021097775177),(899,968375087236694163),(901,4612194981814492127285),(902,69823399011459478643351711),(905,2140029502323630850052),(906,34155880939180379420876841),(908,9003051565391755419781),(910,1616854396015837264),(911,3547447),(914,1589824000480477237),(917,3547457),(918,1139545961829695657),(919,604183654732200676539210301572),(920,15385147566807593812028),(921,131957436039359),(922,563017030140936257),(923,8560329705973458854023),(928,3481929),(933,217709342736460),(934,103366375415941),(935,1860048775423967270),(939,9002839869819446468756),(940,74357793388417197140197542),(942,1720443782971269151),(944,9076874545743393079471),(946,9076626847213997645974),(948,3449189),(950,9445872477612233072813),(951,8523251547150365327510),(952,139104396042424),(954,15385039458423552778281),(959,12544240884268099321929),(960,15348082927576656674823),(963,4612194980714644938793),(965,4612122897831168360479),(970,309519165776170312837313724457),(973,3481959),(985,6896653167013176954001666823831620),(986,3481969),(987,8560329705973257527465),(990,1860053722890649650),(1000,9297595910147929612343),(1005,1153056760107802793),(1006,73751264213560905203613829),(1013,86871083065377),(1015,900799097895395409),(1031,131957435982015),(1032,7121262956101197283358),(1034,117658348167263),(1036,13245226163519336554518),(1045,1843272),(1047,34155881083312062117519425),(1056,37783433323421443952287804),(1069,1724930340168572998),(1083,4612194981814827728934),(1086,31133566511758590756855830),(1088,14094753691269427855407),(1089,604172774658092074357392523412),(1091,9445818463007429484711),(1093,210015110283326),(1094,562997787881824287),(1095,1540282755446382614),(1096,3468280652822214918176),(1097,210013029818430),(1099,3416421),(1100,34156213174253781957345348),(1101,42540245369819033059736523455644205224),(1102,31133308234815862963617800),(1104,3383607),(1105,309521885785499995704404811836),(1106,3416445),(1108,100617461989524),(1114,3383679),(1115,3137917),(1116,563003286044000309),(1117,4612077878328374501407),(1119,47834460512287),(1121,37783433377478385121067088),(1122,8855464086055177527368),(1124,194071185047614),(1125,141295566454848),(1127,106115691282591),(1128,1612349146651205702),(1129,1646676),(1130,688200),(1131,786504),(1133,3121473),(1134,33854018585810625662386222),(1135,29319919505397767626555414),(1136,3137889),(1137,36876406926330942429200416),(1138,1544781406935744532),(1139,13577871053491706396720),(1140,4501428928088392564768),(1142,31133418915280305019871273),(1145,3416405),(1146,29319919527918515348176916),(1148,3514721),(1150,1445708813008764960),(1151,240188780329896536974230421536),(1153,12415664168),(1154,210015110414430),(1155,9335137994715539505340),(1156,3449173),(1157,25692699239112873404039188),(1162,1612356294147891270),(1165,14020088513050473570349),(1166,549495783079452719),(1167,210015110414398),(1171,1720443783441031223),(1172,15680241428790008881193),(1173,37783101291024319976439840),(1174,4612194981816908087334),(1175,2398346975799809458208),(1178,106115355779241),(1179,1126026915805282482),(1180,1603372184301789285),(1182,1724940787072729168),(1184,8892375605650314879073),(1187,3320765255823988736044),(1188,117110136283270),(1189,74356280539203979342659716),(1190,9445872513898734166197),(1191,42041541452770861791971978035911262340),(1194,42041541452770861791971978035911262343),(1198,3416373),(1199,30528992813381748808515604),(1203,8781695141206178586793),(1204,824246153117745284),(1205,1711436585461653596),(1206,4058707070319363227680),(1208,29319845709414273399390228),(1209,3514709),(1210,14020088513049064480837),(1213,3383655),(1215,210013231210558),(1219,222105241501740),(1220,4612194985664729186352),(1222,4612194985665198800944),(1223,8523301086745796616327),(1225,34156213174246084167983177),(1228,141298586280021),(1230,7932928714643804045462),(1231,72845197092194933510815880),(1232,3121461),(1234,37783433282875301464260644),(1235,1441205211435073591),(1236,2398346975800010735636),(1237,208915598680117),(1238,208915598639164),(1239,131957436039345),(1240,74355948497810652302508182),(1241,12415582260),(1246,9002857885867559002276),(1247,1724931989905834064),(1248,8560320698775009566884),(1250,4949482416688578056022604863799428),(1251,563003283292438564),(1252,1540284404713799750),(1256,4612122918174146879519),(1258,86867928686625),(1260,29319845686892426971840520),(1262,3449175),(1264,36876406926329292692013126),(1268,3449161),(1269,29319919527915765965029384),(1270,255044968012293734397047472136),(1271,4501428926438655279142),(1272,1531277205324841013),(1273,12987016787981436002336),(1274,86867257516055),(1276,109960826789897),(1277,3320765255821304053764),(1280,15385147558010427047996),(1281,810742502202318997),(1285,9335097462319832735908),(1288,13134536697924198768681),(1289,4501442454832206561312),(1291,29319845686892427106353184),(1292,279804977834523939713378205728),(1294,3579051200253008281620),(1295,89464680070542517336350758),(1296,9002857885867424759941),(1301,103366375415972),(1302,104465887043734),(1303,9335097462319832473764),(1307,1540284404713824326),(1310,3579082729299630407712),(1311,117111814414470),(1313,945823066384058867567972327468),(1318,75566940623001156706558099),(1320,9335137999664684073136),(1321,1477295585937137734),(1322,14020088513050473963612),(1324,4612194980717128245321),(1326,4501514520122959978537),(1327,140753059111093),(1328,1715922041267961924),(1331,9445602263833815277713),(1335,1724929240522702916),(1341,37782363340203724858834988),(1342,562996688168910868),(1344,1720442135448969310),(1345,33853944789819433645621292),(1347,4612194978517433884692),(1348,1099010815733539000),(1349,105565935476894),(1350,127008962560166),(1351,117658348609669),(1352,1607853794636169276),(1353,1135007166018068534),(1354,118209782145156),(1355,126035128889805808591347748),(1356,188574633541694),(1359,33249260460539738727956502),(1360,73752887558569537844977832),(1363,846777897162416149),(1364,131957435981998),(1365,4095641104608263618604),(1366,74357940746170613403664532),(1367,15237474527328594370598),(1368,127008961830981),(1370,4612194981816907989030),(1373,1612350795918647366),(1376,77380144655277889709932703),(1378,37782510945686460199043127),(1381,3481957),(1384,3136320334185749331972),(1385,77380144655277889710121120),(1388,12101573072442572177416),(1389,9076843046387410083975),(1390,563009332888379445),(1391,9445872513900143747260),(1392,228706606759998),(1393,1022420481855627428),(1395,1022418282630906004),(1398,1085473625753428145),(1399,8523224525002509566087),(1400,9445818439364641202336),(1401,1711436586065502273),(1402,8449437547608159715461),(1403,140752857784489),(1404,1612349146651205670),(1405,8523251547150365376687),(1409,5829734125080100216854),(1410,8855301943827497287845),(1411,609140250887782074883392061588),(1412,131951059410985),(1414,562997787881865236),(1415,77379554359465331444252831),(1416,14228299911),(1417,104465887043719),(1418,4169428086951623770150),(1419,139101174472878),(1420,77380587633871624093442221),(1422,77380144655275690485457056),(1424,1720443782971244575),(1425,125355601207437),(1426,7221379674953011468425913254453316),(1428,1032498819066746063026261762116),(1434,13208364209366676987945),(1437,11806425149670160670752),(1439,436899197338763296),(1440,1396163717401862163),(1442,968380035039142047),(1443,193520556793888),(1445,3579082729299831341076),(1449,13208332681418425950249),(1450,1720435537305067551),(1453,9076667383459068944534),(1454,3579091735398031032340),(1455,13134644792563942072388),(1456,1711436585461653564),(1457,37783101282034714451525705),(1460,9445872508950931742893),(1461,1139516820879220884),(1462,1139542110049312935),(1464,1878069770868924493),(1470,1139516820879220900),(1474,945814603091556729632995000364),(1476,1612345298225651719),(1480,14020088513049668231213),(1481,1441220604597854240),(1482,108312969494662),(1485,7932969250889076744342),(1489,33853944789827131569438764),(1491,11363649242107862130708),(1493,29319919473868721810046984),(1494,208919893876828),(1497,77380144655278989489987729),(1498,12618036865013211799574),(1501,42540427923887284501318277863484997820),(1503,8412562074958963245224),(1506,4612122918172804513823),(1507,2941239),(1508,1616826354777866278),(1509,222657614962764),(1510,217709812637772),(1516,609136625549358428175966994566),(1517,495449289687171103),(1519,29319919527918515347783700),(1520,115154353777909426801123369),(1521,194071990485086),(1522,4501501003276764282912),(1523,37783101291041914310328352),(1524,131957436063918),(1525,106397573627092320303743008),(1526,13134644785966536564809),(1527,139100503220336),(1530,14020088513050138124341),(1531,981902380739747991),(1533,4612194984565821636688),(1536,9445818463003670863953),(1537,29319919527919614859411478),(1538,131404995559591),(1539,34156213124709237045723168),(1540,250093207781356229803358027796),(1543,8376914969170095947767647966838828),(1547,1153055661200564408),(1551,129757876101316),(1553,100615985488004),(1554,1040457421293019271),(1555,609136019573626447386241253544),(1556,9260702425849270878240),(1557,130857387728993),(1561,1544791303614152742),(1564,1855527031841275912),(1567,34155954825252360077754390),(1568,12544240884268099248148),(1572,4612194980714980483113),(1575,73751743860435318383739014),(1578,1441205211435032629),(1580,27203967239142594794635270),(1584,869298094323679380),(1588,1616828004045307942),(1589,14093875475599671697463),(1593,2398355981899552522260),(1594,1135039063399170237),(1596,636377653200402804079133630633),(1597,4058720597062372016160),(1598,1153056760107901109),(1599,1441205211435089980),(1603,126035018141776923609833493),(1604,1139545961830088888),(1605,5497566629863914766368),(1606,8523224525002509721750),(1608,8449437548707872800916),(1610,9002857885317668872340),(1614,8523251547150365376678),(1616,7261914757906635710466344683380773),(1617,3320765255824324354092),(1618,604186074354943536044875022504),(1621,1040457421293019305),(1622,4612181467719021535264),(1623,1842018980395655174),(1624,15385147560759206117436),(1626,14020088513049064284205),(1627,12027736547755672788998),(1629,31133566520765789206003734),(1631,255046177048793809617839972374),(1634,13134536697925339783204),(1636,3579091735398031024148),(1637,9335097462319832539309),(1638,131957435777167),(1642,1860047126156558374),(1643,14093875484396838723671),(1644,1720443784515035223),(1645,1585335794821365792),(1650,1724911646188912676),(1652,1585320401323090000),(1657,11363649248705133223956),(1658,77380144848956866029813934),(1660,1616859344019447902),(1661,13134545706772720951337),(1662,15385147574503101579341),(1666,767606847874518221259964399634),(1667,7220817623877866079342033702862884),(1670,30830486416546749686530052),(1671,3505273228957730586668),(1672,1715907196317302832),(1675,1744982),(1677,13134568224772871266377),(1681,13577312605487772540976),(1682,14020088513049064120341),(1685,8560118009301034123397),(1687,1031427681043259561),(1690,1071983720276615337),(1691,11437445230550093045801),(1692,1720443784716410942),(1694,4612194981816908103728),(1695,841870561897736514734740119572),(1698,3800484172986658979881),(1700,5132068673496698176017452230082748),(1703,1396161518579933222),(1705,123708884181126),(1707,1842007985816510510),(1708,15237474527328594370622),(1709,11843273617766036873278),(1711,107598198429891477224464425),(1713,4169428084752130842656),(1714,309518561313305554164793163820),(1715,13208377720165559361609),(1716,108211478923908318638039113),(1717,4612181471017757761609),(1718,12987016787981905879113),(1719,13245325257006199382081),(1721,309521886043794948981476966473),(1722,4612194981816908169281),(1724,11363649245956354228265),(1727,12544240880419607224340),(1729,1720442134777831503),(1730,1540287703517159497),(1733,13134536697925339521029),(1735,210014103412795),(1736,9076653869361651925031),(1738,1711436585125765173),(1740,1720443784716410974),(1743,12986944723789992796192),(1744,222105711403052),(1745,15385147574503235821645),(1747,1612356293946564646),(1749,124825391327875845084078121),(1751,1612345298024652847),(1752,954875284611965065),(1753,1032498819066746063026261762121),(1754,107606942186586264648097828),(1755,1585388571379499040),(1759,14094852772111974023247),(1761,14020088513049668362285),(1764,7464233777429512374122667938791500),(1765,1720442135247331383),(1767,106115691372716),(1772,11363487112520941248532),(1773,224308627095628),(1775,10920963408737201324040),(1777,1783487578738401321),(1778,1783494178157273166),(1787,15385039471619370270793),(1789,9003096601389706879145),(1791,77379554359468630784540831),(1793,13134644792563807584292),(1794,1603338098971279396),(1795,12080291861),(1796,1040457421158785193),(1801,8523251547150365376681),(1804,15385048483766427336781),(1806,5704687637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116612887190011 0xabe6e782af1c25 0x18a470481451389 0x13a41e9445b8a2e) (w 0xf4e6ed87ad07aa 0x15c422fc6a118f9 0x1206273855888d7 0xa7a253c4291b3d)) (q (w 0x14b2154c2a91b9e 0x6da274c5570706 0x1466309824f1bf6 0x149e22588e51769) (w 0x3441de82b31c25 0x35fa296c005151e 0x16a436a45518896 0xecc0f9455782ba))) (q (q (w 0xfe61fc890a8ab3 0x157612482ab0fb9 0x9122c5c4bb0819 0x1022fdc1710ac6) (w 0x1b2c20c85630996 0x93c37187b7126a 0x17f60b882b30c26 0x2f641eb80030d89)) (q (w 0x378a310c51703e6 0xe6444746358802 0x242c38483770d06 0x112c34e8caf174e) (w 0x6ea1bbc12f047e 0x144466243998e2a 0x1d6c4798acb00c6 0x280a031c36f025e)))) (q (q (q (w 0x3162313c6270e02 0x11bc234844d089e 0x1a96124899c8cdb 0xb7235ec4bb10cd) (w 0x1e0c026872b0d6e 0x2b4235fc50313b2 0x1b262fa8bed1b16 0x2fb426185f50efd)) (q (w 0x328c36d8d048d97 0x17e4226844f07aa 0xc3c68886488db7 0x56429d42db85b6) (w 0x130c6b941598b5a 0x8b41a545ad8b0e 0xd2e26383d8845b 0xc6408884e71425))) (q (q (w 0x1f2324c64507b3 0x1f6390872911f2 0x17dc2fc881916a5 0x2b6c5ec47018276) (w 0x112c23240418082 0x1cd238cc4b90e2b 0x1d0e322873f89c2 0x1d165b88779094d)) (q (w 0x1d1e2118395142d 0x1d2618484c11425 0x146202ec13f00b9 0x17c41ec413f8c06) (w 0x1d4621185008a33 0x12f427d83e50cbd 0x1b6e36d877e87cb 0x1bea2eac5830ba9))))) (q (q (q (q (w 0x541bd46fb897a 0x5fe01f817e86f7 0x1dce17d869906bd 0x1a841af8aed06c5) (w 0x674550822a8f0b 0x67611882fb0c4a 0x1fda3c6c2f30fed 0xf9c4ba478f85f6)) (q (w 0x2b8c23c82708f33 0x130435e44798c56 0x11ec24d838c8d7b 0x37464e438d8c3a) (w 0x245454040dd82e2 0x27c42f8829688f7 0x140c3bc88f305e2 0x12fc40442978972))) (q (q (w 0xbec0ce8364897f 0x200444687f28f3f 0x1e7c40587f911aa 0x1e1446787fd092e) (w 0x202415b86a1163a 0xd1225fc7f7097e 0xf3c4cf840303de 0xd8c1b282c50656)) (q (w 0x15bc35082bb0462 0xcc42ca8cf483df 0x32d2195c34d119e 0x9e2198c1e71342) (w 0x2004136880b047e 0x19dc3fc8463092e 0x20243fe84bf100a 0xc74104427991aa)))) (q (q (q (w 0x76c4f78247015e 0x4bc0ae8513075e 0x2f8c6744209847e 0xb441d18cb7080e) (w 0xcc434e87390412 0x12e4225823f06ee 0x173a104c4e10c8a 0xac45698e0705aa)) (q (w 0x202c25c82090ff2 0x118c24b880104da 0x1fd413c812f11aa 0x12fc12b87fd03de) (w 0x7be46b88090d42 0x1c4a104c4e10dbd 0xbbc16f81e30072 0x300c05380af1426))) (q (q (w 0x28f43228685195a 0x12e422584e10412 0x2004136880b03c7 0x126c3ff849711ae) (w 0x91e0f7810b0ffa 0x318213cc4971001 0x82434280a105aa 0x235c305880b0972)) (q (w 0x31f440087ff04da 0x1ff42b784970936 0x42c12387f70d42 0x22e20f7c80903de) (w 0x2bc43fb420989ce 0xd162ff87f6848f 0x35921a6c0131001 0x112c4354377897a)))))) (q (q (q (q (q (w 0x12e4218856911ea 0xf3e24c86a68747 0x1702201c8b519b1 0xe142d144078d42) (w 0x145c30d84c50a52 0x268413244bf8aaa 0x53c25f456f97ea 0x133c46d8bf4897f)) (q (w 0x1a1634c8c7c899f 0x9ea12ac255004d 0x1242f5469d81da 0x10fe014843e8093) (w 0x1a72173c2e70691 0x3d607a816d0c36 0x2bdc2ed813f0bf5 0x145c2aa86330566))) (q (q (w 0x5e40cc8c24827f 0x17fc3a180f08333 0x5ba34ec7f71016 0x26452646df831e) (w 0x6c428b861b0c5a 0x12fe00384bf0366 0x13622d1c5a31949 0x1c4e2aa8517199a)) (q (w 0x20a222c4150889 0x145c26c84450e26 0x1a72389c4f30aaa 0x125c136469d800e) (w 0x1b7a3c2c69d0e73 0xacc0b88cab0996 0x132a3d0c5550a2e 0x1fbc2e844cb980a)))) (q (q (q (w 0xc241a387270f6a 0x22435a876f13aa 0x122e49b87130916 0x28bc2bc866b0472) (w 0x2e5400f80230a52 0xcec26c85a70c36 0x13cc24f81d30dda 0x1e84003894f000a)) (q (w 0x1c9e28b85550d3a 0x8400e8b050915 0x13142bc859d0cd6 0x253c14c8727183e) (w 0x7cc0ba83d7083a 0x1bb424f84cb0a9a 0x13642d384f30c5a 0x1a7419d85550a2e))) (q (q (w 0x19f2245c0070f42 0x23e417382d51b6e 0x45c173c5d10f72 0x22638980890fde) (w 0x15e4010801d160a 0x169c30d8c1f098a 0x1c4a7833b09b2 0x145c2aa869d0f42)) (q (w 0x15e411c8088803b 0x7c0118529145e 0x183c22e801d172a 0x1074248894f0c7a) (w 0x7cc0ba829507ae 0x169c30d862d0a9a 0x1e8434e833b09b2 0x145c0e9848b000e))))) (q (q (q (q (w 0x41c4ea401d8aaa 0x129405d40218216 0xc6436940238212 0x2261738211101a) (w 0x10c440f811d1025 0x123401080230112 0xa3c328833b0c7a 0x15e42cd83dd004e)) (q (w 0x1ccc0d881f9194a 0x741d68c051552 0x13642d3861b0c5a 0x1e8434e85550a2e) (w 0x1e14136848b000e 0x763fc88090d3a 0x124c003834d0d39 0x3d200ec7f9003a))) (q (q (w 0x1a7400e86950dd6 0x241a00ec7f9000e 0x8600386eb0102 0x24da011c6770ff5) (w 0x74c5ca825108ba 0x3362040c5550a2e 0x74011408994de 0x743fd40238ff2)) (q (w 0x19d425f8008803b 0x101c55483d7184a 0x1bb434c85550a2e 0x6641d940bb8562) (w 0x5d42df81f7151a 0xac4249849b0176 0x1fc410988528177 0x37207ac82110ca)))) (q (q (q (w 0x47615885550bfa 0x10c42bc84e70121 0x14a43f984b90c8a 0x1b9407888090ffa) (w 0x202c23e84970102 0x168c0d98099042e 0x1c08e840707ae 0x145c26c87610c36)) (q (w 0x1bb434c862d0aaa 0x1fac0f140818562 0xf3404388d51002 0x1b141a8834f076e) (w 0x2fdc00282a10256 0x26430b808108c2 0x107c2d182170366 0x101c5f483d707b6))) (q (q (w 0x1c3fb862d0ec2 0x145c26c811d0176 0xac437686991016 0xfc2040c61b0aaa) (w 0xb441c184e90722 0x14cc39b88010012 0x202c00387f70a2e 0x1562043c61b0aaa)) (q (w 0x7440a783d70006 0x18b460f84c5042e 0x2662aa85170c36 0x2ec2798087093d) (w 0x1a6428b84d9023a 0x9442aa82b10dda 0x107414c40878102 0x21c265854d03e6))))))) (q (q (q (q (q (q (w 0x47405d80810ffe 0x1364011801d0562 0x1fe42aa85170c5a 0x8e2ff885e803b) (w 0x1c3fb833b1196 0x20615886ed0d46 0xf6c0d986571499 0x5e41d985a30012)) (q (w 0x15242a383850712 0x20424d80bb0132 0x155428b861b0c5a 0x1bb434c8677000e) (w 0x124c01140818562 0x1fdc19d88cb0102 0xac437686a3000e 0x21e24a88028103))) (q (q (w 0x21a05dc38707b9 0x17fc07a411d803a 0x14a42bc81cb0106 0x168c041c029003e) (w 0x106c1b3838b0b9a 0x354c04c83d70822 0x1fdc30d8499093a 0x15240bc8547000e)) (q (w 0x3d628b862d0aaa 0x168c49b81b30cad 0x2641eb83db08e6 0x145c30d849b147e) (w 0x14dc14680230aaa 0x146c29980f50d4e 0x1c3fb80810c36 0x15542a481790a8e)))) (q (q (q (w 0x1b1207ac5170c5a 0x105420f85a30106 0x186c31681f307ae 0xd9c3fb85550a2e) (w 0x126400380990b9a 0xfd42d14083893a 0x20c55481b1194a 0x145c30d849d0132)) (q (w 0x3d440180070aaa 0x1fe400e811d1016 0x1fe4003811d069a 0x5b402780208107) (w 0x145c34a859104f6 0x15ba010c0070aaa 0x2b74423404f8c8a 0x12a204cc7f7108a))) (q (q (w 0x381c02740f58caa 0x2643ff87f705ca 0x15e40938803092a 0x2040038c1f098a) (w 0x13e0c680211016 0x266294843f1135 0x141c28585d90909 0x3d208ec69f092a)) (q (w 0x10742a683dd0522 0x143c24280e30606 0x155428b861b0c5a 0x1fea071c003000e) (w 0x16e42f581fd0a86 0x155432186550176 0x2a3205dc0070fee 0x118414883db1aa6))))) (q (q (q (q (w 0xc0c05d893705a6 0x2a2401080e30216 0xc002824f0af2 0x27408e85930716) (w 0x1a7c04c8595036e 0x155424e8633000e 0x18b430d8517092a 0x19542518936813b)) (q (w 0x6dc127809d09aa 0x1a7c04c85950b26 0x18cc003861b093a 0x8c01085170aaa) (w 0x1c3fb818d009e 0x20c010880b0102 0x116200ec01d0ff2 0x4fc3d080dd0e6e))) (q (q (w 0x1fe400e82b31a6a 0x7630d85170aaa 0x1edc2a481ed0ac5 0x5c415985610c5a) (w 0x2a2c19f89688043 0x384c0b8805d038e 0xe3c1d340238c26 0x8c199823b151e)) (q (w 0x17041eb817106b2 0x8e30987611c26 0x13e157862302a5 0x130402ec8c909fd) (w 0x205a040c8150fd6 0x20442f88691176 0x4f419a87f71016 0x31404a804f1516)))) (q (q (q (w 0x69c4c7805f0012 0x1d840118d2b0342 0x18b424d81710b4e 0x125c0b78455093a) (w 0x843098e130612 0x13a011c2b30ac2 0x69c04a81c703d6 0xf2429680090a12)) (q (w 0x384c01189670756 0x125c0b780210c26 0xacc2b08455093a 0x203c2a4402182e2) (w 0x8e300836b0f6e 0xacc2b0862d0042 0x18b4011402182e2 0x8e0b882b30ac2))) (q (q (w 0x184c3db848f0dbd 0xacc316829f053a 0x3522027c56102e2 0x72454586a70b42) (w 0x18fc54a8d2b06b2 0x5c43168493092a 0x10741ed83d708aa 0x184c646860d0e66)) (q (w 0x13c0fb8aa90f6e 0x158400e80210046 0xd34353405f8566 0x11dc0e386808103) (w 0x1a9c040807b04e6 0x2664423407b893e 0x1ffc4cc88008107 0xd640e4807b0932)))))) (q (q (q (q (q (w 0x184c02f862d02e2 0xf5c55487b70c1a 0xacc02781f70e66 0x74010802308aa) (w 0x381c53e405f8ac2 0x202c3fb82e50896 0x158401184550d2e 0x133a03dc4990ffe)) (q (w 0x1ec437857b0c8a 0x202c0fe804f0612 0x8401184550d2e 0x1ee40287f70ac2) (w 0x2a2c0e783510109 0x54c162828a810b 0x31404a8085036e 0x69c01e80610012))) (q (q (w 0x5c402f8d2b0342 0x1ccc20f8be908aa 0x2aa43db8613191a 0x84011804f03ee) (w 0x17e1598561003a 0x11541ac807b0101 0x18b40b885610046 0x211400983ce80c3)) (q (w 0x1860308083108e 0xd640678095192a 0x18b40b8856108aa 0x84011804f0392) (w 0x6c3ab806080f7 0x3141de83331296 0x11540b8835900f6 0x8c0278047091e)))) (q (q (q (w 0x18b42b082b30042 0x64286812480c3 0x240628085055e 0x18469581a106fe) (w 0x13c22a81710566 0xecc20d841107ae 0x842b08023091e 0x259c13386e3008e)) (q (w 0x74159817100be 0x10c418340198ac2 0x6600c87f88043 0x15a409b83910891) (w 0x4da011c4b900b2 0x24f466c404f898e 0x17e15887fa80b3 0x235c00e804f1009))) (q (q (w 0x1254400844b09e6 0x22a2030c4990ffe 0x1254136407b824e 0x1264030880b0103) (w 0x17c439a40619012 0x2161968afa8107 0xd2410381ff059d 0x2562718111061a)) (q (w 0x1c3c56584b91b69 0x202a04cc71112e6 0x2004624809d8026 0x202400e880500be) (w 0x1fd43fc82ad0fee 0xb40ca40bb8032 0x1bc459d8347143e 0xb6108812f0e46))))) (q (q (q (q (w 0x1ff2067c4930ffd 0x38e1b780dd892e 0x25b2045c2110116 0x15f46d085b1179a) (w 0x3d4071852481eb 0x33c04582e10376 0x84409786b70d62 0x1ffa045c0a90146)) (q (w 0xb421a849301c6 0xab43fb80bb0a66 0x202402f801d100a 0x45c00c87f90fea) (w 0x14d2051c7f900be 0x1fd2031c7fd00c6 0x224c0b140bb8032 0x22d41ae84bb0612))) (q (q (w 0x14044fc8777043e 0x6cc17e84e71756 0xdbc34c80e903e2 0x225c04540e38ffa) (w 0xb4031808b809a 0xa9427387f71756 0x3bc00c862d0a66 0x201423e80f106de)) (q (w 0x125c3fe8431003a 0x2ec40482110ff2 0x2ec07187fb0222 0x74402847d01e2) (w 0x28c24b87fd0862 0x202a071c7f91012 0x20143fe80e30046 0x74316849701e2)))) (q (q (q (w 0x1ba2011c47d1012 0x1ff42de8b6306de 0x20142bd84b9092e 0x3a623e80f101c7) (w 0xb4031808b0849 0x14cc3fd82110222 0x124c3ff836f0c5a 0x4bc40484970ffa)) (q (w 0xb605d801d100a 0x139c280858b0ef1 0x4bc016869903e2 0x1ff424987ff0862) (w 0x2ec074880b092e 0x1fe440280a31012 0x14643fd402d803a 0x12ec17d84e702c6))) (q (q (w 0x1ffc01687f70e9a 0x125c3fe84310926 0x2a5440280e91016 0x20243fc801d0046) (w 0x1ffc1b78a1c8047 0x1fec08b80a11292 0x2d142188b0715de 0x20143f987fd0196)) (q (w 0x187c24b82490c5a 0x8447038062805b 0xd72031c7f70ff6 0xcbc58b86111632) (w 0x186403186990dca 0x6c407880e31016 0x1fcc06586b5092e 0x18b4011802d100a)))))))) (q (q (q (q (q (q (q (w 0x28c40487f9003a 0xbca011c0bb08fa 0xb6124874d010a 0x336444780390315) (w 0x2bc031c4e1146e 0x14e43b187df014e 0xfe2045c4b9152e 0x2b405dc0d90bea)) (q (w 0x264a06cc12f06de 0x12f425786fd0b5e 0x191452e8091130e 0xbbc16f84e10862) (w 0xcc405857b0f0e 0x1ff406c87ff1002 0x3d60858cda81d3 0x64404802301d1))) (q (q (w 0x3a600e8805003a 0x1ffc2bd844b0115 0xedc12b809d025e 0x202407488050936) (w 0x8c400408b803a 0x22e00c87f50116 0x138432287491625 0x202c39780b10012)) (q (w 0xcc124861f005a 0x24a43fd409d8936 0x1384280809d0efa 0x201440584310af6) (w 0x27624d80330ffa 0x10c1ad807f0fd5 0x2c8c0e38aef007a 0x2c45df8a2b0012)))) (q (q (q (w 0xb4042872f05e6 0xf608582490c3e 0x27401e81170ff5 0x1ff201ecd170fea) (w 0x1a9c2b48a5f0abe 0x1ffc13684e11016 0x10e01e8801100a 0x4440584e10745)) (q (w 0x231429c409d8ffe 0x112c008880b0972 0x1ffa074c85510a6 0x297c34c880b150e) (w 0x49c04e80e90abe 0x1cbc17980a11456 0x2004021802d010a 0x1fdc124861f007a))) (q (q (w 0x7405180230116 0x202403087f90032 0x202a00cc0611006 0xb600880238bfe) (w 0x126401ec3450ffd 0x642ad869f14be 0x1424a80d08087 0x10e02180618006)) (q (w 0x125403082ad0699 0x156c021880b1912 0x2002021c62d0032 0x26c030c05f1606) (w 0xa3c02180b70012 0x126424a87ff0526 0x10c06280608087 0x12543ff826d1016))))) (q (q (q (q (w 0x235a021c0b70932 0x1fd4030c80508da 0x63c40087ff0896 0x127440584950c02) (w 0x1fdc02187711512 0x126400e87f914be 0x200c00c855b0d3e 0x200422580608087)) (q (w 0x1fdc24c84950ffe 0x742ad869f14be 0x200c00c87711016 0x10c24a816f0fea) (w 0x32bc1e940439006 0x1a1c2d683131b7e 0x191424a88010896 0x1cf409785c50a66))) (q (q (w 0xb943ba87df0ec6 0xdbc02f80811016 0x7440287f70ffe 0x1a7c52f84990fea) (w 0xacc00c855b1006 0x10e3fc88d70086 0x17dc3e987691421 0x1343644061935a)) (q (w 0xdbc3a08acb078a 0x14242968152810b 0x11c1d483c9044e 0x15342fd8245191a) (w 0x5c40a886010c06 0x297c00e862d0566 0x11e00c855b0ff2 0x156c3fc8a5f0079)))) (q (q (q (w 0x186440580190c3a 0xdbc09780ba807b 0x201404dce070117 0x1fdc02387f5013b) (w 0x642ad87f914be 0x1ff424987ff003a 0x156c52f834c8147 0x28c40587f90032)) (q (w 0x2ee136880a8147 0x28c068c49b092e 0x2640308d788147 0x125c17287fd06de) (w 0x200402f812f0972 0x743fa880501e2 0xf460b80470086 0x1fe452f87f70146))) (q (q (w 0x1022030c0190ab6 0x1ac40d18201022e 0x1f4c04a87690262 0x1bc43b187790f02) (w 0x9942ef86630e46 0x17e42fb85f3025e 0x13041728d790486 0x297c3fb805f0a66)) (q (w 0x7440280a30ab6 0x18402180470fea 0x6401e87f9182e 0x290c1c982f6812b) (w 0xf9418788811b86 0x1914270888b0cc2 0x1d0447c87230fb2 0x1c444ae86c7116a)))))) (q (q (q (q (q (w 0x14cc04a87090e1e 0x7440280610b8a 0x305c02f82e50086 0x1fe452f87f7007a) (w 0x25605180190ab6 0x36fc24180391a19 0x1d8c3ef84e105a2 0x1acc2ef80a7015e)) (q (w 0x25446a84b90896 0x201402f812f05ca 0x10c00e85330fea 0x11c2ad8a5f0fee) (w 0x1fe400c803d182e 0x152a01cc0610146 0x2201ec5b9075a 0x13640e985db1a56))) (q (q (w 0xe402180190ab6 0x11e3fc82b30e0e 0xe4030c6a10ff5 0x242436740958032) (w 0x198c04c87d304ba 0x12e43fb82e5025e 0x28403d85228133 0x1da43bf8c410bea)) (q (w 0xbac33187d31212 0x10c25c87f90132 0x191404a87f506de 0x92410e80cc80f7) (w 0x1fe415981710e0e 0x1c3430980468133 0x2643fb84cd0fe6 0x1fe402182b302e2)))) (q (q (q (w 0x1ec4024047812a 0x1ff400e8801008e 0xe434a880b01e2 0x1a54405401d8032) (w 0x1ee00c8039008f 0x1914021873f0039 0x200200ec09500f6 0x254021873509c2)) (q (w 0xe434a880b0c8a 0x6600e84970032 0x76316855b08bd 0x255201cc00504a9) (w 0x2aa42e08bd907ae 0x14435f40438a2e 0x12ec41789d9089e 0x178203dc431022e))) (q (q (w 0x116c7048c79003e 0x155428b862d0fb6 0x49c672868a803f 0x145c61585290b4e) (w 0x18742bc857b100a 0x6411f86450ffe 0x1914270830709c2 0x235204ac2f10862)) (q (w 0x23cc47c8d6d0e2a 0xd9c34587df0fca 0x20146158c1f0b4e 0x13842bc857b0cba) (w 0x5403140998c8a 0x22d448482bf08ca 0x563e687d30d06 0x112c25c8a870cbe))))) (q (q (q (q (w 0x643fe849b0ffe 0x11e2031c64509c2 0x8403140a3828a 0x8632284e10132) (w 0x202c04cca591011 0x126c3fe83350d42 0x200c249880101e6 0x303a066c61d0932)) (q (w 0x25fc44985111a36 0x172444b88b509b2 0x1de43bb820d0b4e 0xc5428088ff18f6) (w 0x64218811709c2 0x1ff42b084931002 0x1fec24c88030936 0x202a074c7ff019a))) (q (q (w 0x3a44048c890e86 0x200431680cd0ff6 0x126440185610926 0x19cc63a40cd8ffe) (w 0x28c1c285290bae 0x145c6158e09028a 0x3cc2b080cd100a 0x1ffc30e84991006)) (q (w 0x124c04a8800819b 0x200c24d87fd0ac2 0xd204ac7ff0932 0x1cac09c834103ae) (w 0x7843f380370172 0x1fec18a8c6b09ee 0x202c04a88090d42 0x3343fb8013047e)))) (q (q (q (w 0x3cc40084991006 0x60400c85330926 0x6201ac7ff0c3a 0x6044818037837e) (w 0x202c0098d16812b 0x63415c87ff012a 0xbac01a40958ffe 0x49c68340cd812a)) (q (w 0x22d42888ae312fe 0x1de43bb84d9112e 0x14042d385b10b5e 0x10c408b82d918f6) (w 0x202418a84e1100a 0x1a5400988030146 0x20043fe849905aa 0x126c07980351016))) (q (q (w 0x158400c861d0926 0x28e3ff80cd012a 0x200c40480211015 0x200435186a1066a) (w 0x124c07980350ff6 0x25405187ff0c3a 0x1f342e38402806b 0x18c010866301a6)) (q (w 0x1914270808d03de 0x202c25c80191002 0x52010c035066a 0x1384543844b0972) (w 0x14741314015811a 0x1d7c3aa86c70f7a 0x381c2a882f10cce 0x201411f87f70896))))))) (q (q (q (q (q (q (w 0x1ff408087db0fee 0x18b4401849d0d46 0x191400c8561006a 0x8440083351016) (w 0x18e11f82848043 0x1fec01a800b1001 0xbac562400b8042 0xdc40140218972)) (q (w 0xe9201bc00b092a 0x1394006802f0d5a 0x284c4ec8971089e 0x14cc08b882f1432) (w 0xc54218836f08fa 0x202c3b888090032 0x7c40282b9006e 0x200c24b87fd08c6))) (q (q (w 0x2360058035092a 0x200c04685f1105d 0x202c3b88809092a 0x7c40282b9006e) (w 0x125c3fe803508c6 0x125440184bb0016 0x31ca00fc00b006a 0x8fc18a81171c0e)) (q (w 0x6400f87f7006a 0x7e00584951006 0xcd440580e30069 0x7c3fd84951006) (w 0x41a01bc8090016 0x15140fc837f0236 0x1ccc3f9848f091a 0x27440f98407135e)))) (q (q (q (w 0x30ac0a386c507ae 0x186c28b81730202 0x18b44048431006e 0x240c23185610032) (w 0x125440184b90302 0x1fec19a880b006a 0x2c24b87fd003e 0x1fa42198296806f)) (q (w 0x32b427387f30236 0x32c4570408d8216 0xd941b182d50612 0x169c1b78645011a) (w 0x19bc3fb837d100a 0xdc22f86a10462 0x202c40184970ffa 0x18b43fd8335092a))) (q (q (w 0x240c00580350ac2 0x1fda005c181003e 0x156c22f801f8136 0xd600587f50c5a) (w 0x112c01a804f1011 0xd604388d71002 0x155463e80630fed 0x18b440088050896)) (q (w 0x200c04386a30032 0x141c2424035806a 0x6413e862d0092 0xde37685550a2e) (w 0xd4024c0eb1005 0x1242318080806b 0xd601a880b1006 0x2ac4332404980d2))))) (q (q (q (q (w 0x62027c8a51402 0x84424c87ff0696 0x1fec405800b0fea 0x2e8a031c0351006) (w 0x198425988dd0356 0x13c6d18dbf1b96 0x1c8c34188b5114a 0x6428d85330e42)) (q (w 0x1b2027c6450896 0x110c2dc80930082 0x83c08587e9006e 0x13c1a0834303fa) (w 0x2c3fa827d0c5a 0x1254400869f093a 0x202400c83150aaa 0x22fc3f982eb0a2e))) (q (q (w 0x6403184951002 0x200c24c87ff0ff6 0x210201ac80b006a 0x125446b88010896) (w 0x1ffc02486451006 0x201440588030932 0xd64018417006a 0xde2bd836f0e61)) (q (w 0xe64a7803907b9 0x284a020cb250fed 0x139c1928049821e 0x102c04287d4809f) (w 0x15a45b186c30b7a 0x10c425c857b06de 0x12e400a896a80c7 0x1fcc222806c80d3)))) (q (q (q (w 0x23e418f838501ea 0x1f940fe8b09183e 0x16466c89890af2 0x2b6c2d384f309c2) (w 0xedc23e8c2b0126 0x155428b801904fa 0x1fd421885c50c5a 0x4a02cc0350016)) (q (w 0x4e316869918fa 0x202422f84c90fed 0x169c009880b00b2 0x1fec31685551856) (w 0x271c01a4059806a 0x8fc1db80331016 0x20143fb812f0032 0x1ffc00587f500b2))) (q (q (w 0x1b400e809880db 0x16440280331016 0xedc3fd800b0ffe 0x443e8401d806a) (w 0xd400c801d00b3 0x202403180f0803b 0x7401a800b0fea 0x1b600e8d1680c7)) (q (w 0x7c34c82b70621 0x202c28d800b0fea 0x18c03687ff0ff6 0x21606c87f4803f) (w 0x139c4fc81fb0fe5 0x1cf43bc84fb15b2 0x36ca046c431076e 0x1fdc15b808d05f6)))))) (q (q (q (q (q (w 0xdbc00f84ab010a 0x202c34c806d0ffe 0x2c3fa803500c6 0x10a00fc8090ff6) (w 0x6413e862d0b7e 0x239c29440638aaa 0x98456c81270312 0x1d6c36387410f6a)) (q (w 0x1b6218846f0ebe 0x1dc01382210eb1 0xc2cd8bd909a2 0xd9c3558c1f000a) (w 0x1fdc11f8e0700da 0x1a642498c7d01e2 0x13cc00c827d0c5a 0x20043fd800b0fea))) (q (q (w 0x145c30d8809003a 0x201461585a70aaa 0xe2558035003e 0xd42798d1709a5) (w 0xe00e8003000b 0x191425c86e11551 0x169c28b880b0c42 0xe2013c7ff1012)) (q (w 0x10c031859b036a 0x18b4013869900d6 0xedc3fd801904fa 0x186c00584311002) (w 0xd461585550a2e 0x202400f88050006 0x25c6274027803a 0x15e40838c1f06ae)))) (q (q (q (w 0x1fcc39981f90212 0x2aa4247848d1186 0x19144e883ad0762 0x31f415a880b0c42) (w 0x1ffc01384bb056e 0x30ac2d380031a2e 0x7c402861b0aaa 0x9f431688090862)) (q (w 0x1fec00580350032 0xe00e8801076e 0x1fdc005827b0045 0x124c3ff862d08be) (w 0xc2ad87fb0d42 0x1fd404e801d1002 0x2c316845f0fee 0x156c3fd84930ffe))) (q (q (w 0x7e00e88010006 0x1600f801d0009 0x1430c80ed0139 0x1fdc24987ff003e) (w 0x2004001855b08be 0x1fd431683b7003a 0x9e2001c7fb0016 0x1ff42af87fb0026)) (q (w 0xd9c04440058006 0x15e46158c1f0b4e 0x54034865f100a 0xc0f780190896) (w 0x202c25c87fb0c8a 0x1ff413c8035000a 0xe00188d50006 0x6400181bf0069))))) (q (q (q (q (w 0xc18a8018800b 0x563798bf48027 0x32c200ec1a50ff9 0x7e25c8b2905aa) (w 0x9e251847109a1 0x13bc252848f0211 0x11d41ee81f304da 0x6dc26285bf03f2)) (q (w 0x24dc1258269066e 0x332c279862d004e 0x20241088bdb0fe6 0x9f415e85170876) (w 0x1440586ed0676 0x2c00187f50aaa 0xd461585a70032 0x6941e387fc804f))) (q (q (w 0x2db408b84c5151a 0x2024013867d04d6 0x202c3fa83150876 0x155428b861b000a) (w 0xaf401a8c2b0b4e 0x2c00c827d0dda 0x193a013c0030676 0x30ac01386510ca6)) (q (w 0x1bb415e8ccb006a 0xcec005801904fa 0x1554002880b0006 0x9ac1f940278a2e) (w 0x9c2cd8a0b183e 0x6413e86ed057a 0x202c001833b0016 0x9e2aa8517000a)))) (q (q (q (w 0xd9c212804b0599 0x104c09381f90722 0x17040f98c1f0ffa 0x166c1fb8a0b0592) (w 0xcec279862d07ae 0x30ac2aa85170c36 0x1a544048211006a 0xc002880b004e)) (q (w 0xe2a01cc00b0fea 0x14405826d092e 0x18e08b81a48087 0xa402183810ffa) (w 0x1fd40018019062a 0xd461585a70016 0x125c4e0826c8053 0xc5401480630ffa))) (q (q (w 0x1a5440485550a2e 0x1fd4002880b004e 0x169c00c800b0006 0xa601c80351856) (w 0x5dc13684570c4d 0x7cc03187fd092e 0xc5431683db0b82 0x1a5440485550a2e)) (q (w 0x6400580030fea 0x131401a8c2b0b4e 0x307c2ce80270ce2 0x10e002880b0052) (w 0x15c1e8810b0039 0x1d640228bd9007e 0xf742df8419082a 0x1fcc01c80290086))))))))) (q (q (q (q (q (q (q (q (w 0x1a54404821117b6 0x155461585a7004e 0x1fd4402880b0a2e 0xcec01a827d0c5a) (w 0x6418a80050016 0x2941cc401d8006 0x40c21280a7015e 0xc5411f812f0116)) (q (w 0x45c50e402786de 0x1ec00140298862 0xd400587f50032 0x1ffc3fe801d06de) (w 0xc2c16c89468073 0x45c63f83c3094e 0x2c3fa87fd0d1e 0x25fc3bc87230ffe))) (q (q (w 0xd400980030fbe 0x19f403b805a8087 0x1f7c02184ab1776 0x4c2ad86190c5a) (w 0xd4002880b0d2a 0x14444a082868087 0x225c0cd851f0956 0x743ff836f006a)) (q (w 0x1a542ad87f70ffa 0x1440580391012 0x10c16a8c7e808b 0xd400180450e46) (w 0x10e01c88090026 0x88c33c83ef088d 0x178c2f2803d0c1a 0x13cc2dd888709b2)))) (q (q (q (w 0xf634a855b0c32 0x27a447c8beb0db5 0x45c1ef871f11e6 0x1f9c3ef87e10fca) (w 0x16e40dc868d07ba 0xf6426c81b70b4e 0x183432186510ca6 0xc9c143867b0956)) (q (w 0x1a540218579007a 0xe4404855b0026 0x186400c80030fee 0x741b7803504da) (w 0x202c3ff80110ffa 0x8440134013800a 0x95c15e87711012 0xd413e87ff0026))) (q (q (w 0x202c00c80030676 0x2c3fa87fd000a 0xcc68b4003803a 0x2c00e851b0006) (w 0x126c001c0051016 0x1ce4002880a8017 0x2952001c0030016 0x16261837514c2)) (q (w 0x65c70182d5154d 0x2e1b78897006e 0x1f9432f85850d19 0x25cc2b686450fae) (w 0x52009c755116a 0x1c3c3638acb0fb2 0x198200ac2e504ba 0x1fda00cc2ef0ae6))))) (q (q (q (q (w 0x22dc5b0401d8572 0xd62c08ca2804f 0x230c3e6842f0da1 0x144c2d4857b14aa) (w 0x29ec4b540378c8a 0x1c741d04039914a 0x360c01b84bd09ea 0x15ec32285131b32)) (q (w 0xcec48140378b52 0x10e15b87f6807b 0x181c65286390a51 0xc30d853f0aca) (w 0x15e4df8d98808b 0x16e0a482f904e5 0xde01b88b712d5 0x1202031c13512bd))) (q (q (w 0x17c45f240698b52 0x1b651087f680d7 0x1de1b1828906bd 0x1fda03dc4df0ea1) (w 0x9343fb4085945a 0x4140e4807e8113 0x22e479870480ff 0x1fda046c4f11b31)) (q (w 0x1a6c19e40938e9a 0x25e05e813a812b 0x1fda04cc13d0fed 0x9dc3fb409b84e6) (w 0x28e13a87f6813b 0x1fda052c2f90fed 0x2c43fb40cd84e2 0x2ce05987f68163)))) (q (q (q (w 0x1fda069c61f0fed 0x18ac3fb40d98c4a 0x3a631487f681c7 0x1fda075c1430fed) (w 0x9243fb40ed8556 0x3d612587f681e7 0x1fda080c1450fed 0x9ac3fb4103829a)) (q (w 0x41e13787f6820b 0x1fda084c2ff0fed 0x28ac3fb411d937a 0x4d62cf87f68257) (w 0x1fda09bca5f0fed 0x1db43fb41398f66 0x4fe19387f6827b 0x1fda0a1cb070fed))) (q (q (w 0x2bd43fb41458eca 0x52657187f6828f 0x1fda0a6cae70fed 0x2d6c3fb414f9652) (w 0x54e5cd87f682a3 0x1fda0b1cb6b0fed 0x2d143fb416d96fa 0x5c65b687f682df)) (q (w 0x1fda0b9c1fb0fed 0x25343fb41759626 0x5e664887f682ef 0x1fda0c4cb690fed) (w 0x2ab43fb418b8a5e 0x65644187f6831f 0x1fda0cbcd2f0fed 0x70c3fb4199856a)))))) (q (q (q (q (q (w 0x68e1dc87f68337 0x1fda0d3c47f0fed 0xfec3fb41ab850e 0x6d613f87f68367) (w 0x1fda063c0c70fed 0x25243fb41bb88d6 0x1e00387f68387 0x1fda0e3c2a90fed)) (q (w 0x15743fb41cb8d4a 0x7463cf87f6839f 0x1fda0e9c45f0fed 0x11e43fb41d78ee6) (w 0x6760ce87f683c7 0x1fda00fc01f0fed 0x1a143fb400b8016 0x11612b804483d7))) (q (q (w 0x218a02dc05b0fed 0xc844c341ed8006 0x1adc36c80c30636 0x17d429d40018002) (w 0xd543bb40c388d2 0xa0c2fb8b5283e7 0x2f465f41f792f6 0x46008880a817b)) (q (w 0x7e627383251629 0x55a0fdc4ed06a5 0x377a0abc95d11e6 0x17fc07841298252) (w 0x1dc2508ac083ff 0x9c69c40778d36 0x17cc6348da6804f 0x1b543cd8da68403)))) (q (q (q (w 0xc5436a420f8e36 0x12e435c421382ba 0x16ac6e442178af6 0x8865658e04843b) (w 0xde25c8217006d 0x85e27d88e116a9 0x83e0ae820f1a6d 0x234a08fc11f0369)) (q (w 0x2a540a941b588c6 0x88e2708be682a7 0x792017c02f0d75 0x10c463d41e58866) (w 0x1d7418c85e68473 0xee01d81648477 0x5961b48429077d 0x16da121c2e31351))) (q (q (w 0x154c33642459b5e 0x92e70e87fe8493 0xdbc0a785970271 0x2aea09cc89711e6) (w 0x8843ad424d99f2 0x1d2110cc4106de 0x1d62d4897b116a 0x94658b86990cfd)) (q (w 0x201c078835311a9 0x105c40184e70006 0x30a456f425588c6 0x12ac12a88090d36) (w 0x139c58b810f04a2 0x3322128c4171006 0x139c18487ff1c3a 0xcbc3f984171006))))) (q (q (q (q (w 0xcb41848251018e 0x373c2ce832f0fe6 0x225c67d813884a3 0x3004349413986de) (w 0x4e43bc87df09fa 0x12ac33d87f50c86 0x8ac04a85990e5a 0x16a411c40958c32)) (q (w 0x7c43fe80951012 0xc1588497100e 0x139c3ff826d0c6e 0x25640284171006) (w 0x3c40198d6317dd 0x105c4018003100e 0x7c446a83b708c6 0xac423184171006))) (q (q (w 0x2c5c1288699012a 0x373c194832d0612 0x2c82019c32f0fe6 0x201c4008803001e) (w 0xc2400184930932 0xcc405832f0fe6 0x824401400f900a 0xc2400780c70932)) (q (w 0xcc405832f0fe6 0xcc01180c6801f 0x25aa04ac00f0ffe 0x34e43ef88a5098e) (w 0x13b41cb84668273 0xc40384951002 0x826263836f1c3a 0x8243c681bb0345)))) (q (q (q (w 0x201c09c880903de 0x20143ff80030c62 0x12e427380488273 0x1ffc04a81391006) (w 0xcc4058645001e 0xc24196832f0fe6 0xce0cb87f4801f 0xf141df800d005d)) (q (w 0x1fa45848436805f 0x4142ba40499012 0xf6c2684105920e 0x46c1b1413987ae) (w 0x1ac5ef4197843e 0x68e49e868c80d7 0x21400480c50a09 0x6a43fa41bb82ea))) (q (q (w 0x3643c780a28353 0x87e06381528413 0x742080c1010fe9 0x2f1c5a941d18d36) (w 0x24243b480408473 0x94638c80108083 0x6f205ec15d0179 0x76c3c480af12f6)) (q (w 0x197a0decd5f075e 0x15e418e801906ee 0x35ac4f787cd0e12 0x6040ae8dab008a) (w 0x662708645047e 0xd2418782070e05 0x1161858d570686 0x365448d82451a71))))))) (q (q (q (q (q (q (w 0x1ebc452897b116a 0x172c25e84af0f62 0x19142bd851317f6 0x2fea0edc5a90862) (w 0x309a103c581097a 0x916079806d060a 0x200a086c10d0fe5 0x18c40c74255822e)) (q (w 0x1264588425781a6 0x434064825504ae 0x5f401287fe8193 0x95c15181450386) (w 0x70e001863101e6 0x202c3ff80a11619 0x20041f4818b039e 0x3cc069806d05aa))) (q (q (w 0x19400d807e8317 0x65407f80fb01fa 0x9b412283050666 0x24036818b0932) (w 0x125440081c3018a 0xcec07981130fd2 0x32412a810d0216 0x8dc31880d30006)) (q (w 0x1fd415d872c8037 0x1fe12980da80cb 0x16a064c04303ad 0x3cc0e3405b81d2) (w 0x3ee2da816081b7 0x321a07ec6451101 0x144c43e83bb0cb6 0x1d0465087f5004a)))) (q (q (q (w 0x381429387670f36 0x112c5da8763112e 0x1fd2012c36f0022 0x8943fa40ff8ae2) (w 0x44e11387f4821b 0x1fd204cc0990fe9 0x8c43fa41618436 0x6562b587f48317)) (q (w 0x1fd20e1c5670fe9 0x8cc3fa41c78566 0x3ae07587f4839f 0x1fd2076c0ed0fe9) (w 0x5043fa416b82d6 0x7600e87f48283 0x1fd20d0c1a10fe9 0x6040be419f833e))) (q (q (w 0x6060c0857682fb 0x20a8c0c702a1 0x96c62040018056 0x12e4479840d1962) (w 0xc403402b86de 0x1f943ce847a83af 0x89611c8d368437 0x5e2113c16b036d)) (q (w 0x3fc64441798202 0xa7c0e481a08463 0xc5c2da891e8393 0x24146d784048467) (w 0x144c555868d11a2 0x4cc29042398c8a 0xbbc2c48a910b12 0x1e340b580da8267))))) (q (q (q (q (w 0x26408e40a5814a 0x36e06c80ed0212 0x682076c01b0ff1 0x105c405410982aa) (w 0x9161cd82c6823b 0x26920a4c1490b19 0x12c0cf425385ca 0x2e8c6ca404b83fa)) (q (w 0x32c3f9419f835a 0x13e402283d48197 0x6420d6c4dd0852 0x2a0a12bc04d02be) (w 0x348a0f3c1e71af2 0x89a12ec5b10406 0xa8414e81b9049e 0x108c2d98c7a8373))) (q (q (w 0x11f468b422789ca 0x33e25d80ce84c3 0x98e30d81950c81 0x6e46d04265838e) (w 0xccc4d841b98612 0x33e067808684cf 0x68a134c16b0539 0xec10d41a38b52)) (q (w 0x19342bf81d90e9e 0x73463d877711f2 0x16a428088e3085a 0x76626387fe839b) (w 0x73627380690399 0x1bfa10dc4311811 0x64a135c2df05de 0xda45d141938432)))) (q (q (q (w 0x11a4237865f089a 0x3352136c8f3114a 0x914336426f8bea 0x1c44347873d12e6) (w 0x2b4213872502ae 0x7ce0f984fa848b 0x1ce06f807304b9 0x2b4206fc7250a05)) (q (w 0x17d437b853d072a 0x11bc4f8837106d2 0x1c5c3cb871112e6 0x2b411f8157084e) (w 0x9c608b824284bb 0x13fc34787230359 0xb8c392815701be 0x153a056c0ad022e))) (q (q (w 0x139c10b40df8846 0x360c470868e82af 0x9ac12b8248835b 0x9b437a866304b6) (w 0x1c5c38d88f3114a 0xde4137873a842f 0x1a245e583690596 0x242124c43300a6)) (q (w 0x10cc12489eb03aa 0x251a048c64500a6 0x17c43bc85b50116 0x17417082d7044e) (w 0xc641ec8b3f09fe 0xc608884e70062 0x174c09381550095 0x16a41108af915b2)))))) (q (q (q (q (q (w 0x201c4bd87410f6a 0xdbc62087550eb6 0x20243fe804b8862 0x200c12587ff100a) (w 0x98c24a84930006 0x17601e862f0d32 0x1df427284dd02b5 0x1ae035836f06d2)) (q (w 0x201a02ec05d0ff5 0x11a42fa844d043a 0x1df4479897b0f6a 0x140c1b487790eee) (w 0x202410d843112e2 0x200c12587ff0ffa 0x196402e808b84aa 0x12542498003019e))) (q (q (w 0x49c4848d3e80bb 0x173c2bc87d3032a 0xbc45fd89ab100a 0x201c481880b0096) (w 0x1ff400180cf0862 0x124c3ff824b1012 0x201413287f88097 0x201c40581db0e16)) (q (w 0x202435387fd0006 0x1254317804b0676 0x12e24a880300ba 0xda4691833908dd) (w 0xbb41b0894703fa 0xc2427284dd05aa 0x1cc0f98245063a 0x1762d48431041e)))) (q (q (q (w 0x1743fc805f03e1 0x1a6400188070216 0x1ac4b8405d8ff6 0x172035c4310a06) (w 0x16a432c806b0116 0x387400187ff100e 0x8c24987ff092a 0x20243fe84930ffe)) (q (w 0x33c02584951006 0x12e16a825c8047 0x8a02ec24b04e1 0xfb46d84023892e) (w 0x16540a081a90a56 0x1fea035c1b10226 0x196405862f00ca 0x7fa031c37300c5))) (q (q (w 0x196011806508fa 0x1ce0d0817f0351 0x75c40281bd0ffd 0x1ffc70e82208117) (w 0x4460eb8805025e 0x194067856504c2 0x44e01185c503de 0x17140f7804b120d)) (q (w 0x12e3ff8003100e 0x2ecc3d280910fd1 0xb5416f89870e06 0x2440c941278b8a) (w 0x1f643d280010df2 0x261c38180a7015e 0x49c18e86b30cc6 0xcac10b8d370cd2))))) (q (q (q (q (w 0x1fcc198891d035a 0x12c405878b0c8a 0x14fc40387ff02ba 0x18bc001847d0a36) (w 0x1a8424985c503de 0x17140f7808b047e 0x19dc3fc40018926 0x124c00081110097)) (q (w 0x7bc03280cf0226 0x1fec04380230b8a 0x125402e88028003 0x99c199826880cb) (w 0x1fe40e380cb00d6 0x1ffc01887f300ca 0x201c3fe88030926 0x159424a862f0006))) (q (q (w 0x124c05687fe8063 0x125401887fd1006 0x71c02e87f88063 0x176249862f0462) (w 0xf545c984f9005d 0x11bc3658239170a 0x1f7c48487690466 0x113c391873d0f2e)) (q (w 0xac0d687d3089a 0x19144d688a30266 0xdbc02e880b05ca 0x1ff428984930ffe) (w 0x20140438003100e 0x92c679402b8062 0x1ffc6af87930d8e 0x201c3fe880504c2)))) (q (q (q (w 0xc06780310056 0x624b80010046 0x8e11285ef13dd 0xae1f383e31131) (w 0x19141ce84eb0499 0xae1f5802a805f 0x79a018c10d036d 0x1c243bb866107ca)) (q (w 0x58458b405d8f9a 0x2c5a032c35f06c6 0x1be11a8bb300de 0x8fc1cb815d0045) (w 0xe5c6d58c388047 0x172045c43300a6 0x36ac011891d063a 0x8e32284e1047e))) (q (q (w 0x24608b88fd18a9 0x10a4054864b13f5 0x24412188e900fa 0x138408b82e318aa) (w 0x78405f80b9062a 0x13846ad8c7e80fb 0x29e21989ec8123 0x1ec1ea405380a6)) (q (w 0x1ddc0228301168e 0x14a022c1170e42 0x20c04f40538232 0x379203dc1170982) (w 0x361462c40838802 0x112c12c806708ca 0xff43fe4067872e 0x1f43fc409f9012)))))))) (q (q (q (q (q (w 0xc04f880680fb 0x27e40180011002 0xf403284a114cd 0x2b6000880080cb) (w 0x27c056801111a5 0x2024270808c813f 0x200c04f80ad03ae 0x13b440886a8811b)) (q (w 0x1ffc1258b0c813f 0xbc400088010932 0x34e2046c08d023a 0x2b62d488b5087a) (w 0x19204bc23f012d 0x71c20740658236 0xc241ff40af8c62 0x4424c8836819f))) (q (q (w 0x554619410d9072 0x17dc2fc82a71392 0xc3c5414111847a 0x1e6407e888b0252) (w 0x1be445287e517ea 0x1dac3b1863b0e56 0xb941cb889d090e 0xe740ef40fd8c8a)) (q (w 0x14fa089c4eb0b66 0x33c45c40e781ce 0x18404640cf82ce 0x35641408aae8233) (w 0x10cc08a88df0eee 0x1dc032810b0fd2 0x1fe440584e1072e 0x1fec0c580cf0c62)))) (q (q (q (w 0x187427081190c82 0x23407f87ff1206 0x196000880103ae 0xedc27980af00f9) (w 0x2004032808d01fe 0x11c04640778002 0xe5c270807a808f 0x11c000880100f7)) (q (w 0x11e0eb806500ee 0x184032c0af0ff1 0x75c3f9839701aa 0x3fc1db80011002) (w 0x27d40f04061811a 0x13cc000880100ca 0x202a032c08d01fe 0x19434a87f3099a))) (q (q (w 0x11c030808d076e 0xc8c10c404789e6 0x15046a281c5063a 0x17140c2808b0242) (w 0x13840eb8397011a 0x1fa2030c0011002 0x65c0ee89f9014e 0x17c007825f049e)) (q (w 0xedc03087f90c62 0x440084e103ae 0x18604687fb0d42 0xcac2f68a5300dd) (w 0x1a8400180e70b22 0x19608d82350aca 0x64011832b0dcd 0x1fa439d80651016))))) (q (q (q (q (w 0x4ec0458dab016e 0x159433b87f9047e 0x1fec3508061100a 0x13cc04685c50006) (w 0x200427081d7072e 0x1a0c0b440198002 0xd7416a8d790e12 0x97c11e824f0456)) (q (w 0x17c0078677100a 0x1fec3fc86a10c62 0x20040eb8397011a 0x75c04b84e10002) (w 0x643f980011002 0x8b200cc0470ffe 0x169c15385e5049e 0x121c6b48155016e))) (q (q (w 0xc24341897b155e 0x16441718091008a 0x14c3f483970aca 0x23b43fc863109c2) (w 0x44008003100e 0x18a011c08d0d2a 0x17e422984d70152 0x25ec4e484871712)) (q (w 0xe5c27080450d06 0x144c000880111da 0x8c4028003100e 0x22d45c2402381de) (w 0x94c2c38709095e 0x200427080151af2 0x4bc32282e50002 0xddc2ee8762802b)))) (q (q (q (w 0x542fc82411392 0x440085130266 0x16cc2da864505ca 0x1740478dd8802b) (w 0x1d2c0cf8ba30d62 0x198c33083e5095e 0x1a0c36388a50eee 0x134028876b0ec6)) (q (w 0x2342e280fd090e 0x16d432282e509c2 0xe5c6b580150b66 0x94a022c0011002) (w 0x30409686d70df6 0xf940cf405f89ae 0x2abc3e6877700ba 0x2724229805f02be))) (q (q (w 0x138404685c51b0a 0x16d432282e511da 0xe5c6b580150b66 0x5602280011002) (w 0x1743f2830f1115 0x171400a86830c76 0x191417284e1011a 0x44008d6b0b6a)) (q (w 0x27241848a98802b 0x2dc00a85f90222 0x18c4011880b008a 0x201c1cb88ed0ff2) (w 0x138400c80470006 0x5607780011002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,231),(2,37783433377473435775156301),(3,127008962437172),(5,1032497607963904402924228911156),(7,12953575607),(8,8322211925),(9,844312889893951911843857023031),(10,716125672703598645),(12,436895348242776117),(13,100609676443681),(14,12415565864),(15,1032497607963850357529677168692),(16,4612122915425703436343),(18,3800484190580992712726),(19,4612194981816908103740),(20,34155733455309678903304212),(21,4169459612149284053069),(22,5839167541),(23,4612194981816908308559),(24,869296994543583272),(25,1031427681042202664),(26,309519165997544756919293894700),(27,37783101291044113534861397),(28,8458074323888448941119745254866988),(29,21460573363691889757585447),(30,12953526312),(32,1042402339380668812306992889908),(33,12953526324),(36,13577884581333018877993),(37,132506520657974),(39,549492487027613727),(41,255044968012293730548219977745),(43,37783101291041914310328400),(44,436896998315597879),(45,8449478081654073696308),(51,140211623058158282380569559946671958409222),(52,34155954870285606364381215),(53,4888635188179965180118861788586024),(54,9002857885867223064628),(56,56826586140753354088953917465688203268),(57,574473698252265859756737200168),(58,1860048775423705126),(60,436896998315261972),(61,4612149942521160081473),(63,1139516821147476115),(64,16980386004),(65,309513120556767426531526107140),(66,104465886789684),(67,1761376),(68,12013690932),(72,31133418915280305019928636),(73,103366375022644),(74,125907034955959),(76,95118829191208),(77,9002857885867223318580),(78,9002839868169239298100),(79,2854758113975118337730461121134025912439463990),(81,9002857885867223187508),(82,9076667382909312073768),(86,124826203070192278257057847),(88,117107988783156),(89,117107988668468),(93,14363033724),(94,255046177048793809618980904991),(97,886467830881747137868582928404),(99,1031430430359216180),(100,1139516821348810804),(101,118209782145054),(102,846777896022474804),(104,1646716),(105,2007092),(107,12101519029247312207942),(108,16980549684),(109,1139511322648936488),(110,1761352),(111,12101528036446701166660),(112,14020088513049064120347),(113,16443416628),(114,1085495065894158390),(115,77380587593332633129099448),(116,16443547700),(117,90718635196456),(118,35737752207393),(120,704596),(121,12282388532),(122,12550823988),(125,549495786166476847),(127,16175145000),(128,125905154768936),(129,125905155432500),(130,76473450452709699627556916),(131,103914923008052),(132,8560118009300697546791),(134,819723308345516086),(137,549495785227173967),(138,1585320401457192977),(143,8892344059559383654452),(149,103366375276596),(152,13134536697924534214661),(154,609140250592629652908191940660),(155,140753059110964),(156,123160135106767),(158,9445872477611964604468),(159,139100905914420),(161,609140250887782074881311670324),(162,9076626847213594787892),(163,8449437545956878884916),(164,40546159957508599751792619730750316596),(165,1531274456545656883),(166,1022418281489924148),(167,1032498819066385770107799896116),(168,9076829514694921470004),(169,7932969250889076342836),(171,4058720595962860331039),(172,13208377720165357707305),(176,106114751782952),(177,1139516820878950452),(178,12101501008251732959302),(181,100617059360808),(182,1139516820879081524),(183,968380035038961716),(184,1139542110049198132),(185,9445602261633114185780),(186,104465886666804),(187,9445872513898734166068),(188,8449437548705657290792),(189,626466878703895664964817256502),(190,1035923583015108649),(192,8855486620552901754921),(193,4612194981816908365865),(195,9335137996365947904184),(196,9445872508950931677236),(197,132504104607784),(198,1744992),(199,74357940746170611323273268),(202,15638241320),(203,77378373754334915199230097),(204,1139538263839088692),(205,611612505554079163135789662260),(206,9335137974922450968628),(208,8560118009300832780328),(209,4501514520123564228670),(210,279807697917532493240246542368),(211,9445872508950931791924),(212,8560118009300698333224),(213,9445872508950931685428),(214,4501469478079238365257),(215,53330676457503),(217,8560320691626237272116),(218,1745097),(220,1000329907469719622137395273768),(221,7896062248092202729524),(223,68725986828343),(224,108202661339699891323461673),(225,132506789388328),(227,12416639016),(228,4990047223805073543605530114949160),(229,7932928714642998607924),(230,279805582445030214864784850975),(231,132503030603816),(232,9335137974922450829364),(233,1108018015055126580),(235,102),(236,14228103261),(241,70126147105804338179899444),(242,12986944728737325260817),(245,1139545961225789492),(246,14227914836),(247,12952928328),(251,1022632168001088806074351689766),(252,34155954888309350722748447),(253,508963388580765727),(256,4538394494720771809318),(259,4612194981816639815757),(260,9334921797192131969076),(265,4501501006573352706089),(271,8449577165794013380660),(273,37783101291041914176069664),(275,3800466171783631323168),(276,13208377720165559099433),(278,132503634845841),(279,563017030140698686),(280,1139545961829695528),(283,12416639028),(285,4612077867333123833887),(291,9445818439364641030196),(296,1531277205459083332),(298,15032918049),(303,40877614983828106289944744062851145801),(304,1761493),(305,1153056759906500648),(333,562997787881906196),(351,1540282755446136851),(352,5132046388459337620980700883853454),(353,106113677393950),(357,12101501001654058950673),(365,563009331411771440),(366,14906410399175895490592),(384,1585320400316342304),(386,138551351550127),(409,105015642783903),(438,4169450606049742061616),(445,30225949719762040950767622),(454,68916889244808478203216004),(477,13134568225872584286281),(485,222105711386670),(490,224306412503116),(496,4612235513113841639501),(523,2072801),(533,37782437136186119910039598),(544,77380587593332631518183569),(580,37783433305411993916112928),(598,15053106167432971141196),(600,37783101282017120587538480),(602,37480722248663321169739820),(603,13577312605488041173069),(621,508963389251969108),(650,4989997707412427948009163727216772),(661,1062977070777794724),(664,633901773675207332047424520352),(671,1153056760712175800),(683,4501514517372033490985),(694,210014103363639),(698,9335137994715539505336),(711,4612194981816908087344),(722,633901471333153050184327233708),(726,37783433323421443952320585),(737,255041340828965986292243947524),(746,13577366650331427348521),(794,279800745155142597782351831044),(797,3514711),(803,126035128804232467466305562),(804,563003285909807135),(822,102762089251001896586608646),(827,132506520658103),(840,37783101291024319842279472),(852,633883637574033570398586331237),(854,216055242866692),(855,4058747622507218919465),(861,224851335888900),(862,138552692973661),(864,37782732347147742702280745),(870,3318025),(874,4501501006573151379494),(878,12101528023251822903303),(882,968380035039117471),(894,222657145061452),(896,31133049917346786107006998),(911,3547447),(922,563017030140936257),(929,68725987008577),(930,37782658542155949306093600),(931,31133418937801602228584480),(936,12986944728737727979552),(944,9076874545743393079471),(959,12544240884268099321929),(966,106115557081140),(967,139101174472756),(970,309519165776170312837313724457),(972,1711436586065436741),(973,3481959),(986,3481969),(1045,1843272),(1047,34155881083312062117519425),(1069,1724930340168572998),(1083,4612194981814827728934),(1093,210015110283326),(1096,3468280652822214918176),(1099,3416421),(1100,34156213174253781957345348),(1104,3383607),(1105,309521885785499995704404811836),(1106,3416445),(1114,3383679),(1115,3137917),(1119,47834460512287),(1127,106115691282591),(1130,688200),(1131,786504),(1137,36876406926330942429200416),(1142,31133418915280305019871273),(1145,3416405),(1148,3514721),(1155,9335137994715539505340),(1156,3449173),(1167,210015110414398),(1171,1720443783441031223),(1173,37783101291024319976439840),(1174,4612194981816908087334),(1175,2398346975799809458208),(1180,1603372184301789285),(1205,1711436585461653596),(1209,3514709),(1213,3383655),(1219,222105241501740),(1222,4612194985665198800944),(1235,1441205211435073591),(1241,12415582260),(1262,3449175),(1264,36876406926329292692013126),(1268,3449161),(1273,12987016787981436002336),(1274,86867257516055),(1289,4501442454832206561312),(1292,279804977834523939713378205728),(1320,9335137999664684073136),(1331,9445602263833815277713),(1347,4612194978517433884692),(1353,1135007166018068534),(1354,118209782145156),(1359,33249260460539738727956502),(1370,4612194981816907989030),(1384,3136320334185749331972),(1401,1711436586065502273),(1404,1612349146651205670),(1412,131951059410985),(1415,77379554359465331444252831),(1416,14228299911),(1434,13208364209366676987945),(1439,436899197338763296),(1440,1396163717401862163),(1443,193520556793888),(1445,3579082729299831341076),(1454,3579091735398031032340),(1455,13134644792563942072388),(1456,1711436585461653564),(1480,14020088513049668231213),(1494,208919893876828),(1506,4612122918172804513823),(1508,1616826354777866278),(1509,222657614962764),(1520,115154353777909426801123369),(1533,4612194984565821636688),(1539,34156213124709237045723168),(1553,100615985488004),(1567,34155954825252360077754390),(1568,12544240884268099248148),(1605,5497566629863914766368),(1617,3320765255824324354092),(1622,4612181467719021535264),(1629,31133566520765789206003734),(1643,14093875484396838723671),(1662,15385147574503101579341),(1671,3505273228957730586668),(1675,1744982),(1682,14020088513049064120341),(1692,1720443784716410942),(1694,4612194981816908103728),(1703,1396161518579933222),(1708,15237474527328594370622),(1715,13208377720165559361609),(1717,4612181471017757761609),(1719,13245325257006199382081),(1722,4612194981816908169281),(1729,1720442134777831503),(1730,1540287703517159497),(1735,210014103412795),(1736,9076653869361651925031),(1747,1612356293946564646),(1749,124825391327875845084078121),(1765,1720442135247331383),(1787,15385039471619370270793),(1791,77379554359468630784540831),(1804,15385048483766427336781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6400a81af0fe5 0x660da87fc802b 0x1ffc0c6801511a9 0x60008801005a) (w 0x65a00ac04b0ff5 0x299c17a82fd119e 0xb60b080308047 0x2d1c5e587510df9)) (q (w 0x12b2018c1170602 0x13436e4045897a 0xc542d481a4808f 0x5b4081821e8097) (w 0x740c3404d8002 0x202202ec001032a 0x200c02e805f89b6 0xc40384630932))) (q (q (w 0x10c47687fa80bb 0x126407388031366 0x201c00c86950aca 0x176000805d0006) (w 0x201c030c46309b5 0x17402f40638006 0x2004001880708c6 0x98440584991006)) (q (w 0x400e826280bb 0x31c04981ba80bf 0x196000878f02c6 0x7da037c5a90425) (w 0x2c404e40779142 0x137401a407d8112 0x238c6c18d390b96 0x1f201ac6450b52)))) (q (q (q (w 0xfc004407d8002 0x62c0d481a10366 0x3a4080807d0386 0xc54048403f8002) (w 0x65408081e305aa 0x1ff40018807003a 0x424c88030936 0x200a03ecd170ff2)) (q (w 0x126446a880711da 0x1f468b800308c6 0x2261cb870080fb 0x1fea03ec07d0ff1) (w 0xfe000801d007e 0x1440c880170781 0x191a028c73b0dde 0x11446c2876301c2))) (q (q (w 0x13ec27f842907aa 0x1ddc02886bb008a 0x35ac6d585b30f9a 0x5741cb864509c2) (w 0xfc04480b9017e 0x345c02e81b50ffa 0x202201fc07d03ae 0x345c0eb803f00c2)) (q (w 0x201a01fc7f9031a 0x118c078801900f6 0x9f400a800300ba 0x18c4044015807e) (w 0x560c680151a2e 0x16a4037815d0401 0x8601080108033 0x7406885751011))))) (q (q (q (q (w 0xfe000880b002a 0x52a022c0150ffd 0x176391892f11e6 0x45c1b3815d0976) (w 0x14ac40387fb134e 0x164408281eb05aa 0xc00a8565120e 0x202c40480010c5e)) (q (w 0x4440080d1007e 0x26cc0bd4061808a 0x5440580d100c2 0x6fc3fd40618002) (w 0x1be1db81ef00c7 0x1fe2010c0211001 0x1ff2037c06100de 0x74c031407b80b2))) (q (q (w 0x159402c88010c5e 0x1ffc03787fd0ff2 0x20240008061002a 0x3a40a480cc80b3) (w 0x322a030c001002a 0x14a4295814d06ce 0x1ff421880610ce6 0x40400e819500be)) (q (w 0x2004317880b01d2 0x1ff2037c0010022 0x1d2025c8070096 0x215a03ac31502ba) (w 0x1ca447c807513e6 0x1bc10883470e42 0x1640018315092e 0x1be02280111002)))) (q (q (q (w 0x17a010c4970041 0x1ec400862f0096 0xc27986a70042 0x1bc32c833b0b8a) (w 0x8608b8059008a 0x40400e819500c1 0x1ec400404b8002 0x94415f837a80c3)) (q (w 0x23cc67e89dd073e 0x2a1c3ef87e113c2 0x112c3228cd709c2 0xedc24b88010022) (w 0x12ec603406f8a36 0x17c3f980231612 0x202c34c85a900d2 0x1ff421880430b8a))) (q (q (w 0x18bc0eb87fb00de 0x2eb402540698002 0x1ed42ea803480eb 0x140c3bb88b50efa) (w 0x1ff421881d70972 0x140c3bc88a500ea 0x1ff421880690972 0x1fca01ac1d700de)) (q (w 0x12ac09e8157119e 0x3242d4853106ca 0x75c40586990f1e 0x1a600087fb0086) (w 0x13742c18ca3123d 0x81c5fd88b51b06 0x1f3432285a900ae 0x3494336407580ea)))))) (q (q (q (q (q (w 0x21dc3ef839b114a 0x160c6518013123e 0x81c5fd81ad09ba 0x57432285a900ae) (w 0x42c03484b900ea 0x1ff421880e9006a 0x18400081d700de 0x11401081d700de)) (q (w 0x2002009c7f900b2 0x404d40218022 0x15e000809c806b 0x10a02cc0010145) (w 0x406640438002 0x1be00080b280c3 0x36203ac00101a5 0x4071407b8002))) (q (q (w 0x22e00080e880fb 0x3d2046c00101e5 0x4083408f8002 0x25e000878e8123) (w 0x21204dc0010255 0x409a40858002 0x28e00089b2813b 0x1e32049c0010125)) (q (w 0x409b40a78002 0x2be00082468153 0x512058c001027d 0x40a340b38002) (w 0x31e000814e8183 0x5c2064c00102c5 0x40ba40cd8002 0x1b6000806c819f)))) (q (q (q (w 0x622068c00102ed 0x40c740d38002 0x366000819881ab 0x69a070c0010335) (w 0x40d540e38002 0x3a6000814281cf 0x72a003c001000d 0x40e840ef8002)) (q (w 0x3d600081d281e7 0x7a07ec0010339 0x402d401f8002 0x40e000816e80b7) (w 0x5ca082c001046d 0x400541078002 0x446000811e8017 0x7208cc00102a5))) (q (q (w 0x4080401d8002 0x10600080408203 0x6ea08dc00102a1 0x4104411d8002) (w 0x3ae00080ea823f 0x26200dc0010035 0x401940998002 0x48600081788067)) (q (w 0x29206dc00101b5 0x407640a58002 0x5404088028003 0x21a040c80b0026) (w 0x127407040ed8026 0x200c34f801d00be 0x4c00a81010386 0x1de0ae8076824f))))) (q (q (q (q (w 0x1dc03380510105 0x5743228113062a 0x2e405f83970896 0x10c08840678112) (w 0x2244fa80670ff6 0x200c076880111ae 0x2040228013024e 0x4c40140679012)) (q (w 0x19e03381d680ef 0x2132041c03d0221 0x19c3fc40b98006 0x17cc5e48da680cf) (w 0x80c4c340bf8daa 0x4c46b41118416 0x2fc0fe81088027 0x1fec2d48691062a))) (q (q (w 0x1a5c351880b100e 0x12c07082d500be 0x4040018195003a 0xedc03b8067002a) (w 0xc7431a404b8026 0x155c3ca80ad00a2 0x75c0ae83970112 0x3b4009804b1002)) (q (w 0x1fe403380810c8a 0x32c16280848027 0x125c0358649036e 0x70c2638305010e) (w 0xcc00380151012 0x196419d8013038e 0x2002025c03f008a 0x11402580518536)))) (q (q (q (w 0x4c0e381210142 0x5ac0d0403f807e 0x1fea025c18b014e 0x71c025405f814a) (w 0xcc08081c30ff6 0x292025c03f0026 0xfc025884f0c62 0x1a9a01fc0130066)) (q (w 0x2a40e4816b0162 0xcc080808d032a 0xcec01f85c5038e 0xfe24a80130c6e) (w 0x142025c0450042 0x11401f81210142 0xfe00981c70096 0xcc01f863100bd))) (q (q (w 0x2a5407440338026 0x18dc046808b0182 0x54588403f8026 0x12e07780b302fa) (w 0x1460598b1102f9 0x11400d84e716b9 0x4c082803f0142 0x17e40183190676)) (q (w 0xfc31b80cb0095 0x41400380330676 0xfe24a805f0026 0x12e01f80150175) (w 0x200400d82eb0475 0x12e0258013007e 0x17e05082d500b1 0x22c15180510139))))))) (q (q (q (q (q (q (w 0xcc003808d002a 0x19e00981050c62 0x122201fc03f1001 0x138403c84b900be) (w 0x1914009808d0116 0x1a7c401805f8022 0x414318801b0a7e 0x202401f80450026)) (q (w 0x12e02587f280d7 0x2dc1848d91153d 0x19c2d4892b072e 0x12743fe804b100e) (w 0x844003808d1006 0x17c22586310066 0x1ac0228011020a 0x6e009801b007e))) (q (q (w 0x54422810310b9 0x1fea01fc01b0026 0x19dc404401b8036 0x202a025c0130036) (w 0x134273810f195a 0x20043f988030b52 0x4c00d804b03ae 0x12544004045808a)) (q (w 0x30a022c045009b 0x1f343e9897b1212 0xb5405084c70cc6 0x24c06085a90c8a) (w 0x308c436802110de 0x1c02286e5007e 0xa7c0aa811b0cee 0x18c4082801b012a)))) (q (q (q (w 0x88a01fc013011a 0x1fcc40186bd021e 0x194405804b03ae 0xfc23e801b0026) (w 0x30fc3fe4045802a 0x127440387ff1012 0x2dc33b8015008a 0x41414f81550236)) (q (w 0x254003808d0c62 0x11601f80130036 0x1ffc40186bd1695 0x11f403280b7002a) (w 0x2406080a1007e 0x18c408d8045018a 0x23400d8095019e 0x2c3a004c013020a))) (q (q (w 0x16c02280090d46 0x41414f817d03d2 0xcc003808d0c62 0x4c00d8095019e) (w 0x1bc0758056800f 0x17c46fb400980fa 0x386437e40138ef2 0x13fc1e585f10ef2)) (q (w 0xc5459f88911426 0x1c7c6a740158976 0x2f2c3c187791c32 0xf2c02e401b8062) (w 0x16d400a801b05ba 0xc54357815d044e 0x13fa00ac4bb06de 0x1ca009ca130026))))) (q (q (q (q (w 0x1b428a401b8132 0x23431b80c901b6 0x2d2018c097007a 0x23c03f811f00da) (w 0x202a019c09700f6 0x6e4117403d80c6 0x1d1439a80cb1796 0x20143fe87f90c92)) (q (w 0x125c317801d01e2 0x1af400380010c8a 0x124c01e880b0ff6 0xdc404403d9002) (w 0xc0788805100e 0x200a01fc80b000e 0x3402a403d807a 0x1b341e2846f0736))) (q (q (w 0x12d44c3836902ca 0x27a43da8d8f0b96 0x1dec3be88f3116a 0x81410687790eee) (w 0x12ec6038503042a 0x21542d48431022e 0x212c430887910f6 0x8c424b86590006)) (q (w 0x36003801d0c5e 0x4e27383190025 0x170a022c0dd1001 0x28643a380ab0afa) (w 0x20bc25d80291132 0x10c408b87ff06de 0x144c40485a9008a 0x3400e862f0462)))) (q (q (q (w 0x201c01e88011a2e 0x3640187fb0006 0xfc014c0ff01e9 0xf6401800d0c5e) (w 0x1fcc034810b0399 0x1c03a88050ff2 0x75c21886590676 0x124409c83b4807f)) (q (w 0x184430a8b1101a2 0x3e404c803500c2 0xd741b288cf01ee 0x1d40018033005a) (w 0x1a6404b84970c5e 0x1ff2016c01d0926 0x20240168803007e 0xa401e84930062))) (q (q (w 0x3403a862f092e 0x45c00a400d9002 0x1ffc3fd8805100e 0x3400181050ff2) (w 0xa600380dd0926 0x32c077805101a9 0x12ec00a87f90026 0x45c3ff8805100e)) (q (w 0x37401487fb000e 0x18bc00680750006 0x41c3f440138926 0x13c39e87f30596) (w 0x20141b78645003e 0x2b4200ac0070976 0x25cc3bf8c410156 0x17a42bc83bb0f22)))))) (q (q (q (q (q (w 0x139c27e84210852 0x1fa42d381070fe6 0x37c1658047166a 0x42c3bd873d0f2e) (w 0x3cc07e8041018e 0xdbc00a880b012e 0x5600384bb100a 0xb5404b8bc51015)) (q (w 0x48c085823506ba 0x40c00780af0fe6 0x1a8425d80150ff2 0xc3ff8809100e) (w 0x124c00981ef0086 0x44200ac803001a 0x202c0c18ab51796 0x1242b681070d32))) (q (q (w 0x1ebc3f187f3096e 0x5744bd879b03f2 0x20140eb82290b52 0x7e00380430b8a) (w 0x24c01b80971015 0x3c24981190ffe 0x7c40281d70ff2 0x540068013000e)) (q (w 0x1fea006c8011006 0x2440d040138e86 0x1104528838d019a 0x10843f4867d039e) (w 0x13fc28081e50956 0x201c12a8d590eee 0x182c18a88d50012 0x1a543fd86050c12)))) (q (q (q (w 0xc27080ff0462 0x1c00e800d00ea 0x11f4010880b1012 0x11f401087ff001a) (w 0x3fc0724009801a 0x260048809003a 0x2600480130019 0x17a2009c7430019)) (q (w 0x1d840fa81250582 0x38c0738333045a 0x1404255842101a6 0xc246ac877709fe) (w 0x1fa4046863104be 0x14c05187f90002 0x2014403869511da 0x202c24d87fd1012))) (q (q (w 0xc004800d09c2 0x600987fb000e 0x18ec06b813100e1 0x1e7439d87891976) (w 0x13840e08dab02ba 0x1fea004c3970a26 0x11f405d40018002 0x3400087430027)) (q (w 0x2f407f40018ff6 0x12ac01180d90fe6 0x1ddc08a84ff0fd2 0x42c1ae83091ab2) (w 0x138404b80f301fa 0x1a8440281d70086 0x6c400d4015800e 0x240c580ff0b4a))))) (q (q (q (q (w 0x202c6b585a70b66 0x10c001827d002a 0x1c350880503ae 0x18c4007825e8013) (w 0x201400487f9011a 0x10c27081d71012 0x4006800703de 0x2600388048003)) (q (w 0x423184db0019 0x7b200ac003100e 0x11f4000802109b6 0x75a00dc015001a) (w 0x25ac3e688b519ae 0x1c32c88050d7a 0x3400080150036 0x3602680019006))) (q (q (w 0x56008885b1115 0x5421581d91145 0x1fec18a80fb0b5a 0x112c4fa86450106) (w 0x1fe401283970022 0x2440387ff0ffa 0x126424e8003001a 0x434f80ff0152)) (q (w 0x6e24c8000802b 0x4424e86c10ff9 0x40eb801b0ffe 0x202400a800d0012) (w 0x21e400ac0190013 0x2bca00cc0071076 0x218418a8d39116e 0x1914004883b10f2)))) (q (q (q (w 0x540f6401f800e 0x105c0004015906e 0xc00c40219016 0x1d4c00b86ac8033) (w 0x10e45a08b5f0a42 0x8541f0871f112e 0x34f40d187e70fbe 0x427983151b96)) (q (w 0x16a4017857b0c8a 0xe7c6b78d670a26 0x5e00680091aea 0x2f840ac87990855) (w 0x35bc1b681830b1e 0x8e41e85a90a26 0x201a009c0130019 0x5e0018013002e))) (q (q (w 0xc5c187820d0075 0x35d4013858f125a 0x7c00b883d1526 0x2400986590006) (w 0x1468740138036 0x16bc01c87df124e 0x12c44c682e90b62 0x8440114005862a)) (q (w 0x54008857b0c8a 0x64004800d0036 0xb6c00280030026 0x4422586450af6) (w 0x4c1088019002a 0x1600680090036 0x1a8c35488bf0585 0x20143ff81d70ff6)))))))) (q (q (q (q (w 0x34004800109e6 0x1fe4003801d0042 0x343a008c0050036 0xc744b58b910056) (w 0x144c07d8be1156a 0x16a40ae81830aae 0x3440281d70af6 0x2401086450022)) (q (w 0x27c0c14013800e 0x10c351883d021a 0x4c419883b0006 0x427980050022) (w 0x16003800d0012 0x26a008c82b0001 0x1f7c16a88971272 0xa7c1848d39004e))) (q (q (w 0x16a46b78af902aa 0x143188105011a 0x4e01080090af6 0x75c3f981fb0021) (w 0x2012008c009001a 0x1c00188070026 0x5624e80008027 0x1a8c052832f1bfd)) (q (w 0x1431881050002 0x359c05c40118022 0x212c421800b0f2e 0x543ff80130022) (w 0x14082800d0036 0x2e00380090042 0x1643fd800f0239 0x2f845b082d50126)))) (q (q (w 0x3423e88050af6 0x140828075011a 0x16a4009800b0042 0x602006c0070012) (w 0x43518641093a 0x1d400180090b8a 0x2c0028631020a 0x344264001800e)) (w 0x180130002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3930 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1188,(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,Z1358,(R (R Z2191 u44 44) u59 59),Z3209⟩,⟨Z771,(R Z1547 u78 78),(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨Z989,Z1752,Z2767,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,Z2011,(R u121 Z2977 121)⟩,⟨Z459,Z1390,Z2299,(R u124 Z3308 124)⟩,⟨Z823,Z1570,(R (R Z2563 u52 52) u58 58),Z3614⟩,⟨Z1037,(R Z1787 u33 33),(R Z2802 u117 117),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),Z2053,(R u124 Z3100 124)⟩,⟨(R Z533 u12 12),(R u21 Z1455 21),(R u14 Z2345 14),Z3333⟩,⟨Z922,(R (R Z1628 u28 28) u64 64),Z2630,Z3656⟩,⟨(R u21 Z1081 21),(R (R Z1842 u44 44) u52 52),(R (R Z2856 u117 117) u127 127),Z3840⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4116,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1312 u28 28) u58 58),(R Z2112 u97 97),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u14 Z674 14),Z1511,(R u63 Z2388 63),Z3465⟩,⟨Z954,Z1656,(R u124 Z2682 124),Z3716⟩,⟨(R u21 Z1142 21),(R u37 Z1906 37),Z2900,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3936 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1194,(R u37 Z1971 37),(R u121 Z2937 121)⟩,⟨Z405,(R (R Z1366 u28 28) u59 59),(R u108 Z2198 108),(R u63 Z3231 63)⟩,⟨Z776,Z1553,(R u108 Z2474 108),Z3563⟩,⟨Z1001,Z1758,Z2771,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2022,(R u121 Z2981 121)⟩,⟨(R u14 Z476 14),Z1421,(R u101 Z2320 101),Z3317⟩,⟨Z894,Z1580,Z2589,Z3618⟩,⟨Z1041,Z1799,(R u63 Z2811 63),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1265 121),Z2064,(R u57 Z3112 57)⟩,⟨Z555,(R u85 Z1482 85),Z2358,Z3341⟩,⟨Z927,(R (R Z1632 u28 28) u64 64),Z2642,Z3663⟩,⟨(R u85 Z1104 85),(R u108 Z1853 108),Z2863,Z3866⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4124,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1316,(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u14 Z684 14),Z1515,(R u63 Z2394 63),Z3500⟩,⟨(R Z962 u17 17),Z1723,(R u124 Z2687 124),Z3722⟩,⟨(R u85 Z1156 85),(R u37 Z1911 37),Z2909,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3965,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1200,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨(R u1 Z421 1),Z1372,Z2222,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z787,Z1558,Z2488,Z3569⟩,⟨(R (R Z1013 u28 28) u52 52),Z1765,Z2790,Z3782⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1226,Z2028,(R u124 (R u121 Z3029 121) 124)⟩,⟨Z495,(R u124 Z1427 124),(R u14 Z2333 14),Z3321⟩,⟨Z899,Z1587,Z2593,Z3635⟩,⟨(R u85 Z1060 85),Z1811,(R u63 Z2815 63),Z3827⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨(R Z562 u76 76),(R u85 Z1493 85),(R Z2377 u78 78),Z3388⟩,⟨(R Z932 u81 81),Z1642,Z2646,Z3680⟩,⟨(R u85 Z1109 85),Z1867,(R Z2883 u64 64),Z3875⟩⟩,⟨⟨⟨Z335,Z4133,Z335,Z335⟩,Z1335,(R u108 Z2144 108),Z3198⟩,⟨Z747,(R u14 Z1519 14),(R Z2429 u127 127),Z3509⟩,⟨Z971,Z1727,(R u124 Z2691 124),Z3737⟩,⟨(R u85 Z1167 85),(R u101 Z1934 101),(R u57 Z2924 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1206,(R u101 Z1996 101),(R u124 (R u121 Z2973 121) 124)⟩,⟨(R u65 Z441 65),Z1381,(R u124 (R u108 Z2261 108) 124),(R u124 Z3303 124)⟩,⟨Z797,(R u63 Z1563 63),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3575⟩,⟨Z1017,Z1774,Z2794,Z3787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1230,Z2033,(R u124 (R u108 Z3088 108) 124)⟩,⟨Z528,(R u124 Z1435 124),Z2341,Z3326⟩,⟨(R Z906 u17 17),(R Z1603 u127 127),(R (R Z2615 u52 52) u59 59),Z3651⟩,⟨Z1076,Z1822,Z2838,Z3831⟩⟩,⟨⟨⟨Z177,Z4110,Z177,Z177⟩,Z1296,(R u121 Z2100 121),Z3158⟩,⟨(R u14 Z625 14),(R u14 Z1503 14),Z2382,Z3427⟩,⟨Z943,Z1650,Z2677,Z3710⟩,⟨(R u21 Z1131 21),(R u101 Z1891 101),Z2888,Z3879⟩⟩,⟨⟨⟨Z358,Z4141,Z358,Z358⟩,Z1339,(R u108 Z2158 108),Z3205⟩,⟨Z760,Z1537,Z2444,Z3515⟩,⟨Z982,(R Z1734 u33 33),Z2753,Z3759⟩,⟨(R u85 Z1171 85),(R u101 Z1939 101),(R u57 Z2928 57),(R (R Z3924 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3931 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1189,(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3210⟩,⟨Z772,(R Z1549 u78 78),(R (R Z2461 u44 44) u64 64),Z3525⟩,⟨Z990,Z1754,Z2768,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,Z2016,(R u121 Z2978 121)⟩,⟨(R u14 Z465 14),Z1391,(R u101 Z2307 101),(R u124 Z3309 124)⟩,⟨(R (R Z825 u76 76) u78 78),(R u63 Z1571 63),(R (R Z2565 u52 52) u58 58),Z3615⟩,⟨Z1038,(R Z1788 u33 33),(R Z2803 u117 117),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4067,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1245 57),Z2057,Z3105⟩,⟨(R Z534 u12 12),(R u21 Z1456 21),Z2346,Z3335⟩,⟨Z923,(R (R Z1629 u28 28) u64 64),Z2636,Z3658⟩,⟨(R u21 Z1083 21),(R (R Z1843 u44 44) u52 52),(R (R Z2858 u117 117) u127 127),Z3841⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4117,(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1313 u58 58),Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u14 Z677 14),(R u14 Z1512 14),Z2389,Z3488⟩,⟨Z956,Z1657,Z2683,Z3718⟩,⟨(R u21 Z1144 21),(R u37 Z1907 37),Z2906,Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3938 u12 12) u76 76),Z35,Z35⟩,Z1195,(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨(R u1 Z408 1),(R Z1367 u59 59),(R u108 Z2200 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z777,Z1554,(R u108 Z2479 108),Z3564⟩,⟨(R Z1010 u28 28),(R Z1760 u97 97),(R Z2776 u53 53),Z3776⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1223,Z2023,(R u121 Z2982 121)⟩,⟨(R u14 Z477 14),Z1422,Z2329,Z3318⟩,⟨Z896,Z1582,Z2590,Z3619⟩,⟨(R u21 Z1044 21),Z1801,Z2812,Z3823⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z557,(R u85 Z1487 85),Z2361,Z3351⟩,⟨Z928,Z1635,Z2643,Z3665⟩,⟨(R u85 Z1106 85),(R u108 Z1855 108),(R (R Z2880 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4125,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1325,(R (R Z2141 u44 44) u58 58),Z3186⟩,⟨(R u14 Z687 14),(R u14 Z1516 14),(R u63 Z2399 63),Z3501⟩,⟨Z967,Z1724,(R u124 Z2688 124),Z3724⟩,⟨(R u85 Z1157 85),(R u37 Z1913 37),Z2910,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1201,(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨Z429,Z1373,(R u124 (R u108 Z2252 108) 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u14 Z791 14),Z1559,(R u57 Z2490 57),Z3570⟩,⟨(R (R Z1014 u28 28) u52 52),Z1770,Z2791,Z3783⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,Z2029,(R u121 Z3039 121)⟩,⟨Z505,(R u124 Z1429 124),Z2335,Z3322⟩,⟨Z901,Z1591,Z2594,Z3639⟩,⟨(R u85 Z1062 85),(R Z1813 u97 97),(R u63 Z2823 63),Z3828⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨Z618,Z1496,(R Z2378 u78 78),Z3399⟩,⟨(R Z934 u81 81),Z1643,Z2674,Z3690⟩,⟨(R u85 Z1111 85),(R u37 Z1879 37),(R (R Z2884 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨Z343,Z4134,Z343,Z343⟩,Z1336,(R u108 Z2145 108),Z3199⟩,⟨Z748,Z1527,Z2435,Z3510⟩,⟨Z972,Z1728,Z2692,Z3739⟩,⟨(R u85 Z1168 85),(R u101 Z1936 101),(R u57 Z2925 57),(R (R Z3919 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1213,(R u101 Z1997 101),(R u124 (R u121 Z2974 121) 124)⟩,⟨(R u65 Z447 65),Z1384,(R u124 (R u108 Z2263 108) 124),Z3305⟩,⟨Z811,Z1565,Z2541,Z3577⟩,⟨Z1018,Z1775,Z2796,Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1232,Z2044,(R u124 (R u108 Z3090 108) 124)⟩,⟨Z530,(R u124 Z1438 124),(R u14 Z2342 14),Z3327⟩,⟨(R Z908 u17 17),Z1606,(R (R Z2616 u52 52) u59 59),Z3652⟩,⟨(R u21 Z1077 21),Z1825,Z2839,Z3832⟩⟩,⟨⟨⟨Z179,Z4112,Z179,Z179⟩,Z1305,(R u121 Z2102 121),Z3166⟩,⟨Z656,Z1504,Z2383,Z3430⟩,⟨Z944,Z1653,(R u124 Z2678 124),Z3712⟩,⟨(R u21 Z1133 21),(R u101 Z1895 101),Z2894,Z3880⟩⟩,⟨⟨⟨Z370,Z4144,Z370,Z370⟩,Z1340,Z2168,Z3206⟩,⟨Z762,Z1539,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨(R Z983 u81 81),(R Z1735 u33 33),Z2764,Z3760⟩,⟨Z1180,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3925 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3932 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨Z403,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R u63 Z3226 63)⟩,⟨Z774,(R Z1550 u78 78),(R u108 Z2462 108),Z3540⟩,⟨Z992,Z1755,Z2769,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1219,Z2017,(R u121 Z2979 121)⟩,⟨(R u14 Z466 14),Z1392,(R u101 Z2311 101),Z3310⟩,⟨(R (R Z826 u76 76) u78 78),(R u63 Z1572 63),(R (R Z2567 u52 52) u58 58),Z3616⟩,⟨Z1039,(R Z1791 u33 33),(R Z2804 u117 117),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1248 57),Z2058,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z550,(R u85 Z1475 85),(R u14 Z2347 14),Z3337⟩,⟨Z924,(R Z1630 u64 64),Z2639,Z3660⟩,⟨(R u21 Z1085 21),(R (R Z1844 u44 44) u52 52),Z2859,Z3854⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨(R u14 Z678 14),Z1513,(R u63 Z2390 63),Z3491⟩,⟨(R Z957 u17 17),Z1658,(R u124 Z2684 124),Z3719⟩,⟨(R u21 Z1145 21),(R u37 Z1908 37),Z2907,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1197,(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨(R u1 Z411 1),Z1369,(R u108 Z2201 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 Z780 14),Z1556,(R u108 Z2480 108),Z3566⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1761 u97 97),(R Z2777 u53 53),Z3778⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1224,Z2024,(R u124 (R u121 Z3027 121) 124)⟩,⟨(R u14 Z478 14),(R u124 Z1424 124),Z2330,Z3319⟩,⟨Z897,Z1584,Z2591,Z3620⟩,⟨(R u21 Z1046 21),Z1808,Z2813,Z3825⟩⟩,⟨⟨⟨Z151,Z4072,Z151,Z151⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z558,(R u85 Z1488 85),Z2369,Z3357⟩,⟨Z929,Z1637,Z2644,Z3668⟩,⟨(R u85 Z1107 85),(R u108 Z1859 108),(R (R Z2881 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨Z331,Z4126,Z331,Z331⟩,Z1328,(R Z2142 u58 58),Z3193⟩,⟨(R u14 Z690 14),(R u14 Z1517 14),(R u63 Z2401 63),Z3505⟩,⟨Z969,Z1725,Z2689,Z3733⟩,⟨(R u85 Z1159 85),(R u101 Z1932 101),Z2911,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1202,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨(R u65 Z434 65),Z1375,(R u124 (R u108 Z2255 108) 124),(R u124 Z3301 124)⟩,⟨(R u14 Z792 14),(R u63 Z1560 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3572⟩,⟨(R (R Z1015 u28 28) u52 52),Z1771,Z2792,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1228,Z2030,(R u121 Z3040 121)⟩,⟨(R (R Z507 u76 76) u78 78),Z1431,(R u14 Z2336 14),Z3323⟩,⟨Z903,Z1596,Z2607,Z3644⟩,⟨(R u85 Z1066 85),(R Z1814 u97 97),(R u63 Z2824 63),Z3829⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4106,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1282 u81 81),(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨(R u14 Z619 14),Z1500,(R Z2380 u78 78),Z3410⟩,⟨Z936,Z1646,(R u124 Z2675 124),Z3707⟩,⟨Z1129,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2885 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨Z346,Z4137,Z346,Z346⟩,Z1337,(R u108 Z2154 108),Z3200⟩,⟨Z749,Z1530,Z2437,Z3512⟩,⟨Z980,Z1729,(R u124 Z2693 124),Z3756⟩,⟨(R u85 Z1169 85),(R u101 Z1937 101),(R u57 Z2926 57),(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3977,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,(R u101 Z1998 101),(R u124 (R u121 Z2975 121) 124)⟩,⟨(R u65 Z450 65),Z1388,(R u124 (R u108 Z2266 108) 124),Z3306⟩,⟨Z812,(R u63 Z1566 63),Z2548,Z3578⟩,⟨Z1020,Z1782,Z2797,Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2047,(R u124 (R u108 Z3097 108) 124)⟩,⟨Z531,(R Z1441 u76 76),Z2343,Z3328⟩,⟨Z920,Z1608,(R (R Z2618 u52 52) u59 59),Z3653⟩,⟨(R u21 Z1078 21),Z1831,Z2842,Z3833⟩⟩,⟨⟨⟨Z183,Z4114,Z183,Z183⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),Z3178⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1506 14),(R u63 Z2385 63),Z3460⟩,⟨Z945,Z1654,Z2679,Z3713⟩,⟨(R u21 Z1140 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2897,Z3881⟩⟩,⟨⟨⟨Z378,Z4146,Z378,Z378⟩,Z1341,Z2170,Z3207⟩,⟨Z767,Z1541,(R Z2457 u44 44),Z3519⟩,⟨(R Z985 u81 81),(R Z1737 u33 33),Z2765,Z3761⟩,⟨Z1182,Z1958,(R u121 Z2930 121),(R (R Z3928 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3933 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨Z404,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u63 Z3227 63)⟩,⟨Z775,(R Z1552 u78 78),(R u108 Z2472 108),Z3545⟩,⟨Z995,Z1757,Z2770,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2019,(R u121 Z2980 121)⟩,⟨Z469,Z1393,(R u101 Z2317 101),(R Z3314 u127 127)⟩,⟨Z883,(R u63 Z1573 63),Z2588,Z3617⟩,⟨Z1040,Z1797,Z2806,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1251 57),Z2059,(R u57 Z3111 57)⟩,⟨Z554,(R u85 Z1478 85),(R u14 Z2348 14),Z3339⟩,⟨Z925,(R (R Z1631 u28 28) u64 64),Z2641,Z3661⟩,⟨(R u85 Z1103 85),(R u108 Z1846 108),Z2862,Z3861⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4122,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1315,(R Z2139 u44 44),(R Z3183 u58 58)⟩,⟨(R u14 Z683 14),(R u14 Z1514 14),(R u63 Z2392 63),Z3495⟩,⟨(R Z959 u17 17),Z1712,Z2686,Z3721⟩,⟨Z1154,(R u37 Z1910 37),Z2908,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1199,Z1983,(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),Z1370,(R u108 Z2205 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u14 Z781 14),(R u63 Z1557 63),Z2485,Z3568⟩,⟨(R Z1012 u52 52),(R Z1763 u97 97),(R Z2778 u53 53),Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1225,Z2025,(R u124 (R u121 Z3028 121) 124)⟩,⟨Z479,Z1425,Z2332,Z3320⟩,⟨Z898,Z1585,Z2592,Z3632⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1810,(R u63 Z2814 63),Z3826⟩⟩,⟨⟨⟨Z153,Z4075,Z153,Z153⟩,(R u121 Z1274 121),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨(R Z560 u76 76),(R u85 Z1490 85),Z2372,Z3385⟩,⟨(R Z930 u81 81),Z1641,Z2645,Z3670⟩,⟨(R u85 Z1108 85),(R u108 Z1862 108),(R Z2882 u52 52),Z3874⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,Z1331,(R (R Z2143 u44 44) u58 58),Z3194⟩,⟨Z724,Z1518,Z2421,Z3508⟩,⟨Z970,Z1726,(R u124 Z2690 124),Z3735⟩,⟨(R u85 Z1166 85),(R u101 Z1933 101),(R u57 Z2923 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1203,(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨(R u65 Z437 65),Z1378,(R u124 (R u108 Z2257 108) 124),(R u124 Z3302 124)⟩,⟨(R u14 Z793 14),(R u63 Z1562 63),(R u121 Z2516 121),Z3574⟩,⟨Z1016,Z1773,Z2793,Z3786⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1229,Z2031,(R u121 Z3041 121)⟩,⟨Z512,(R u124 Z1433 124),Z2340,Z3325⟩,⟨(R Z904 u17 17),(R Z1601 u127 127),Z2613,Z3645⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1818,(R Z2829 u53 53),Z3830⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4107,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1288,(R u121 Z2096 121),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u14 Z621 14),Z1501,(R Z2381 u78 78),Z3424⟩,⟨Z941,Z1648,Z2676,Z3708⟩,⟨(R u21 Z1130 21),(R u101 Z1889 101),Z2887,Z3878⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1338,(R u108 Z2156 108),Z3204⟩,⟨Z756,Z1533,Z2439,Z3514⟩,⟨Z981,Z1732,Z2696,Z3758⟩,⟨(R u85 Z1170 85),(R u101 Z1938 101),(R u57 Z2927 57),(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,(R u101 Z2000 101),(R u124 (R u121 Z2976 121) 124)⟩,⟨Z455,Z1389,(R u108 (R Z2271 u76 76) 108),(R u124 Z3307 124)⟩,⟨Z813,(R u63 Z1569 63),(R (R Z2562 u52 52) u58 58),Z3579⟩,⟨Z1036,Z1785,Z2798,Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1239 57),Z2051,(R u124 (R u108 Z3098 108) 124)⟩,⟨Z532,(R u21 Z1449 21),(R u14 Z2344 14),Z3331⟩,⟨Z921,Z1609,(R (R Z2619 u52 52) u59 59),Z3654⟩,⟨(R u21 Z1080 21),(R (R Z1839 u44 44) u52 52),Z2851,Z3835⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u14 Z672 14),Z1507,Z2387,Z3463⟩,⟨Z946,Z1655,(R u124 Z2681 124),Z3715⟩,⟨(R u21 Z1141 21),Z1905,Z2898,Z3882⟩⟩,⟨⟨⟨Z400,Z4150,Z400,Z400⟩,Z1353,Z2188,Z3208⟩,⟨Z769,Z1544,(R (R Z2458 u44 44) u64 64),Z3521⟩,⟨(R Z988 u81 81),Z1750,Z2766,Z3762⟩,⟨Z1187,(R u37 Z1959 37),(R u121 Z2931 121),(R (R Z3929 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
