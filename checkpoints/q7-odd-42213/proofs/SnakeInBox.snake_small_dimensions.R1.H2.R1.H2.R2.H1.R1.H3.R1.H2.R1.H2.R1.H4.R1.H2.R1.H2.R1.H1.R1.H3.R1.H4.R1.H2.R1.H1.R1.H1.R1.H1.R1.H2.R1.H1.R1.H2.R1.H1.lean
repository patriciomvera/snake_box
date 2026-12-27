import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2696160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066027552796) (lf 57349) (lf 57349)) (lf 35736342749213) (lf 12953575585) (lf 1958123)) (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 1925327) (lf 1974497)) (node (node (lf 83418980840616371454885892) (lf 1925187) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226767) (lf 51132995510293) (lf 3473719)) (node (lf 1261025489527685128) (lf 12819325083) (lf 9298167940976811344028) (lf 3375473))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 53330676293649) (lf 55531042054213) (lf 7584211023)) (node (node (lf 9961593105863934074886) (lf 13087703092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1384489) (lf 5436465223) (lf 3547567)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783081) (lf 1540282755446259734) (lf 3293511)) (node (lf 120407194837147) (lf 106115557187741) (lf 123710025195735) (lf 3473791))) (node (node (node (lf 2617368583) (lf 11274616867) (lf 2617368583) (lf 2617368583)) (lf 123708011454617) (lf 56630687948871) (lf 2056419)) (node (node (lf 114908697043081) (lf 117659958689846) (lf 114908697043081) (lf 114908697043081)) (lf 1925293) (lf 1712209) (lf 3375385)) (node (node (lf 84023517438318590189256710) (lf 15033262176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 14967070931) (lf 3539285)) (node (lf 88521223348365) (lf 35738356244535) (lf 12986944728738600452128) (lf 117657408552976))) (node (node (node (lf 40133852209159) (lf 14362632278) (lf 40133852209159) (lf 40133852209159)) (lf 55528088969221) (lf 1477224663142154308) (lf 2072701)) (node (node (lf 12013723795) (lf 12885778496) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 132506252353737) (lf 3424553)) (node (node (lf 118209782210711) (lf 16913358972) (lf 118209782210711) (lf 118209782210711)) (lf 170428463505430) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 122606352326811) (lf 106115691307167) (lf 1612349146650951718) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 53328528793625) (lf 869299194305052832) (lf 68727060930661)) (node (node (lf 110511187370117) (lf 116559507521576) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 1679437) (lf 3162371)) (node (node (lf 99516339626131) (lf 16912449603) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 117112149942421) (lf 3277117)) (node (lf 720660063086346376) (lf 35738222026805) (lf 53332690034775) (lf 3506545))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (lf 123705863954589) (lf 97926681115943859833552900) (lf 110620845065368920025317422)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 1333088032240467976) (lf 5302181903) (lf 3178765)) (node (node (lf 17044108140563) (lf 15772319828) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 122060220809414) (lf 3457353)) (node (lf 981886983952629915) (lf 106115557138605) (lf 123710025097375) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 303139) (lf 98531217821735768159698950) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 12214689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532067) (lf 53331750395977) (lf 3490073)) (node (node (lf 118207768879251) (lf 15435874404) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 1810525) (lf 3490135)) (node (lf 121508719763613) (lf 35738356211743) (lf 15101321377) (lf 9664552976))) (node (node (node (lf 40134925950981) (lf 1335396) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 13490512069) (lf 16980484285)) (node (node (lf 15944596496403) (lf 13422362691) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 8855378520966094717072) (lf 3244331)) (node (lf 7896026205551489900690) (lf 104465887019158) (lf 121510733455517) (lf 3539301)) (node (lf 105014032031895) (lf 864796144299327646) (lf 15503777959) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 10469802012) (lf 1335431) (lf 1335431)) (lf 35736342732825) (lf 1614019) (lf 110016824881924623630434348)) (node (node (lf 7379454313395251101828) (lf 126455112319016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875314855) (lf 14027432133) (lf 3252619)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 117112082825364) (lf 3440961)) (node (lf 87971199107208) (lf 35738221977629) (lf 53332690001951) (lf 3187075))) (node (node (node (lf 13221601413) (lf 117658348077086) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 918844288368394372) (lf 1974385)) (node (node (lf 113810124955783) (lf 15772057652) (lf 113810124955783) (lf 113810124955783)) (lf 11879653541) (lf 14966989007) (lf 3326223)) (node (node (lf 47830836387863) (lf 14362116182) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 999917328870719638) (lf 3195211)) (node (lf 33537051025429) (lf 139101174472861) (lf 1008928926708973726) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 127008023109831) (lf 1024085)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 53331750363153) (lf 3522847)) (node (node (lf 100615582834823) (lf 16912449636) (lf 100615582834823) (lf 100615582834823)) (lf 103366241173652) (lf 51133398294557) (lf 3178845)) (node (lf 6936696433977169445004) (lf 4362592287) (lf 1053968771877191842) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 1335403) (lf 40134926082057) (lf 40134926082057)) (lf 774711505958748292) (lf 936859236700815496) (lf 25636487262)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 4228243471) (lf 14430150867) (lf 3211569)) (node (lf 18143619768341) (lf 4094124059) (lf 123709890928797) (lf 3506535)) (node (lf 122606218043535) (lf 11806208975238779502624) (lf 1892521) (lf 10201423896)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293661) (lf 1613893) (lf 1957999)) (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298439) (lf 13758931085) (lf 3350935)) (node (node (lf 117110136316053) (lf 15772221512) (lf 117110136316053) (lf 117110136316053)) (lf 62125695639569) (lf 52232641372183) (lf 3547567)) (node (lf 32437539397651) (lf 68723839311901) (lf 6376087639) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 10604077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 56630151028807) (lf 1657386792662171696)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 876589) (lf 13893165199) (lf 3277077)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 14967087323) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 53332690051153) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (lf 24741763391493) (lf 7896134315035445444742) (lf 696373)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 114912858284177) (lf 3309863)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 68725987057741) (lf 3375457)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 61029808136231) (lf 92369177608216))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 56628003282983) (lf 1794253) (lf 210014103650366)) (node (node (lf 46732801155093) (lf 819267) (lf 46732801155093) (lf 46732801155093)) (lf 11879702671) (lf 14430134419) (lf 3506485)) (node (lf 10330320810210796666888) (lf 12685107379) (lf 139103053717661) (lf 3244399)) (node (lf 8191210140627843104910) (lf 1441187619047604256) (lf 131956832010408) (lf 86871887822876))))) (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (lf 53328528793629) (lf 106115557105825) (lf 1925347)) (node (node (lf 92918464454789) (lf 11274838056) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137479) (lf 1794243) (lf 1974465)) (node (node (lf 86321931657363) (lf 1925315) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 6241820693) (lf 3506487)) (node (lf 1261025489527668744) (lf 16845889723) (lf 9298167940976811278492) (lf 3441009))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 88521357631641) (lf 46734143692805) (lf 7584210991)) (node (node (lf 9961593105864873598982) (lf 109963242962996) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26940786663433) (lf 7449747535) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 14227898452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524493969) (lf 1540282755446259734) (lf 3342663)) (node (lf 120407060603027) (lf 103916399665309) (lf 123710025195679) (lf 3506559))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (lf 8265006124671624773784) (lf 56630687883271) (lf 2056403)) (node (node (lf 114910844559501) (lf 123157516910646) (lf 114910844559501) (lf 114910844559501)) (lf 1433763) (lf 53331750412361) (lf 3408153)) (node (node (lf 84023517546408279781031942) (lf 15772418144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824083) (lf 16846151899) (lf 3359063)) (node (lf 103914654638229) (lf 35738356244511) (lf 1585320401457250336) (lf 123154966773776))) (node (node (node (lf 40134925950983) (lf 15033172003) (lf 40134925950983) (lf 40134925950983)) (lf 55528894341157) (lf 1477220814650114056) (lf 1711436585126035516)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 123709085524113) (lf 3457321)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (lf 170427993604118) (lf 123709890978005) (lf 3514795)) (node (lf 105014166282391) (lf 105015911309471) (lf 16040911075) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 35736342749201) (lf 1597507) (lf 62129722662989)) (node (node (lf 92919001391241) (lf 117659019165736) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 6241787981) (lf 3187075)) (node (node (lf 117108525670547) (lf 16913031292) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 121510330671253) (lf 3350935)) (node (lf 720660063086346376) (lf 35738222026781) (lf 6510338139) (lf 3539313))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (lf 88521357598865) (lf 117111747322053) (lf 131407143362735)) (node (node (lf 96217938927759) (lf 12080414772) (lf 96217938927759) (lf 96217938927759)) (lf 1333091880732508168) (lf 7449862223) (lf 3293453)) (node (node (lf 30238247673875) (lf 131955623329876) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 122060220809366) (lf 3490121)) (node (lf 981886983818403986) (lf 106115557138589) (lf 122610245099679) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 319523) (lf 118211393167559) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 15772074038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925307) (lf 62127843418185) (lf 3522841)) (node (node (lf 87421443301511) (lf 876644) (lf 87421443301511) (lf 87421443301511)) (lf 103915996995749) (lf 53332555817045) (lf 3539287)) (node (lf 103914386137229) (lf 4362592311) (lf 15101305041) (lf 15771762704))) (node (node (node (lf 22541666230281) (lf 15435874339) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 14027399367) (lf 16980353213)) (node (node (lf 29138736029715) (lf 13423370312) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 8855446076609906966672) (lf 3260715)) (node (lf 7896026202252887867526) (lf 100617260679318) (lf 139103053766813) (lf 3359079)) (node (lf 105014032031887) (lf 864796144299262110) (lf 1071983720075411622) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (lf 53328528777241) (lf 1630403) (lf 110016824868412175078228012)) (node (node (lf 9887797121270329483268) (lf 11275165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059360903) (lf 14832771277) (lf 3260675)) (node (node (lf 117108525703317) (lf 13422592072) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 990909030104334484) (lf 3473729)) (node (lf 87971199090824) (lf 68723839311925) (lf 6510338127) (lf 3219847))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 954875284410613892) (lf 62129856946257)) (node (node (lf 927828394321764486) (lf 131953475846196) (lf 927828394321764486) (lf 927828394321764486)) (lf 11342749833) (lf 16040730831) (lf 3457297)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827497320616) (lf 6376104027) (lf 3244363)) (node (lf 51129237069845) (lf 103915996946589) (lf 1008928926708908190) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 118211393151111) (lf 1024053)) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 62127843385361) (lf 3178789)) (node (node (lf 118207768879239) (lf 15435915366) (lf 118207768879239) (lf 118207768879239)) (lf 99517749035156) (lf 53332555767885) (lf 3277149)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 59930162274341) (lf 86871619387416))) (node (node (node (lf 79790579942186610048679940) (lf 1925283) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 810740302977712260) (lf 12175328519692063703106) (lf 25636487230)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 14698586323) (lf 3375413)) (node (lf 13745439023113) (lf 4228341787) (lf 123709890863261) (lf 3539303)) (node (lf 122608365592727) (lf 1441187619047702576) (lf 1974473) (lf 15771828248)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 46734412161093) (lf 7584211047)) (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 6715398561535624495238) (lf 14832738445) (lf 3449251)) (node (node (lf 99516339626117) (lf 131954818023496) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446929) (lf 188022797295686) (lf 3178821)) (node (lf 50029725442067) (lf 33538661785629) (lf 6376087583) (lf 3383707))) (node (node (node (lf 1105927) (lf 15771877406) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 56630687899719) (lf 1657386792661942320)) (node (node (lf 82209907429036952849072140) (lf 13087719478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 10994736881380318609442) (lf 16040845519) (lf 3211543)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 14832853203) (lf 3359055)) (node (lf 86322065875085) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 14227767331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528357437477) (lf 8486430125394151096454) (lf 16980599003)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 123709085573265) (lf 3326247)) (node (node (lf 118209782145171) (lf 16107044971) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 53332555702301) (lf 3408225)) (node (lf 1302559) (lf 106115691405471) (lf 196819964190790) (lf 98966247473176))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 30239321546759) (lf 1925325) (lf 2072817)) (node (node (lf 29139004465157) (lf 1597540) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 14698569875) (lf 3522869)) (node (lf 10330320810210796666888) (lf 12685107355) (lf 139103053652125) (lf 3285391)) (node (lf 8191210140627843072142) (lf 1441187618913386528) (lf 893035) (lf 10940022812))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 18144022437905) (lf 12953559217) (lf 2056427)) (node (node (lf 110510650499205) (lf 13087604776) (lf 110510650499205) (lf 110510650499205)) (lf 88858040197222780681601030) (lf 1925339) (lf 1843393)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3522871)) (node (lf 88520954929301) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 3457393))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 88521357631633) (lf 55530236715013) (lf 7449927759)) (node (node (lf 87420906365063) (lf 116560312827956) (lf 87420906365063) (lf 87420906365063)) (lf 26940786647049) (lf 6375989319) (lf 3293449)) (node (node (lf 7822122132367603810436) (lf 126458065109076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783057) (lf 118211661586583) (lf 3375433)) (node (lf 102815008776339) (lf 139100906021045) (lf 123710025162959) (lf 3539327))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 12214632502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 62127843434569) (lf 3424537)) (node (node (lf 87421443301523) (lf 131956428636256) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 14967070875) (lf 3424599)) (node (lf 103914654638221) (lf 4362592315) (lf 1585320401323032608) (lf 9664495632))) (node (node (node (lf 22541666164741) (lf 15033720928) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 1477224663142154248) (lf 16980599005)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 132506252353681) (lf 3506473)) (node (lf 6715326495144419672198) (lf 1396149973036613654) (lf 123709890977949) (lf 3539297)) (node (lf 122608365609119) (lf 105015642808479) (lf 15504007367) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 53328528793617) (lf 565315) (lf 62129722662957)) (node (node (lf 110511187435657) (lf 123156577386536) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 6241755205) (lf 3195139)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 120960574963908) (lf 3375425)) (node (lf 87971199107220) (lf 68723839311931) (lf 53332690001999) (lf 3252619))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (lf 106113677910169) (lf 117111478853765) (lf 1080995317913796814)) (node (node (lf 113810124972175) (lf 126455917625396) (lf 113810124972175) (lf 113810124972175)) (lf 1333091880732491784) (lf 100949364644900102929432590) (lf 3211535)) (node (node (lf 47830433718291) (lf 138552693194836) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 118211594469526) (lf 3539273)) (node (lf 981886983952621714) (lf 139101174472885) (lf 122609976598687) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 1351843) (lf 127008023060679) (lf 137454121795762)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1053944579064430754) (lf 62128917192781) (lf 3522845)) (node (node (lf 100615985504407) (lf 1925220) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995733) (lf 68725987057755) (lf 3359067)) (node (lf 121506572181645) (lf 35738356146207) (lf 15101304993) (lf 131951059927056))) (node (node (node (lf 40133852274697) (lf 15436374118) (lf 40133852274697) (lf 40133852274697)) (lf 99517413499013) (lf 13490512009) (lf 1139548160517701820)) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (lf 3154436111) (lf 8855446076609906933904) (lf 3309867)) (node (lf 7896026205551422750854) (lf 104465886920854) (lf 123709890928845) (lf 3424615)) (node (lf 122606218076303) (lf 864796144030826654) (lf 1974503) (lf 10201366552)))) (node (node (node (node (lf 1335443) (lf 10469859356) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 1728707) (lf 1135039063399415980)) (node (node (lf 9887797121271134789636) (lf 15771959336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005875364007) (lf 14027432077) (lf 3293443)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 120960574849172) (lf 3506497)) (node (lf 32437673631771) (lf 35738221912093) (lf 53332689936415) (lf 3391869))) (node (node (node (lf 13221666949) (lf 10604019742) (lf 13221666949) (lf 13221666949)) (lf 88521223381137) (lf 1630279) (lf 62129856716849)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 792726454291169416) (lf 14027448463) (lf 3522833)) (node (node (lf 47830433718279) (lf 14362173526) (lf 47830433718279) (lf 47830433718279)) (lf 8855301943827497287824) (lf 6241869851) (lf 3260747)) (node (lf 51131384569877) (lf 139100905971885) (lf 1008928926440472734) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 1351717) (lf 127007486173319) (lf 827477)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 62128917192721) (lf 3211559)) (node (node (lf 118209782161559) (lf 15772467302) (lf 118209782161559) (lf 118209782161559)) (lf 846776247694688404) (lf 68725987057749) (lf 3293533)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 1603340847750348836) (lf 10200834072))) (node (node (node (lf 79791760533807327459983364) (lf 16107044899) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1368103) (lf 1695949) (lf 25636356158)) (node (node (lf 29138736029701) (lf 15033172035) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 14295916691) (lf 3391797)) (node (lf 18143619768329) (lf 1414164371881811994) (lf 139103053717709) (lf 3309933)) (node (lf 7010483411371519295630) (lf 1441187619047702560) (lf 1974441) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (lf 53328528744465) (lf 55530505183301) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 117108525670533) (lf 138551887888456) (lf 117108525670533) (lf 117108525670533)) (lf 91880723694654925561987088) (lf 188022797295638) (lf 3211591)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 6376054863) (lf 3408255))) (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (lf 106113677861009) (lf 47833655336967) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072136) (lf 109963377180726) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433773) (lf 14966972559) (lf 3277079)) (node (node (lf 47832446984199) (lf 15033204832) (lf 47832446984199) (lf 47832446984199)) (lf 12148170899) (lf 16846135515) (lf 3178833)) (node (lf 103914386186381) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 8486466157489704943750) (lf 16846119099)) (node (node (lf 12013707411) (lf 12885721152) (lf 12013707411) (lf 12013707411)) (lf 11879686285) (lf 114912724066449) (lf 3375401)) (node (node (lf 100615985488007) (lf 16108052592) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 68725987057693) (lf 3440993)) (node (lf 86441664369572614550798358) (lf 106115691372719) (lf 196819964190758) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 56628540153895) (lf 1695939) (lf 2072801)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 8043744303020015894674) (lf 3359031)) (node (lf 1261025489527685140) (lf 16845873339) (lf 9298167940976811344076) (lf 3309935)) (node (lf 8191210140077751713934) (lf 106115691421873) (lf 909419) (lf 92369446043676))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 35736342749209) (lf 12953559201) (lf 1941613)) (node (node (lf 92919001325701) (lf 109962437656616) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 138554573062336)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 121510330785989) (lf 3391803)) (node (lf 88520954929289) (lf 1548349) (lf 1826911) (lf 3482023))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 106113677910173) (lf 55531042021381) (lf 7449927727)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 1333091880732508196) (lf 7449731143) (lf 3326217)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 122609976533143) (lf 3424585)) (node (lf 837756402579759250) (lf 139100906021021) (lf 123710025162911) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 1335331) (lf 98531217785703672605851654) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 126456051843126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 62128917192783) (lf 3473689)) (node (node (lf 100615582834835) (lf 138553498501216) (lf 100615582834835) (lf 100615582834835)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3473751)) (node (lf 121506840682637) (lf 35738356211759) (lf 15101321437) (lf 126453501706256))) (node (node (node (lf 40133852209157) (lf 819235) (lf 40133852209157) (lf 40133852209157)) (lf 88255274414894044026257412) (lf 1477224663142137864) (lf 16980598973)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 8855446076609906966728) (lf 3522857)) (node (lf 7895918115861830975622) (lf 104465887019174) (lf 139103053766869) (lf 3391845)) (node (lf 87421577519247) (lf 864796144299327662) (lf 15504007335) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 53330676293663) (lf 581699) (lf 68726792233005)) (node (node (lf 110512261243017) (lf 11275108392) (lf 110512261243017) (lf 110512261243017)) (lf 100616656707719) (lf 7315628109) (lf 3227907)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 120960574963860) (lf 3408193)) (node (lf 84122707067016) (lf 35738221977645) (lf 6510338135) (lf 3449251))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (lf 123705863954585) (lf 117111747289221) (lf 1080995317913600174)) (node (node (lf 113811198713999) (lf 12080472116) (lf 113811198713999) (lf 113811198713999)) (lf 11342766217) (lf 14027448519) (lf 3293455)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 122060220711062) (lf 3162443)) (node (lf 1286173) (lf 106115557073053) (lf 1008928926708973774) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 118210990497927) (lf 1024101)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 62128917192777) (lf 3359007)) (node (node (lf 118208171548823) (lf 16107044964) (lf 118208171548823) (lf 118208171548823)) (lf 103366241173668) (lf 53332555816989) (lf 3391835)) (node (lf 121508719730829) (lf 4362592303) (lf 1013431976714698912) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 1925155) (lf 40134926016521) (lf 40134926016521)) (lf 810742502202319010) (lf 13490495625) (lf 7449862207)) (node (node (lf 15944596496389) (lf 14228676692) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 8855446076609772716176) (lf 3326251)) (node (lf 1253401) (lf 855784546461073558) (lf 139103322218709) (lf 3457383)) (node (lf 105014031999119) (lf 1581121) (lf 1892553) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 15771861020) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 1859779) (lf 1080994218401956012)) (node (node (lf 86321394720901) (lf 131952670539816) (lf 86321394720901) (lf 86321394720901)) (lf 127005338427527) (lf 14832738501) (lf 3326211)) (node (node (lf 117108257235077) (lf 13422649416) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446953) (lf 1761367) (lf 3522881)) (node (lf 50029859676187) (lf 68723839311917) (lf 6510338079) (lf 3416479))) (node (node (node (lf 13221798021) (lf 126454441230366) (lf 13221798021) (lf 13221798021)) (lf 106113677893785) (lf 47834058006599) (lf 1657386792662171728)) (node (node (lf 927837191354310790) (lf 105565330604086) (lf 927837191354310790) (lf 927837191354310790)) (lf 385069) (lf 14966972615) (lf 3178773)) (node (node (lf 47832447000599) (lf 15772336214) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827363070096) (lf 1558297154291458074) (lf 3293515)) (node (lf 85835946946058649289785356) (lf 139100905971869) (lf 1843297) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 13422362659) (lf 13355901063) (lf 13355901063)) (lf 29140078370853) (lf 127008023044231) (lf 827445)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 101553901283135817486237712) (lf 3227943)) (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 53332555767837) (lf 3318163)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 1892455) (lf 10939990040))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 1679555) (lf 210014103650366)) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 14698602707) (lf 3473717)) (node (lf 18143619751945) (lf 12819341499) (lf 121510330736797) (lf 3342701)) (node (lf 8191075032088930599054) (lf 11806208975238779502624) (lf 1646761) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (lf 53330676293657) (lf 42336097181701) (lf 62129856897071)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 8486322021408760414342) (lf 1695823) (lf 3514795)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 188022327394326) (lf 3227975)) (node (lf 102815008792731) (lf 106115557187765) (lf 6376054815) (lf 3441023))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 123705863905425) (lf 56629748359175) (lf 1974449)) (node (node (lf 97316510998665) (lf 116560447045686) (lf 97316510998665) (lf 97316510998665)) (lf 1532077) (lf 8781650092566125265038) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 126458870415456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 14832853147) (lf 3391829)) (node (lf 121506572230797) (lf 1564735) (lf 1585320401457348640) (lf 116557896908816))) (node (node (node (lf 22541666164743) (lf 14362001443) (lf 22541666164743) (lf 22541666164743)) (lf 55528894308389) (lf 1646665) (lf 1135045110511911098)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 12684992677) (lf 123709085556881) (lf 3408169)) (node (node (lf 118208171532423) (lf 16912449643) (lf 118208171532423) (lf 118208171532423)) (lf 170428463505446) (lf 68725718556701) (lf 3473761)) (node (lf 86441664369572614550765582) (lf 106115691372703) (lf 196819494158374) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 100066832859176) (lf 110511187370119) (lf 110511187370119)) (lf 30239724199943) (lf 1794255) (lf 2072769)) (node (node (lf 83417800140907063963435012) (lf 15436636262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745419407) (lf 1744981) (lf 3424567)) (node (lf 1261021641035644936) (lf 12819325107) (lf 8265136760400524181660) (lf 3342703)) (node (lf 1318945) (lf 12953575613) (lf 1941739) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259610083c907e9 0x1d724b3c43b0a35 0x25ae36289698f1e 0x19d24b6c33906d1) (w 0x15c25f496f87ae 0xbec0d685a903f6 0x1d9a17dc2c505ee 0x1d0c29047678f2e)) (q (w 0x25c60c086c10d46 0x1e6c3a149738b22 0x14844bbc72512eb 0x177a4bcc43b08c6) (w 0x1a763a3869d0ede 0x1e6c37e497b8a42 0xd844bfc6c112fb 0x25ba4c1c17d1303))) (q (q (w 0x1e5c3ca49858b2e 0x124c4c75b130f 0xd7a4c5c05f00ca 0x99415d83d504ee) (w 0x1a2c34886d30dd2 0x99600286890d1e 0x19ca4c6c13702f9 0x2a4064498f8c36)) (q (w 0x6b24c8c487013a 0x264e0e981d906f6 0x14744cac9750d81 0x26660368181132f) (w 0x1d1434d879f0ce9 0x267609d83609337 0x624cfc79b0f31 0x14724d0c1450296)))) (q (q (q (w 0x4ec2cf89a39336 0x1694225852e934b 0x4842168510934f 0x1a8c3cc86769353) (w 0x19fc33e88da9357 0x251c34288e6935b 0x8bc0c849af935a 0xf6c1f082cc9363)) (q (w 0xf8608c850e87b7 0x26ce1f889ab0e19 0x1d624dac7970e1d 0x26e63cc89b78f36) (w 0x17bc46a49bb8b86 0x19d24dfc8df137b 0x1c344e0c6a30f32 0x27163ac85c29387))) (q (q (w 0x271e3b787870e8d 0x1db434d879f0cf1 0x1a6e3cb873e8cf3 0x146c39fc9b70e85) (w 0x26ae4d58758936f 0x1d8c3b045bd8b7a 0x170c4e5c7151393 0x273e4da86f4939b)) (q (w 0x27463d189c90b81 0x14aa4e9c44d0a59 0x1a7c3d149d58b4e 0x27664dd867493af) (w 0xfea4edc42b0a19 0x113c29749dd939a 0x27861e5867493bf 0xfe24f1c79b0e19))))) (q (q (q (q (w 0x1e6435189e58e1a 0x4fa4f4c67313cf 0x25f4386413f8d76 0x27b61fc835f13d7) (w 0x202a4f7c22303e9 0xb324f8c7ff0232 0xf2c1fc43298652 0x27d637e835e93e7)) (q (w 0x19b24fbc3bf07f1 0x1e02303c5490c0e 0x27ee3b589f98f36 0x27f649681191169) (w 0x27fe45981191255 0x11cc37687570e6d 0xa3c1b54a018576 0x281619e83509407))) (q (q (w 0x12a428d4a07821a 0x282e22780189413 0x1bbe15d86990ddd 0xfe2506c4f10a1d) (w 0x26e44b74a0f939a 0x44c4524a118b82 0x19da4f8c9f10222 0x15e42874a138c36)) (q (w 0x1a7c38a83f8942b 0x1a6435f47618ec2 0x285e16c82cc8d7f 0x14b250cc7970de9) (w 0xedc1a84a1b889e 0x278c3cc4a1d8672 0x287e4f3867693c7 0xfea510c9e70ce9)))) (q (q (q (w 0x104c50549cf939e 0x8e411188329417 0x28963cd876a9447 0xaea513c64b06d5) (w 0x27e43cc46ed8dda 0x13ec0d185468f33 0x27e630c86768347 0x1472514c9e7131d)) (q (w 0x28ae3ac86a30e86 0x4440c94a2d8b86 0x20ac00c4a2f846e 0x54c0a4882b903e) (w 0x26844184a31829e 0x28ce518886111e6 0x23bc42e89a1105d 0x9441b5884a9343))) (q (q (w 0x27ac1fa4a35849e 0x28e632b8912946f 0xd2251dc64f1225 0x273e12f8317139e) (w 0x62a51ec3cb07e9 0x1740c94a3f811a 0x290e10b85c09483 0x1fb21aec9eb06b9)) (q (w 0x194c3fb4a458c9e 0x2926332864c948f 0x27d2525c58713c1 0xf2c4f649f58d46) (w 0x29361e5835e93db 0xd7a37ec6a30dfa 0x1e5251bc3cb146e 0x1e5c36f4795936a)))))) (q (q (q (q (q (w 0x43c0c949b58dea 0x1b843c78710949f 0x294e2a285ae94a3 0x29560fd81f5096e) (w 0x199632686650a1d 0x28da52bc6fd0e19 0x163c28d4a598432 0x297632b87ec94b7)) (q (w 0x14ac01a80d90031 0x14f42a1850d0a1e 0x83c3e94a5f89e2 0x298e12a82a694c3) (w 0x1c0c34f87490a35 0x1a7e1e5858f06be 0x1e7c3a2c78f0e89 0xfe2533c51b14cb))) (q (q (w 0x146a534c20f07a2 0x1c9a351c6a30e86 0x29ae3ae87438f1e 0x29be2e18a6d88ca) (w 0x1e7c37fc78f0dfd 0x29ce33a835f14e3 0xb3253ac06f0f4d 0x1e3c3704a77876a)) (q (w 0xe961d28a7694f3 0xce41a94a7786a2 0x29f632a87ec94f7 0xd424fac9f50e49) (w 0xee41664a7f870e 0x26e433a43a7874e 0xf442cb89d88773 0x7dc1c083e693b3)))) (q (q (q (w 0x1a6434b4a8183f6 0x1a6619e80e48d2f 0xd441f182df0599 0x2a0e19c896d06a6) (w 0x1c0c3a4c7630e91 0x28160848a04950b 0x2a1e1b483bf0ce9 0xb32544c25f054d)) (q (w 0x46c50e4a8b867e 0x2a3e1e58a72951b 0x1f9a548c65b0c99 0x133c2e14a938cb2) (w 0x2a5e4e583f4952b 0x26dc2df4a998b7e 0x237421088d4936f 0x2a7626785c49537))) (q (q (w 0xd8a54fc31707f1 0x4c44b94a85950a 0x1cae3b1872a92e7 0xaac2328aa18dca) (w 0x1b2a551c317099e 0x2a960c186cb8d42 0x170a553c1270301 0x3cc3ff4aa989aa)) (q (w 0x1a4434780049557 0x244c304891a955b 0x87c1e58a9e955f 0x221c46a88bd1236) (w 0x2ac60358180953f 0x2ace2c785971061 0x22aa55ac07108c5 0x1dfa55bc8a30842))))) (q (q (q (q (w 0x49c0be477f8dde 0x29fe0738a7e9573 0x2aee3fe80711011 0x93c14a8a8b06d1) (w 0x2af619c834e9517 0x22c2370c9690dc1 0x1a8437349698672 0x1c1635087048dcf)) (q (w 0x1c455fc4cf08c9 0x1bee35086fa9583 0x1182561ca6b0b89 0x1ba415d4ac5899e) (w 0x1cce39984728dd3 0xb32563c39f0599 0x200c1d1c3b30746 0x1c444b4ac991c6))) (q (q (w 0x1e1c3c24acb899e 0x1182566c75f0f0b 0x10842e28acf94d6 0x19544a84ad1899e) (w 0x2b56210846095a7 0x1b0a56bc1a10a8d 0x237237ac6f50f2e 0x19544894ad98caa)) (q (w 0x2b7618b8a8895b7 0x253a56fc72b08c1 0x1a843c54ae18caa 0x1354350c7170c7a) (w 0x2b96019835095c7 0x22aa573c2df06a1 0x1b02574c6550cb2 0x1e1c3944aeb8dfa)))) (q (q (q (w 0x2aaa576c6c70e53 0x2bb40c14aab81f2 0x133c26a87bc95df 0x2bce04b81d895e3) (w 0x1ec257ac71107f1 0x2afa57bc07100da 0x262a55fc07115de 0xd92347c6910d1e)) (q (w 0x2bac0c14691825e 0x87c10988029317 0xd944bf818095d7 0x2be634d86c292ff) (w 0x1a2634586890009 0x1022345c3d70d21 0x2a1428f469187be 0x1b8e3c386e295f7))) (q (q (w 0x155c2df4afd8d8e 0x2c06099818095ff 0x25ca581c25f11b9 0x1e3c36249738412) (w 0x5f4582c7110d8b 0x5f2584c3f9160f 0x26da585c12701ce 0x155c4004b0d8b1e)) (q (w 0x2c460988824961f 0xbcc31483c50efd 0x60a179c6710cea 0x2c4e07a877f80ce) (w 0x231258ac6350b85 0x195c46e4b178cae 0x125c2b384869633 0x116427885110a1e))))))) (q (q (q (q (q (q (w 0xce453b4b1b8826 0x223a53bc24f0536 0x1d642df4b1d8c9e 0x2c865828180963f) (w 0x16fa591c0710301 0x193c4914b258b1e 0x84c2ae8b1e964f 0x2ca6329892c963f)) (q (w 0x752595c0f50305 0x1cfc2e14b2d833a 0x602597c5210e7f 0x195c4a84aed95da) (w 0x20b403888209663 0xf442cb86749667 0x2cde2c7888a966b 0x39259cc54d1619))) (q (q (w 0x1d9259dc10b033a 0x2cf62df80e7154a 0x248a59fc79b0e49 0x12542734b418cae) (w 0x28525a1c0cd018a 0xf5c4d24b4589ea 0x2d1e32c88d6934b 0x6425a4c1a103a9)) (q (w 0x2d360468b4b8456 0x24dc5a7c4f10a55 0x133c4954b519252 0x2d56047819296a7) (w 0xfea5abc31b07ed 0xea45634b59862a 0x2d6e16f83bc958f 0x173a1aec35d07f1)))) (q (q (q (w 0x2c1c1fd4b5d8b4e 0x2d7e2788510960f 0x2d861cc821107f5 0x2d8e2cf83d10ce9) (w 0x60a5b2c14d06d1 0x2d9e03882ab15fa 0x59a5b4c0710555 0x5ea5b5c0150022)) (q (w 0x186c3384b6d932a 0x2dc627180c896df 0x2dce0ca81971401 0x19c25bac7990c75) (w 0x2dde3b6878f0f3e 0x19d25bcc78f0f3d 0xfaa4ebc6c913ae 0x59a5bdc2bd057e))) (q (q (w 0x5a25bec009000e 0xb7c1a8833d0672 0x2df45b5827304e2 0x9ce1bb83bc82d3) (w 0x2dae019811b157a 0x2af25bfc5a50a51 0x14b2572c33915ca 0x1ef25c0c15b09f2)) (q (w 0x2b1a5c1c07100d6 0xb325c2c3ad12c2 0xd3a1d0c3a1075e 0xebe15f833b04e2) (w 0x2e1e02b805906d5 0x1e0a5c4c97708c5 0x1db431c8b8b8f1e 0x2e3e17e829c971b))))) (q (q (q (q (w 0x2e463258a2706d2 0x17725c9c7810c75 0x2e342ee4b9584ea 0x6425cbc609171b) (w 0x2e1c5c74b998096 0x554296836b06d2 0x2e5e30d8b96971f 0x4540c9802906a5)) (q (w 0x2e762cf896e9737 0x18e25cfc61b0bb5 0x19e42ee4ba18c36 0x2e961eb859f1747) (w 0x1dba5bccb790ed9 0x55451a476f8f0e 0x17cc4954b8f971e 0x293a5d4c90d174f))) (q (q (w 0x17a41b54bab8112 0x49c1b54bad8a5a 0x9c0c64baf84ea 0xddc5ad4bb18322) (w 0xd5a5adc35306a2 0x2e2c3934bb38222 0x1bc26984670c7a 0x2e2e05583048e4f)) (q (w 0xe125dac29506cd 0x299428e4bb7833e 0x9c01483569773 0x24ac30d89249777) (w 0x24e421d891a977b 0x285e17b8a16977f 0xd3a5e0c1190a21 0x134c2334bc38c92)))) (q (q (q (w 0x2f1e2788bc0978b 0x14ba34bc6970009 0xa641b54bc98b42 0x2e9630d8ba49797) (w 0x2f36466813b1079 0xef25e7c37707d5 0xbf41b54bd1858a 0x26ca5e9c33912da)) (q (w 0x2f4c5e749b38c36 0x2b9c1a94bd592da 0x24003816c95cf 0x2f6618b89b297af) (w 0x2f6e2cf83d11365 0x1f325eec3bf06d9 0x64a5efc317062a 0x1c6438b4be18b9a))) (q (q (w 0x2f8e3d283f70e2f 0x177a1fbc3d107ed 0x2ee45b14be58876 0xb641994bb98b3e) (w 0x2f4c5418bd497cf 0xd4a5f4c33906a2 0xc644b14beb84e2 0x1440624bed8f9e)) (q (w 0x37c3264bef8096 0x1dac59f846297e3 0x3c00381248ed7 0x2fce02a8366967f) (w 0x10ec30d86790bc1 0x1db63c7876c97eb 0x14423c7c56f0a1d 0xc644724bf78056)))))) (q (q (q (q (q (w 0x2f8c5b14bf98f6e 0x1c643684be387a2 0x2fee0a6818c8da3 0x2ff64ac83991025) (w 0x279e5b183d113cd 0x2d8e19c833d02d9 0x93401782e104e1 0xa7e127829e97ff)) (q (w 0x18b232fc6050cbd 0x104c22e462d8c02 0x116e209845a88bb 0x11622e8c4170ba1) (w 0x105427e44598826 0x10ce208843289fb 0xa6a218c4110861 0x93c14e429b849e))) (q (q (w 0x18be300862e853b 0x185230bc5ff0c2d 0x93413846158bfe 0x9be126826e84e3) (w 0x184a50bc24d142d 0x17ec30846138bf6 0xa1612582848c23 0x10a2143c24b050d)) (q (w 0x103c2224429881a 0x11262078448888b 0x18a2223c40f088d 0x92413346298bfa) (w 0x2b264278ac884cf 0x28221d7c2c9075d 0x120c52f4a098b3a 0x1c9e18c872694bf)))) (q (q (q (w 0x2a0a17cc2f905f5 0xd645c742fb97a6 0x264600989909507 0x12132c24904c9) (w 0x1a3400246958d2a 0x1634980048d1b 0xdd215dc6eb0575 0x1cbc23943758e0e)) (q (w 0x1bae39884728d27 0x11ca383c73508e5 0x1ce4239472f8e6e 0x12b639d84ac88e7) (w 0x14da398c74d0a6d 0x1e6c36745378e9e 0x12b63cd84ac8d9f 0xdd2398c79b0e61))) (q (q (w 0x1e5c29b43758f2e 0x1ace3c386b28a6f 0x1b32364c7630d91 0x1c6435a46cd8e32) (w 0x1a4e3c886928d6b 0x1baa346c7930d19 0x1e3436b46eb8f26 0x1c663c6871e8daf)) (q (w 0xaea002c77b0009 0x1dec38342bb8ef6 0x1a963ab86a48e0f 0x1aba355c7570d55) (w 0x1d5c39046af8eae 0x1c863ab87548e3f 0x1cba34ac7570d29 0x1c2c358472f8eae))))) (q (q (q (q (w 0x1b6e38586da8d63 0x62353c70b0d4d 0x11f400c470b9206 0x105620a801888fb) (w 0x62208c4110031 0x102c00c473590a2 0x104e20980188817 0x6220bc4170031)) (q (w 0x120c00c447788ee 0x1cde44280188907 0x6239cc8fb0031 0x23bc00c473b91d6) (w 0x1d3e46980188e9b 0x623aac90b0031 0x23cc00c4757920e 0x1dee45d80188ec7))) (q (q (w 0x623c3c8ff0031 0x23dc00c478d8fc6 0x1e4e45080188f23 0x623cbc7bb0031) (w 0x5c2434019900e 0x1e6e42a8486802f 0x121a006c00d090d 0x21cc3cd40138026)) (q (w 0x1c2e439870a890f 0x1cd22e8c2530ba1 0x214c2054735848e 0x105e12984168817) (w 0x1ce239bc8430e6d 0x216439d473990d2 0x1d3642e874c8e77 0x1d523a7c84f0e9d)))) (q (q (q (w 0x21dc3ab475590f6 0x1d8e43087628eaf 0x1e1a3bdc84b0ef5 0x1f5c3c6478790da) (w 0x1e4643287908f1b 0x1e5a3c9c8470f25 0x1fec00c47978f5e 0x1e6e545836c8033)) (q (w 0xbe23d7c20f13b1 0x1c4c842f9801e 0xe441c9881a8f77 0x2b9c01482708fc7) (w 0xf244ce480786a6 0x2156382836090a3 0x45c39b48858f4a 0x186c45648a1820e))) (q (q (w 0x9ac1a948bb9166 0x1042475c33911a7 0x51c3c948ef89ea 0x294415348f382a2) (w 0x23ee10f8a9c91ef 0xfea47fc1270a59 0xc040624903870e 0xcc1a7490785ee)) (q (w 0xebe1d7833b1217 0x26461ab8bff03b1 0x14124ecc4cf08cd 0x3cc545c18315f2) (w 0x2b0c2334af98aae 0x2e3e13a82a69587 0x300619d83af06a1 0xc9619683250599)))))))) (q (q (q (q (q (q (q (w 0x1772196c12b1559 0x301630d8c0384fa 0xf4c153825b0dd9 0x19d2603c3d506b6) (w 0x13342394c098b16 0x182c2394c0b898e 0x302c2e1863d0b26 0x1a5c34a8c071812)) (q (w 0x5f4032805f0256 0x19143364c078306 0x26c1aa8617181b 0x303e0ec8bff0132) (w 0x14b2608c60b0c6d 0x162c3384c138c86 0x19ca60ac6351816 0x3bc0c146358c6a))) (q (q (w 0x1714303863c982f 0x6041ad82aa8c0f 0x18ec33785c286b7 0x306618b83fa8cdf) (w 0x306e2fd85fd0c71 0x30761258249054d 0x307e27c815901c9 0x3086084819d067a)) (q (w 0xd6e37386cb06b5 0x19be3b2878b0cdd 0x10c0a180050d79 0xaac07b80ed0287) (w 0x307436581830302 0x1dd430946bd8dce 0x4cc34b4c238e5e 0x60c0c080f701da)))) (q (q (q (w 0x4ac076817c984b 0x19402f8696984f 0x309e6138c251853 0x170c2a9859308e5) (w 0x309c615cc0b0b8a 0x30be4dc85be985b 0x30c62a5858b1812 0x18ec305862108e5)) (q (w 0x302c3af87850c7a 0xd82619cc27185a 0x9ec34b8c358256 0x30a415682ab04c2) (w 0x30ac3718c29986a 0x1b1c362897d0eba 0xda261bcc330d82 0x30ee0b08c3987be))) (q (q (w 0x162c2df4c3d8672 0x5f2620c54b187f 0x30ca094c0ed0252 0x30ce61887110d8a) (w 0x1c22615cc411855 0x1ae215dc39d0576 0x47c2874005800a 0x13c435cc579073b)) (q (w 0x30fe2a78c3e8e13 0x301c07486971816 0x9c2621c05f00ca 0x3bc0a14c4585b2) (w 0x60c0c082ab01d2 0x10c20a1c6e70d96 0x161c33a4c47806e 0x312e090874e9893))))) (q (q (q (q (w 0x313609580e902f9 0xf1c1ad868f0dd1 0xfec1ca83f90782 0x31343738c1d0e2e) (w 0x9f42ef468f8d96 0xf5c2cb8676989f 0x1c143738c2898a3 0x6040998aac98a7)) (q (w 0x31346038c4301de 0x1ccc61487030d92 0x314c3d284cd098e 0x14a2614cc3f1816) (w 0x15d44ed4c439892 0x3136090850e9893 0x1d3a62ac0e90d29 0x315e0068013002e))) (q (q (w 0x119c15685d30c79 0x119a62cc071099e 0x33a62dc0710842 0x16a62ec097010a) (w 0x2640624c5f97de 0x13342e24c61814a 0xcb6099832c98c7 0x204a632c161104d)) (q (w 0x1bba633c809089a 0x18d660a863507a6 0x161c2878b0b0a55 0x13c42e285c30a92) (w 0x4bc1eb83609617 0x277e0af89de982b 0x24b2634c3b90b81 0xc42184c6b964e)))) (q (q (q (w 0x47c0ec85130932 0x13c41ce880298db 0x286e0af8a1a98df 0x19ca638c5ad0a5d) (w 0x31ba639c2e905d6 0x84c46b8aeb0af2 0x1a4c39e4c6f843e 0x135e4ad890509ae)) (q (w 0x2e2a39ec33906a1 0x56c3aa4b8b87ca 0x140804c7582c6 0x19407b8182800b) (w 0x129425585da8203 0x6040698696894b 0xa9615282610306 0x12ae1d683ab1035))) (q (q (w 0x158263bc4c30e65 0x2ab43a980ed01d2 0x19c263cc7330e0e 0xf1433a4c7b8bfa) (w 0x31fe278851298fb 0x19c2640c38707e9 0x320e2c985c30946 0x2014642c4f10739)) (q (w 0x34c0024c8791da 0x322e01b84109913 0x1ce2580c05f1601 0x323600680170026) (w 0x323e13080650559 0x6040c180431911 0x235a648cc1d0556 0x4843aa4c4b9896)))))) (q (q (q (q (q (w 0x60c57e82ac9927 0xeb443d8b84992b 0x322e1268c8a970b 0xdba648cc8f1921) (w 0x238c62b4c9782c2 0x144424b858298af 0x326e0af87389933 0x1bb264ec0170825)) (q (w 0x1d8a64fc309061e 0x24dc00b800d0026 0x29ae53584669943 0x29441554ca38b86) (w 0x9dc1e38ca587f2 0x4345738bea994f 0x14b25f5c9a9067a 0xfd2654c44f02c6))) (q (q (w 0x29b42e24cab8e2e 0x270e4e183f494db 0xf142b08cad8716 0x1d463498a010ea2) (w 0x309a63ecc7d1401 0x11cc3a887a50d96 0x1d46187830918fa 0x60a657c99f13c1)) (q (w 0x19e46014cb1960a 0x32ce4be83608cf3 0x32de1fc8cb58e1a 0x32e6363872908cd) (w 0x1cf265dc42508c5 0x60265ec3ab023e 0x26040c049d793ae 0x177a4c0c3d7025e)))) (q (q (q (w 0x32fe13e8c03094e 0x32fc2ef87230889 0x1d643658a25184e 0x14ba613c27d0eca) (w 0x1b2c5804cbf886a 0x2612613c765184e 0x2432660c68b14e2 0xdf45724cc38caa)) (q (w 0x56c52f84130cbe 0x14ac294864d02c6 0x331619c84f10cf6 0x150c32f837d1801) (w 0x19ec2f685d10c9a 0x125c2184cc789e2 0x434664c50f0a22 0x19ec48e4ccb8012))) (q (q (w 0x1a2a666c9130c9e 0x1c5c38283f90546 0x1a2e61786748547 0x3312617c0711999) (w 0xce466385ed0ba2 0x216448c8cc3199b 0x333e45e89130542 0xb0c16483eb06cd)) (q (w 0x180c66242c3849e 0x9c455e4cc5999a 0x3202666ca8d076e 0x1d343628ae50e22) (w 0x49c0b1815b0302 0x2f541d783ea9903 0xebe4b68bd317d2 0x24a441783d11902))))) (q (q (q (q (w 0xa8419c82c3198a 0x2af4572827099a3 0x334632a8cd099a7 0x19ec66ac65112a1) (w 0x336665883f899af 0xf441d7812713ad 0x21a44a688350b2e 0x2af21d7c2a119a2)) (q (w 0xaa41fa8255070e 0x1b1c36286e30e22 0x275e17d80e70306 0x9d44b683bf1252) (w 0x1954668c33906d6 0x336e0b082a1198a 0x9d466d894d13ad 0x25b451a836b077e))) (q (q (w 0xebe19c83af02c2 0x14ac294805702c9 0x22fa4ebc4f11996 0x5bc4eb8cdb8caa) (w 0x337661783af118a 0x144466fc41908c5 0x104c36381210e52 0x49c0af84350302)) (q (w 0x13c4665852b0a52 0x212c66e8cdb19c3 0x30bc66783af118a 0x333e56c88d6875f) (w 0xebc42788b7198a 0x180c32643af8542 0xce42788cc70c0a 0x331e5bd8cd2998b)))) (q (q (q (w 0x32045eac96d17aa 0x331446b882f07a2 0x33740b08cd099bb 0xa8466288d710ba) (w 0x331466b8655198b 0x33460068430998b 0x231466bc64f119d 0x3342671c67b19bb)) (q (w 0x33962878511092e 0x30bc1d78cc519c5 0x33161e58360875f 0x339e3608ce392fa) (w 0x13c429581270302 0x33ae382877299d3 0x33b62c9858b0e5d 0x314c58082a50551))) (q (q (w 0x329a152c6cb0dce 0x162c3994c538612 0xcb45398ca78b26 0xf2c4bf8425083a) (w 0x33c6382835e99df 0xf2c26489f508cd 0xb5c51b49f599de 0x9843b485d50c22)) (q (w 0x11cc3ba832d054a 0x162c4fa8ced194e 0x33bc1e5897f0b26 0x24b2152c3cb14e6) (w 0x33a4491864f0cf6 0x1da667089d68c23 0x184442788d511ae 0xebc1ac8c2f02de))))))) (q (q (q (q (q (q (w 0x1dd637e86dc8c23 0x1a2436982670552 0x4cc09588f910ce 0x130c2dc875084cf) (w 0x152c2aa855308ce 0x3dc3638a8b0e52 0xc3c13384230202 0xd141e5897f194a)) (q (w 0x244c47c88671296 0x1b4e2f6894884cf 0x2b6432a826704fa 0x99e1d78c2f0c22) (w 0x143428885491679 0x10d4231461189e2 0x57c363852d0e52 0x193c15244638306))) (q (q (w 0x2834486885b124e 0x39c2a481b5190e 0x1d641fa81830b7e 0xf2c37e870d0d82) (w 0x23fa152c5870c62 0x2ad40c08751886a 0x3394073898a93eb 0x14b441a84b70b56)) (q (w 0xf2c4bf8127025e 0xa944a6892309e2 0x25fe0908ce4854b 0x24524c5c64f1239) (w 0x27043924a8b8bda 0x18a43d286769383 0x49c3bc81810d96 0x10d4224852d0e32)))) (q (q (q (w 0x2cf44e08ab4967b 0x10644e0cca30986 0x18c427886111516 0x17b44924a8b8b0e) (w 0xf2c13b827b1516 0x312a152c2a504fa 0x16b467280e708c6 0x10644c088270b56)) (q (w 0x235447185870c22 0xa9446b84f11996 0xa9613383af185e 0x16fa231c9cb0b7d) (w 0x1b043ac81830a06 0x1b4a281c5870dfa 0x140e281827d0caa 0x1b4e2d585ad18ad))) (q (q (w 0x99c152850315b1 0x25fa133cc2f075e 0x1144326873b14be 0x14a42fc85e502c6) (w 0x21642788ccb0a56 0x330c152c3391232 0xa840388913117a 0x22f4152890c875f)) (q (w 0x21dc670883c854b 0x60436387291582 0x14a42958435024e 0x2bf40c0450389e2) (w 0x49c4bfc2ab0bcb 0xce41b3896d04ea 0x329413a836a94bf 0x297c1df8c811517))))) (q (q (q (q (w 0x24ac45f83170672 0x18443948cde95fb 0x49c0c085970d8e 0x140c294852b086a) (w 0xa841528afd09e2 0x1b14553836a854b 0xfe4652871104ea 0xce452f83bf167b)) (q (w 0x297e48d88bd062e 0xce40b0866f1515 0x23e446288350d7a 0x2b8418b84cf0caa) (w 0xc5c2678a0e8d7b 0x165c545c3d115c2 0xebc1528a5f0d7a 0x165c53742a584ce))) (q (q (w 0x13c42818529086a 0x2f4c5648350985f 0x6040c1812701ce 0x316c57c872d0d96) (w 0xce461788d71536 0x239446a88b7099e 0x99c1d782a511ba 0x29ec6458510854b)) (q (w 0x2eb40b1873b0242 0xce42788ccb0bf2 0x1c448988bd1986 0x297c46a43af8542) (w 0x184420c8ca294bf 0x29ea57cc4cf1593 0x1d5c6458c2f8242 0x17e43088bad02c6)))) (q (q (q (w 0x332c57c88cd0672 0x2bf61508afd09e2 0x2bf44728af911ad 0x1af257cc3af14be) (w 0x133c65146bd9516 0x2be435e88e51536 0xa942c383af14be 0x1dcc2ef42a584ce)) (q (w 0x2aec48a868f04fa 0x262c58d870908a2 0x10d402b873b0242 0x245c15085290a56) (w 0x244c18b88e91232 0xebe2788ccb00e2 0x29e43c289c9180d 0x1c54073899f0d8a))) (q (q (w 0x339438687110e26 0x2ccc2d585ad153e 0x245c42b83590542 0x235418b88e91232) (w 0x13c403889131236 0x6cc06a80048d1f 0x27240ee817d0b7e 0x1c4438a86cf0d8a)) (q (w 0xf2409783f90e1a 0x24341d785870d1e 0x215c02f8065068a 0x235448d831711d2) (w 0x30cc54f40d580e2 0x215c1ac82a10796 0x235418b88e9122e 0x244c06a81b39236)))))) (q (q (q (q (q (w 0x30a464440d580e2 0x245c42b890d1616 0x60c0d98c8f11d2 0x29e43c289c90302) (w 0x1c4c38a827b0d8a 0xf2c54f8ca50e22 0x244c46a891b062e 0x3541ac82a1068a)) (q (w 0xebe0b787688367 0xebc347c6551255 0xebe1ac894f10ee 0x5bc4eb81db0a05) (w 0x1d0c3c28c588d7b 0x1b3e388871314f2 0x1c2618b892313e6 0x23ea1adc35b07f1))) (q (q (w 0x27240c184670a02 0x1c4438a86c50e86 0xc5c38489f3099e 0xebe1ac86bd075e) (w 0x1d7c47088d11855 0x309426784670e52 0x133c233872d0d96 0x234447288d71536)) (q (w 0xd6435e83af109a 0x99c15281b301aa 0x270413e86fc875f 0x1d5c0c1803b0d82) (w 0x3344672842f01ce 0x260441e85ab0b5a 0x314c30884190796 0x13c4665895d0b0e)))) (q (q (q (w 0x253c47286551256 0x99c15281b301aa 0x1c5c1ad4709875e 0xd6e18b85c30eca) (w 0x1da626785871591 0x1da446b84211945 0x1c24267835b11ba 0x3540d983af0b0e)) (q (w 0x139a06ac267054a 0x1a0c06a41b3895e 0xa962ae85be84cf 0xebe128824d069d) (w 0x3352273c64f1259 0x1da663587098caa 0x19fc4c0c98b1225 0xebc57284109383))) (q (q (w 0xd9c2cb83ff0c22 0x1c435e85030672 0x17e422b85e91382 0xa842788ccb0a52) (w 0x1af666189128a07 0x60c4ebc96b0b85 0x1c2433f8c6a94bf 0x35433f85031517)) (q (w 0x192c1a8450384ce 0x283408f88189537 0x27d254fc5490aba 0x1d943ae86cb0e86) (w 0x10644b18a9f0b7e 0x1c45648611099e 0x19fc2c384f11382 0x328c21084e68c23))))) (q (q (q (q (w 0x270633f868f099e 0x27044faccd51245 0x19fc30886bd00e2 0x35413385030b0e) (w 0x2b425780c681ab 0x315c29480970056 0x125c2b486d30862 0x13c408f8511141a)) (q (w 0x140e53585ba84cf 0x99c308c65511ad 0x2bac46e88270f6e 0x874104821f03fe) (w 0x47c090801884cf 0xac06787a88da7 0x6cc1d584050062 0x322c24b83570862))) (q (q (w 0x115c3698511141a 0x10162788ccb0d06 0x47c369815f0ff1 0xdc1d583569383) (w 0x125c29c84310b06 0x14b44e08511141a 0x332c2fc84050a52 0x2a2c33f868309e2)) (q (w 0x7fc1098209043a 0x99c33f85b70542 0x195440840d581aa 0xeba202c80b04cf) (w 0x32723fdc7fb0756 0x14a2535c44b089e 0x193c41f4a9f8b66 0xc9e19380ca9577)))) (q (q (q (w 0x2312564c64f0f9d 0x4c3ab4af98caa 0x310a57ec95d002e 0x1c3430d899f18ce) (w 0xf2418b83f9143e 0x1ae440188011032 0x16dc27885970d0e 0x1c1460a4b0b88be)) (q (w 0x301e6188c369667 0xa8c0ee81b102f1 0x6c61eb812f0da2 0x25940d887a513c1) (w 0xf5c65986c10e1a 0x239a0d8c597025e 0x1702151c8dd0c9e 0x302c31d4c25959a))) (q (q (w 0x30ae32a892c9853 0x13c44d44c338c9e 0x1136226852e986f 0x310e22585ad0a51) (w 0x14b42a2842b14d5 0x5640728511169e 0x30dc278833d021a 0x312c50d877a9897)) (q (w 0x212c46584f1186e 0x10ac24384109097 0x16ac0ac89c10a22 0x30dc0ed85290a5a) (w 0x1b4a629c4f11886 0x15a424346d3821a 0x312a62cc0190826 0x316e00a8c21102e))))))))) (q (q (q (q (q (q (q (q (w 0x1444506842b18b1 0x310c61b8c530da6 0x1d52629cc5b09e2 0xc5c1cc87570cf6) (w 0x32cc38683f907ea 0x49c0ac874f0796 0x193c3aa4c598a5a 0x160a633c73918b7)) (q (w 0x28345a7854508f6 0x4340ac80e51896 0x16dc6338015067a 0x286c62981af186e) (w 0x2a44243454589e2 0x2a4620b841304a2 0x43462586030cc9 0x31245488015067a))) (q (q (w 0x286c6298c590a8a 0x15162788c371886 0x2bd2625c64f12c1 0x193c40d4af58d8a) (w 0x19e630d867898b3 0x30b2640c27d13d9 0x2c2c3fc4c2d8d96 0x174630185d09617)) (q (w 0x212a643c27d1981 0xf2c65b45458a8a 0x32761e58a209097 0x120c209847d153d) (w 0xce465482c317d6 0x287a54fcc3709e2 0x186c65bc3d10b2e 0x23344638825062e)))) (q (q (q (w 0xa842db8a9f116e 0x2a7e06a85ef0be6 0x14b451a8beb0825 0x2a7c2a28a1b02c2) (w 0x35461b84f10542 0x6c60d8883c946b 0x6c60d883171095 0x26fc47283d70cf1)) (q (w 0x161c09381b1104e 0x6c627885290a5a 0x2a444dfc10d0a21 0x6c4225844f08d2) (w 0x1a1c35c8c491616 0x13c42f9845f0b6e 0x6c61ac8545186e 0x28d22a2c27d1949))) (q (q (w 0x298a0d8c0d50362 0x2b9423e4a3594f2 0x19342a186670b66 0x2e0419c8ca90a52) (w 0x2a7e347894e94c7 0x2c2e2cb83d117b1 0x204a660c82f124a 0x2c1c07987f91616)) (q (w 0xe1c54f83171982 0x2e445468ae5024e 0x298c66782a1082a 0x1a1c2f785d11702) (w 0xce416185f30b6e 0x298e1508bd502c6 0x104c326866715c9 0x58c531815b0a4a))))) (q (q (q (q (w 0x174415082c317aa 0x16dc34383390bde 0xedc09242c38be6 0x19b2292ca7b157a) (w 0xb8c00981250af6 0x9c416082df15ce 0x190c27b85ad0a4a 0x3c0038ca90a5e)) (q (w 0x2f4c1b5829d00b2 0xce434382c302c2 0x17cc15085b702de 0xb060d880d50bde) (w 0x2932161c90b06a1 0x6c454f42df8e0a 0x1dca292c0d50be6 0xb7e13e8c0505be))) (q (q (w 0x23f4603490b924a 0x1e146028c1d1836 0x1c443898a2514f2 0xc5c1e583f90e1a) (w 0xb042f78cdb1216 0x242e29280d50362 0x242c4628c811291 0x3542f78525062e)) (q (w 0x310461645258582 0x237c6028c270ee6 0x238445b88d711ca 0xb04292884d11a2) (w 0x117c2f985ef0362 0x26fc20941b181aa 0x30dc278844f08d2 0x14961e4835c8583)))) (q (q (q (w 0x242e4ab8c871079 0x15c160801502c9 0x298e2788b4f0a52 0x258a585c3171939) (w 0x30764a78c078c9e 0x2494496827d172d 0x30b650d8756984f 0x197a640cceb06c9)) (q (w 0xb0428682c90a7a 0x11f2234c4f108d2 0x150c2d9865f0592 0x19342348b810a52) (w 0x13c419c8c3d1952 0x17442db8cdd186e 0x113c0b1852e990f 0x330627c8414993b))) (q (q (w 0x19c2619c67f1865 0x186c4dcc5bf1372 0x25242cb855519bf 0x30cc491883512a2) (w 0x19fc3418c3d153e 0x19fc6438cdd0bde 0x2a7e06a81b10bde 0x21dc4858beb1859)) (q (w 0x242e61b84f10542 0x4bc4b783d71109 0x3012616c587106e 0x30b4643c61b16ee) (w 0xd640b78a630b0e 0x11a4128864c94c7 0x319a160c4f10582 0x286c160852d02b2)))))) (q (q (q (q (q (w 0x13c461b890b14c6 0x17bc2e8867f0d06 0x11a632789588583 0xc2c18886350c6d) (w 0x23b44968c270c12 0x1e8432a885b124e 0x3014512876f0f02 0x30744fa84690c36)) (q (w 0x19fc2f78a9f0582 0x6c606a81b10d06 0x193c473865518dd 0x20d2160c21f11ba) (w 0x286c62944699576 0x7cc204463589e2 0x1c2c294852d064a 0xc9462e490b8826))) (q (q (w 0x6842be847b09ba 0x46c04b81d903a2 0x286c485447b8756 0x9c416c80c49217) (w 0xd3c052807b17fe 0x11ec485864b082a 0x1ee1d58c011842 0xa842db8ac918b2)) (q (w 0x84c3fd821d03fe 0x204403d87c488f7 0x19fc234863508f6 0x82410e82c10ff6) (w 0x3540d881ff0426 0x2ed203dc2a10b6e 0xe8c1a840d587ca 0x193c49841b1823e)))) (q (q (q (w 0x24ea234c07b0583 0x1ec234847b8cf6 0x1b9c0a18c908c6b 0xf4433786550d96) (w 0xc5c36783f90796 0x1c431a8939099e 0x23c442f8345121e 0x1ec46c821f1262)) (q (w 0x24c4327893a8287 0x312367c07b0c6b 0x195448f490b814a 0x19ac645851494c7) (w 0xd4427a816902ba 0xce43328a7b17d2 0x2a7e1e88a1e82d3 0x177455dc76d0e21))) (q (q (w 0xdac1df827507f2 0x5a2564c33912da 0x1954583891f01ce 0x55c3b18ae5070e) (w 0x20c4564812702ba 0x174418b861b196e 0x17cc2f789391266 0x236410f893102de)) (q (w 0xa8449b88610286 0x1ec46086cf00f6 0x2ffc325835482d3 0x301455d83f886ab) (w 0x24e449983170796 0x50c0b485f30bde 0x50e03d88d9043e 0x24ea0b4c12f1061))))) (q (q (q (q (w 0x50c23486cf8cfe 0x25c3c3414380f6 0x308406680cf014a 0xf241b04469844a) (w 0x10d42944abb825e 0x129625285c29593 0x77a222c0450889 0xd8a613c12f0792)) (q (w 0x1ba434a832d0506 0x12842ed4c2d8dda 0x23a2251c4a50946 0x1296207840d08c2) (w 0x314e06680250195 0x160262cc5950b85 0x2bfa2c0c58508f2 0xb141f645858432))) (q (q (w 0x73404e43e987d2 0x33416e802d0936 0x4540c9402d818e 0x13422d42dd8112) (w 0xdac025818e87db 0x2bfe51585be8937 0x64a637c43b136d 0xc6c1fb4c918102)) (q (w 0x554513852c87ef 0x33a603f841499c3 0x33be29584b708b5 0x642679c4f90a5a) (w 0x1dc1158cf58296 0x187421c85da99ef 0xf442cb8a128873 0x33ee3ac899f19f3)))) (q (q (q (w 0x33f631d8acd0b89 0x64267dccfb0b89 0x2bfa67fc07702a6 0xdc1384d018a92) (w 0x63402481929a07 0x64c20383569a0b 0x632683c02b006e 0x2b9c1384d09829e)) (q (w 0x144a686c3531a17 0x16442e14d0f89e6 0xf945b24d11841e 0x43c04081889a27) (w 0x2ac17a80c49a2b 0x34662f986869a2f 0x283268dc4f10a59 0x43439b4d1d8cd6))) (q (q (w 0x2fcc4b64d1f8242 0x2de42ee4bf38672 0x348e02a829c9a43 0x1472692c5490d15) (w 0x4d434b4d27826e 0x34a6239851d025a 0x188421b8a090959 0x271c2ed44ad92ea)) (q (w 0x9d44bd4a098a42 0x25ee1b48367024e 0x1432695c7990c6d 0x13c42864d2d8832) (w 0x8c419284089a5f 0x34ce01780c49a63 0xa7269ac3d9142d 0x34d455e4d3785ea))))))) (q (q (q (q (q (q (w 0x34e639284649a6b 0x19ca532ca6516dd 0x58c68d4d3b96f2 0x34fe0ae836a9a7b) (w 0x58c29785a717a9 0x2bfa6a0c339170e 0x147a6a1c54d0b12 0x195c47c4d45826e)) (q (w 0x143401a850e9a8f 0x293e0438a4e9a93 0xd5c1a8833d1915 0x3536078817c9a97) (w 0xfe26a7c64f11f1 0x155c2824d518792 0xf2c4cd4d5381e6 0x163c2c24d558b1e))) (q (q (w 0x215642a874a8b0b 0x355e08e842d0a29 0xe4451ec2191479 0x5c006840a9ab3) (w 0x3576116818c9ab7 0x313a6afc08f031d 0x34ec2ed4d61881e 0x195c44f4d638c36)) (q (w 0x359e32a88f89acb 0x43c0ec80250315 0x359e6b388ec9ad3 0x14b26a3cd47113d) (w 0x1a2a6b5c52b096e 0x28fa6b6c21f0792 0x15d45064a3f8456 0x35c62bc8a0c9adf)))) (q (q (q (w 0x35ce28784970a21 0x242264ccc990a1d 0xac0c94d759a9e 0x35e665a83f49aef) (w 0x176a6bdc31507f1 0x103c6b14d7d96f2 0x35f66be8b6e9ac7 0x36062078d7f8c36)) (q (w 0x14aa6c1c64f1211 0x14ba6c2c52900ae 0x36260af8d8788a6 0x362e1e4820f07f1) (w 0x14b26c6c4f11b09 0x19f46ba4d8f80aa 0x358e1e58d629b23 0x296a34fc27d0d3d))) (q (q (w 0x163c4f04d93881e 0x365e34188d11b2b 0x31226ccc7051989 0x8745544d9b89e2) (w 0x367e0898a149b3b 0x8441fa4da189e2 0x169c4ef4da38732 0x369e10383f49b4b)) (q (w 0x41419e84f901c9 0x13d42874da98292 0x24040098d5a9b57 0x356e0a98d869203) (w 0x35862f68d6111f9 0x18ea6c3c1371989 0x102a269c31b09a6 0x1cac2524dad820e))))) (q (q (q (q (w 0x1c426d7c5db0ee2 0xc5c31d4db18e86 0x36d64bb84a49b67 0x23f24e9c4f913a5) (w 0x19fc46885ef1ac6 0x358e45c8d4f1212 0x36be207861b1b5d 0x220a6dbc3cb0ce5)) (q (w 0x6326dcc3170be2 0x8643f088050222 0xfe444f81ff043e 0x36e438b83cb0cae) (w 0x23f4252872d11f2 0x23d447484cf1b5e 0x234445c8d631b22 0x36e66a789090cfe))) (q (q (w 0x36e46ddc12706c1 0xf2c252872d0e0a 0x23a4267867f11a2 0x22e46b18d9111ea) (w 0x2c6a252cd4f1212 0x26ec33b4b1b88a2 0x36b608b8dac9ac7 0x36e625285f31209)) (q (w 0x24126dec08f100d 0x2d3a6dfc4a50d06 0x20a447688f1029e 0x26143288d970b0e) (w 0x1e8433d890913c2 0x17d44418d610ede 0x24146c888f51172 0x26166df88d1094a)))) (q (q (q (w 0x103c038876b1ac1 0x129448288b9081a 0x36e447489850fc2 0x1dac2fa88828ed7) (w 0xfd2252c4a5120a 0x12c4238476b8432 0x22e60a9852f00fe 0x14e44c2c45b0a51)) (q (w 0x35866b9858308fe 0x14aa6cbc1191419 0xd041b54db989ee 0x370603f81909b7f) (w 0xdba24dc1510935 0x163c6c0436f93ee 0x133c6da851a9b03 0x360447e85ef11d2))) (q (q (w 0x360a6c0c40f0b1e 0x23e46c089050cf6 0x36045af88f09b03 0x36d629c85b29b07) (w 0xdb40c8850d03ca 0x360c6d68059009a 0x13c4295852d096e 0x23c425281550b6e)) (q (w 0x23d26c0cd671b02 0x36b26c0cd811b22 0x192c1b44d8380b2 0x370e2b7850c9b23) (w 0x63a6e2c11906a5 0x33826e3c02b006a 0x16ca6e4c04b009a 0x13d46b94dcb88f2)))))) (q (q (q (q (q (w 0xa64218840b1b5a 0x9d42ef88fd0bde 0x102e6c084a5081e 0x24026e6c30707e5) (w 0x143c6b984b70ace 0x2424278852b0a5a 0xce46a349019a9e 0x1dbc2054d47894a)) (q (w 0x102e2078a5b0e8e 0x13c42968d831201 0x36046e3840b11e2 0x353c484867d11ea) (w 0x102c6a3836a8817 0x29ec6b2440b894a 0x51c6458dad11f2 0x3604252840b02a2))) (q (q (w 0x23c0c8440b9ace 0x24066de818e91f3 0x11c236bc6d7050d 0x5c3a64085810a) (w 0x351e4948013001a 0x353e08281150e99 0x14bc29584571981 0x15cc04d81d29983)) (q (w 0xc8619083289acb 0xca6247853308e5 0x176c2ef82ef0509 0xce408f83528bbf) (w 0x88410787aa9acf 0x298610f8a609b03 0x3400980170f19 0xe040d54d838fe6)))) (q (q (q (w 0x36f609b83609b5b 0x3457e4dcf92fa 0x9c15a4afd92ba 0x36b40fb4dd18066) (w 0x134410685c29b5b 0x276e2b689da9ba7 0x201c03f833d0e69 0x14726eac19305ba)) (q (w 0x91c5f44dd78b1e 0x1e944c74dd990de 0x2f944e385209bb7 0x17dc42049c78876) (w 0x216a03dc85f00f6 0x2ddc2ee4ddd8caa 0x17bc43a886b0c36 0x92c03d858f0be6))) (q (q (w 0x2fd41df897a80f7 0x17d443588750876 0x37624bdc24b0be2 0x60c0c080e7024e) (w 0x1c415486e50d92 0x924125897b1082 0x87c1f7858f0672 0x92403d88568493)) (q (w 0xd4406c873480f7 0xd9c14483a515ca 0x21bc123896d17e6 0x374447542498672) (w 0x215c4e3886a92f7 0x17dc2f8859f16ef 0x49c125816310be 0x17dc2f88b7697eb))))) (q (q (q (q (w 0x217c5bbc59f0496 0x25ec5fa873502b6 0x1ec0a1497b824e 0x13446ea885680f7) (w 0xbc06487ad048a 0x4542608a7b100e 0x5440a387350f5e 0x19f4431807b0faa)) (q (w 0x20744bd8841199a 0xbf418082f7109a 0xaf41ee8bd307ca 0x2ddc60047ad8672) (w 0x207409383ef07d6 0x1cd40b1885f02ba 0x2b9419c835101b2 0x91c43787ad074a))) (q (q (w 0x215c33f884c90af 0x17441c18bf090af 0xa3c14882cd0e6a 0xce4437824704d2) (w 0x1ec33e886292f7 0x4646ee4b778faa 0x2134433884116ee 0x215c1b5897b0cfe)) (q (w 0xe941a88ae5069e 0xce4123886f0f5a 0xbc26080c88f5b 0x1ebc12282ff05ea) (w 0x2e6c1d28a7b100e 0x1cd45728115151a 0x1f540a68147103a 0x19fc431884d00f6)))) (q (q (q (w 0xce41b38bf30cfa 0x21bc123884112da 0x219a03dc7ad0492 0x1ec123c8790c9e) (w 0x1c421d897280f7 0x1ac18a8cd88493 0x3340e080c88f5b 0x1f560aa852c8383)) (q (w 0x280a40ec12111a5 0x4c45dc484182c6 0x21e610083f490af 0xd4a469c58f0ce1) (w 0x2a1428e49738c96 0x263c30d8d2092f7 0x48458d4a858496 0x13c466587350a52))) (q (q (w 0x219c32a885b1b1a 0x161c2c7885f0bde 0x2124437824b14e6 0x21ac33e886300f6) (w 0x1ec42483cb150a 0x21d203dc67f109a 0x19ca03dc07b0cf6 0x1ec123424b94e2)) (q (w 0x91e2c38b6e80f7 0x2d5239ac58f151d 0x2faa424c2410232 0x154c631484d89ea) (w 0x217e2c785ba90b7 0x1ec422865710cd 0x211633783f880f7 0x274a431c0870325)))))))) (q (q (q (q (q (q (q (w 0x126421848678292 0x21be2718c5c90d7 0x353a205c40b0fc1 0x8ec6b247e18232) (w 0xca62fd832890eb 0x309a426c0151099 0x3c67949d3840e 0x270606c89c0950b)) (q (w 0x308a17cc47f05f1 0x83c65b4a8f8bf6 0x2dde01a8d069637 0x12b23d6c21b0f59) (w 0x1a146a044ad8b3a 0xcd415e833697d7 0x13bc23a84ec866b 0x16c423f85b4866f))) (q (q (w 0x13be27a8cca89db 0xd6a256c4c50959 0x154c239435b843e 0x3bc62a45b18a96) (w 0x29d43f245b580f6 0x319445b4a759706 0x26564ca8d4497e3 0x2fd621d812d0a3d)) (q (w 0x311a4cbc99702f9 0x176a611cbc11ae6 0x4dc0bf4c278876 0x31762cf883498ab) (w 0x1472631c94d1919 0x10ec28f4c65825a 0x7f411181aa991b 0x1adc07f41ab83f6)))) (q (q (q (w 0x324207fc07b0d12 0x4140c641fd822a 0x342c6e246b78292 0xa346b04c918232) (w 0x12145eb82b5158e 0x63c64c822d0806 0x1c00581931a92 0xeac1d68339010e)) (q (w 0x26a408c826b06ae 0x2522146c81d0c96 0x32de4ac84038c9e 0x144a665c64f1299) (w 0x11dc24184110b06 0x1ea42ae87ce999b 0x33ce14582b499b3 0x341e0a581450f21))) (q (q (w 0x35cc28885f70861 0x342e08c83510c96 0x46415984070325 0xb32690c28d1a16) (w 0x121403e832119e6 0x192c19e8c99199a 0xeac690835304a2 0x342c1d483ad073e)) (q (w 0x16f2146c28d0232 0x1864182432187ae 0x1eac10b87f88b7b 0x80c10687a8999b) (w 0x134448d420d999a 0x4f407f4ccd89aa 0x2dba679c1370272 0x32d41f949bb9376))))) (q (q (q (q (w 0x502685c3cb196b 0x5061b0835f0086 0x348602a80590a5d 0x3506024804d0a5d) (w 0xd925bacb750ced 0x2126a7c3d70276 0x16643384085885a 0x111e39184469ac3)) (q (w 0x1ec2cc859d1401 0x137c26d800c8e47 0x375610381809acb 0x122c2df4dd98262) (w 0x1ec1794ddd8b86 0x2dce03d8b7285e7 0x1a32344c07b0d11 0x1ec34b468d80f6))) (q (q (w 0x2ab603d8aac8d2f 0x1bb234ac07b0d29 0x1ec37746ed80f6 0x1ba603d86e88ddf) (w 0x280263ec07b18f9 0x1ec64f4a0180f6 0xaee03d82ba993f 0x1263cc07b18f1)) (q (w 0x1ec644400580f6 0xcb603d832c9913 0x34a2616c07b1859 0xf446d3407b80f6) (w 0x369e08587369a53 0x24b46efc67b1255 0x1c1e38387529bc3 0x10f43148aad0ef1)))) (q (q (q (w 0x129e4b38a5b094e 0x1d4e48e84d10f9d 0x2cd43bcccab0f49 0x2e8a59ac20f07a2) (w 0x133c5ba4ba38c36 0x378e267863a9957 0x5c00680130f21 0x1a5c2394de59286)) (q (w 0xfec1e08c9e9bcf 0x8641524de987ea 0x75c0f081d8854b 0x786249847083af) (w 0x37ae660845b0a5d 0xeea09fc68d027d 0x3fa1ddc2bd058a 0xbac31440ff81a6))) (q (q (w 0x10b408b851485d7 0x145401384708c53 0x19241c24ded885a 0x50c6f243858c82) (w 0x37be14d85ea8c83 0xab26f8c2750bd5 0x192c5e04df384be 0x46468283511a96)) (q (w 0x24a632a89289beb 0x37de0c880d90325 0x263a1afc27d06bd 0x1b2c0bf4df9933e) (w 0x363427889849bf7 0x32fe65f85e0930b 0x22c26fec29d06cd 0x348c1b44dff8cae)))))) (q (q (q (q (q (w 0xce46fe4d2386ce 0x19fc4b04dfd97e6 0x2126424828c92c3 0xd9a4b0cccb12c1) (w 0xab413a825f12d2 0x1a5c22349698556 0x332e0878188888f 0x6aa09cc1390a39)) (q (w 0x3806007805500a2 0x2a025ccc0551731 0x212a02bc05700a6 0x104a701c13b041e) (w 0x212a01ac03501b6 0x148206dc21f026e 0x2d2a425c58f1aaa 0x3242702c08d029a))) (q (q (w 0x10d456a4e078672 0x382e2788d489c13 0x81c1fc4e0d8ade 0x289c2954e0f87a2) (w 0x26c60a689b09c23 0x1bba709c16106d9 0x259a70ac389071e 0x50c6ff4e1792ea)) (q (w 0x87c5074e19929a 0x387610f83f89c37 0x1c2a70fc1030e15 0x293e6fb8cf7149e) (w 0xf2c41d8e131195 0x14ba709c3bf07a2 0x1646c74e21829e 0x16602c845a9b1f)))) (q (q (q (w 0xd42711c34707f5 0x133c4dd4e258232 0x19da714c58f1c4f 0x163c09b83cb110a) (w 0x38b64ba8c8c9c57 0x177e2ef86950db1 0x163c42585d914e5 0x212e09b83cb1c56)) (q (w 0x2e7a717c4310a19 0x1d144b34e318876 0x234e2c788d30f3e 0x38ce2cb82091375) (w 0x293a42fc4cf10bd 0x1f2c41d88170116 0x88410782190fe6 0x384a527c1ff043e))) (q (q (w 0x267c2ee867704ea 0x170c3ac8e13944a 0x161c4c289289c6b 0x186c4a684811c6a) (w 0x293c7148937099e 0x19f44a1896111c6 0x17dc48c85f512ba 0x312c44a85f112aa)) (q (w 0x19ec6254895929a 0xfea494c95d129a 0x37dc385446388c6 0x205c0468cf71756) (w 0x83c10c87cb1076 0x37fa385c1ff0442 0x287c46583bf1bfa 0xa84163821f1c56))))) (q (q (q (q (w 0x25844718895062e 0x2554494861b129a 0x337a4aec58f0bde 0x380414e4a4f8b1e) (w 0x20ec465814d06da 0x2f645ed83bf0796 0x293c2a4866d070e 0x163c4ae87f30e16)) (q (w 0x181449b86870b5e 0x121424082cb058e 0xc5c31882a10bfe 0x258447185b7112a) (w 0x16be2f789551252 0x19b24aec5171c31 0x1d642df85491206 0x17fc3028e130e1a))) (q (q (w 0x1c2c2db86310d0e 0x255430d895d0fe6 0x225449483170bde 0x17fe4b088e30b5e) (w 0xf9c11580b50355 0x13e420a8b911762 0x20ec0a789df0a56 0x1fcc2ff85870b2e)) (q (w 0xb1c43985af12ba 0xa8424284810596 0x2d62f78961112a 0xefc33786e712d1) (w 0x36c2c788cb1c36 0x87c03884cf062e 0x1b9c38988448357 0x6ac0a142cb8dc6)))) (q (q (q (w 0xb2c156825f1162 0x246403884cf043e 0x238c44a894d062e 0x6ae49480b512c2) (w 0x25b413a8add1161 0x232c41d814d06da 0x238c1df83cb07a2 0x1fcc494889512c2)) (q (w 0x382429744858356 0x20ec3a1814f16a2 0x163c2cb8711126e 0x121450783f90b0e) (w 0xb2c0d587f3129a 0xc5c05a8919099e 0x25844718929112a 0x18343058a008597))) (q (q (w 0x6345d88e1e890b 0x17ac14d814d0b5f 0xb1c3008cf708b2 0x225415086030902) (w 0x7fc0d587f3016a 0x83c41d82210f96 0x238c1658219102e 0x33dc2d742c792c2)) (q (w 0x7fc0d587f3029e 0x83c41d82210f96 0x238c1658219102e 0xb1c2fc41ab92c2) (w 0x2d431888950542 0x312a05ac1ab1252 0x2d605a89430cfa 0x27820d5ccb107f5))))))) (q (q (q (q (q (q (w 0xb1e1e58137110a 0x2dba05ac0b51299 0x1db461342cb94ce 0xb2e21d82ca88b3) (w 0xab2240c3cb0a89 0xfca2a2c3fb14a2 0x116a2d7c98f13c6 0x4ac0be405380a6)) (q (w 0x18060b08b4e8bff 0x180e2c986250ce1 0x2d72302c0231911 0xc3c15646718ae2) (w 0x55c59d425b84b6 0x1712385c4f50682 0x1f2e2648467091a 0x19c030868d0de1))) (q (q (w 0xf14339431f863e 0x205e03884668fe7 0x302a41dc31707e5 0x15362df85c30a9a) (w 0x211609681350d2d 0x21ce1cb831307e5 0x225631d82d50c6d 0x349a458c99f16dd)) (q (w 0x154c2e248cb92ea 0x4dc01e83628aa7 0xf3c1e286ec807b 0x240e08b818e91c7) (w 0x35ea48cc4cf0b75 0x25d46eb49298442 0x250e116816c926f 0x147a4a6c13d0d2d)))) (q (q (q (w 0x147e42286970886 0xaa415682e7050d 0xaa603582ac850f 0xd22173c63712b5) (w 0x1d52131c38f04c6 0xeac4c8495580fe 0x44450e495d8222 0x257611b895c92c3)) (q (w 0xf641ee824f0599 0x25a605a836906d6 0x8600e80210559 0x277e12b838f0691) (w 0x19d24f1c6230ced 0x95c1324a0f87a6 0x29402d426584be 0xc4418586e894a3))) (q (q (w 0xf0c1e686e88617 0xbc617880a28623 0xd9a1e1c22f0ff1 0xd22533c251049e) (w 0x17821cdc2570736 0x24c0db4add84fa 0x6de0a887548127 0x1eea166c0b50599)) (q (w 0x2d41ed47bb816a 0x1e6e05a879a87b7 0xe9a17dc0b505f5 0x2d41d143a7816a) (w 0x2b1e05a8ac68747 0x29da1d0c0b50741 0x2d450b4a77816a 0xe9605a83a4942f))))) (q (q (q (q (w 0x3259dc0b517d1 0x2d4192400d816a 0x4e05a8012864b 0x339200bc0b5002d) (w 0x2d46684b51816a 0x6c605a81b096bb 0x34c2535c0b514d5 0x2d469a4bab816a)) (q (w 0x2d605a8d6497d3 0x1e4a625c1450ea9 0x5741b64cb1801a 0x337e18b863c99a3) (w 0x36ca672c3c70dd9 0x5c3aa4d278c36 0x5c0098cb09a63 0x94412683529963))) (q (q (w 0x3596093818c9a6b 0x37f600680170e6d 0x52c0588dad03f5 0x340098d309b5b) (w 0xe241c786ec9a63 0x38061cc87fc9bff 0x2aac3e880fd0fb5 0x22ac07c87ec81fb)) (q (w 0x288c1e1880e9557 0x88c11587a88787 0x1fe411a87aa9447 0x67c1664e099446) (w 0x7640ea80991c27 0xf8c1664e19874e 0x4c00c4e1b87ca 0x1e3270fc00d002e)))) (q (q (q (w 0x38d63e881090236 0x37f20dbc1b7119d 0xf641664dfd8026 0x38de1478cd087b3) (w 0x38e603e814b0311 0x1e421ecc3dd07b1 0x1a5a71dc15702ba 0xfca076c0ed01ee)) (q (w 0x146a175c67305d6 0x122c2304b899712 0xa442ee89528917 0xdac148c5fd04ea) (w 0x534117818c9c7b 0x93453d88469c7f 0x390e0a682fa9c83 0x18ea722c2390319))) (q (q (w 0x3cc3f54e47959a 0x4d434a4e49901e 0x14741df899a9c97 0x2b9c4b48b3a9c9b) (w 0x54409249698672 0x213a727c0d9000e 0x1e8c5b747fb8ff6 0x317662e82ca9ca3)) (q (w 0x394e4a8867f11b9 0x2bfa34ec69d1a89 0x355428e4d458b1e 0x395609b8d558b1e) (w 0x34e2630c07918c1 0x2eca69cc4ad086e 0x1f43aa4bb3876e 0x51441a4e57810e)))))) (q (q (q (q (q (w 0xe8c1ab4e598e72 0x1c5c3c54e5b8222 0x397e3c084d29cbb 0x234a730c6511239) (w 0x37ec3a54e638c36 0x253c73189489bf7 0x19f449e85f50be2 0x399638486551226)) (q (w 0x1dbc733c7a1131d 0x9a41664e698796 0x39ae1a883570676 0x24f2195c32b18c1) (w 0x17dc7324c618caa 0x187c14085dc9ccb 0x15942b980168c3f 0x39be72e83f89cdb))) (q (q (w 0x602738c6551155 0x1b418d8af595ea 0x39d618683f89ce7 0x39ca65cccb90301) (w 0x14e42bf4e738436 0x215642a8c8c9cef 0x2ee273cc30d0dd1 0x5143ab4e7b824e)) (q (w 0x312e0a58c4a9cfb 0xfea22cc4590f3d 0x177273fc5c51396 0x2e1c2094e819a76) (w 0x55c0ae87549d07 0x1b418d81aa9d0b 0x2a943a04e878436 0x2a960d081d28e83)))) (q (q (q (w 0x379e22184411bcd 0x284a324c6490bd5 0x134439f4e8996f2 0x18ea39fc9670442) (w 0xc6c1fc496789aa 0x1a841f94e8b8442 0x8844e68e8a8d43 0xf046724e8d89aa)) (q (w 0x3a3e1e88a1299cb 0xfc2748c31b1365 0x88455443f191c6 0x2aa626a831b1c8e) (w 0x312749c67d127d 0x2b342e14e95844a 0x9741324acd8c6e 0x1b8637082ac84cb))) (q (q (w 0x378a5e2c06f1789 0x19fc56c4e978f0a 0x2ac610e8ab09d33 0x3a6e14e80d906d5) (w 0x31e26fdcdfb0a39 0x216c620805f098e 0x3dc0c08aff0b86 0x25d43ac874b0d96)) (q (w 0x280263cc58f0a3a 0x26944614e9d8c46 0x3a863d28b6e9d3f 0x5c00680130e75) (w 0x1bd637a83489d47 0x203a5b6cb6d0a39 0x15ac3364ea58422 0x10ec34f456b8cb6))))) (q (q (q (q (w 0x1e6e70d879a8d3f 0x3252753c14d0321 0x37ea754c06b0436 0x6026fdc13500be) (w 0x1c452f4eab80be 0x87c55f4ead843e 0x3abe2678eac957f 0x6ae03882110355)) (q (w 0x3ac663d87991835 0x131425686211725 0x2e4e1868dfe895b 0x272e53489cb1a21) (w 0x84550caa113b1 0x1b5c1884021803a 0x2772188c3c9079a 0x43c57943cd8442))) (q (q (w 0x2bce3c28cde8daf 0x19c240ec3391039 0xff45f446718452 0x4fe205813e87fb) (w 0x111a07fc40b01fd 0xebc7354447881e 0xbee69a82fa97d3 0x12126d6c00f1b59)) (q (w 0x103c6f344858bf6 0x2cee69a8b3a9bcf 0x34e2543c645150d 0x31ec17944c5898a) (w 0x34e61db8a0485e7 0x15e41a8864b0a1d 0xcaa735c3b7023e 0x11fc6d6432b844a)))) (q (q (q (w 0x31560388c549b5b 0x296c2e184a1088d 0x1b2c3a289c90202 0x163c3d2879f0f46) (w 0x3ad62f78ada9d67 0x379c26080c90f91 0x40452d8ddd0b86 0x3acc36587451392)) (q (w 0x2a1c3d2879f0f46 0xb8c2b584fd0c9a 0x17446698bff05b2 0x144025858f0a2e) (w 0x87c4b683bf1862 0x49412783a5157a 0x2cec27f816f001e 0xa740038e9907de))) (q (q (w 0x1eb45e9833906d6 0x49c096896d077e 0x163c10f8dfb132e 0x19544a441019d32) (w 0x22c43ac858494b7 0x17cc32a894f1022 0x296c53e896115b6 0x4060808e990b1e)) (q (w 0x49415e800f1d35 0xce4572835119a6 0x36cc4fd85dc950f 0x8045ed49fb84ea) (w 0xe1c1d28d131066 0x40433e8c609863 0x1cd2080cae91d6a 0x19f452d8c6104fa)))))))))) (q (q (q (q (q (q (w 0x2d343e347359d32 0x163c6aa8e8d024e 0x24fc3f78957106e 0x17bc39a4b4d8796) (w 0x40656d810115f2 0x40439ac655111d 0x379e2c78eae8203 0x163c75684cf15c1)) (q (w 0x19ec33e8e9918c2 0x1c5c4fb8b649bf7 0x16144e58765106a 0x204426783170432) (w 0x258432a893d129e 0xce474c8dfb14fa 0x27de73187f49397 0x19ec4e54e9b8fde))) (q (q (w 0x6324e5c67d15f2 0x355474681271c12 0x3a641e5858f1d67 0x6bc0888ae118c2) (w 0x272c33d8a7d134a 0x1d842c24dfb9bf6 0x1d8632a88110432 0x2b8463083170796)) (q (w 0x3a644e5867b1bf6 0x2e3e3738b8e9397 0x272a52dc69f14b5 0x2ba408087350cfa) (w 0x1ebc41a41019cca 0x17b445949cb829a 0x3ad62cf8e8e9bf7 0x30c24cec99d14e2)))) (q (q (q (w 0x2584407833910ca 0x26761e5899c94e3 0x111e310861b088d 0xdba16bc2d70c71) (w 0x8440be436f84ea 0x205463c87fc8c73 0x19840798819100a 0x2bfa402c0e7143a)) (q (w 0x20143e8858f0aae 0x1f42402c0e7143a 0x2014618c219043e 0x2be2402c1271c92) (w 0x3cc07b84a519e6 0x3cc6aa8af881e7 0x3de13e8a5881e7 0x296613e8c811809))) (q (q (w 0x19ec50e88051675 0x201674c83ef01ce 0x29f474c834501e5 0x4045748c61100a) (w 0x145c5598a2c81e7 0x251418b8a70900b 0x1304402888d1d26 0x13f423f845d08e2)) (q (w 0x199c0c9864d03fe 0x49c0a3814d1a06 0x2b9c1a888070936 0x2ba419c8a7b1676) (w 0x39c27f85171d32 0x174433d867f0202 0x2bfa27ec0f30bde 0x49c0ff8235161e))))) (q (q (q (q (w 0x1ed4046818f0326 0x231c466861b1552 0x2f7c24048058b1e 0x63402e808d03fe) (w 0x26940938b4d031e 0x632538c16f1aaa 0x49c41087b10456 0x225c6aa89a51d1a)) (q (w 0x163c40283cb14e2 0x3a6433d85ef01ce 0x1740ff8480900b 0x2962538c18f031a) (w 0xf2c18b8a71024e 0x2234461893f128a 0x3a6433d85ef100a 0x13f4079810101ce))) (q (q (w 0x1d642c2826689fb 0x2cec093851d12ea 0x145c5598e9907de 0xfbc59d814d12c2) (w 0x2ba463080e71d32 0x2b6a133c0f30202 0x17b474c8af914b6 0x1dc62f45858e6a)) (q (w 0x2f343e68a230162 0x133c2688afd0eae 0x15ac2a4857b0a06 0xb6417184350cda) (w 0x1a432282711712 0xd445ff801b0846 0xedc5d98a0501fe 0xd140b780e7035e)))) (q (q (q (w 0x1d8207fc13d024e 0x268c07f8ae1062e 0x2b6c74c858f0796 0x303a07fc58515f2) (w 0x3fc39a413d876e 0x13f4574826718c2 0xab2079c10101e6 0x19f407940ff9542)) (q (w 0x4061e5867881e7 0x1d2a133c623143d 0xf40c042e399e2 0x1c34388897d0d8a) (w 0x3ce73280f2807b 0x2872211c3a517d1 0x228a27ec7d11c6a 0x267c179456b9472))) (q (q (w 0x15ee32b88a485e7 0x1f6a2c2c6571279 0x99c376473594ba 0x4b44cb426791c6) (w 0xe241c782668ec3 0x195c44748059726 0x1c3422386a29347 0x163c10f8e1d143e)) (q (w 0x253c7578912888f 0x253a50ec58f0cae 0x238c1fa4a598cae 0x19c34a880514b7) (w 0x5f40c18263026a 0x1d9438b86cb0df6 0x145c59b87610b86 0x133c4498883043e)))))) (w 0x4c7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,279803768023152502811975131141),(22,66800826099900788803485832),(26,7342691439533838475398),(30,97019507005258390101475335),(41,1035941177416278159),(43,549705528586604144961552375943),(44,1035941177416278183),(61,56826646987983072070380302455355416580),(66,7859249834636969386117),(73,386605299501656585157741767432309592686596),(90,1013429776952729733),(106,1040432131183337631),(109,3579060199205053530137),(118,15089819494548301324294),(121,16979255381),(123,31133418816193965720936477),(126,810733705034899477),(127,279803768023152502811975254024),(128,4169428083101386858537),(148,10330559504839942021139),(156,1540282755446136851),(158,5132043907440328156642602487283857),(159,16321605477540953080250372),(160,767606847874518221258622173202),(161,815204864639705113),(180,7895918079571503816727),(209,9224371956933029240979),(213,180758892994059742028555821076),(216,7859128224801036189853),(217,8855446076609772716231),(219,76167972019532010070442038),(224,62870636581021727692275848),(235,67405731857672160349945996),(240,8154384229017440518280),(254,815239503753126021),(262,711654512695975969),(291,210021687107687),(292,31133418915280303409061913),(293,20871757886),(301,10920927390935567114248),(305,228688527965074666017362673076939174125588),(306,51509734935509093791522631834990166022),(307,8194373286364155847656212084916256),(311,98967590600869),(312,94569275629700),(313,9298023809294114586780),(322,10846928735012546469894),(323,732949363068065805943653335046),(326,8265100717857529208985),(328,1612389283255345259),(333,819750800968704134),(334,1035923583082487942),(335,1035927981128999046),(337,16913006656),(338,12987070831177568362525),(340,10920688686960572833809),(349,307041168527758110209454997532),(352,14362320982),(353,103366241173637),(355,423386198091161625),(357,508963389050642505),(358,102266259734690),(363,13577312605485356417069),(366,905323041642455173),(367,508963387104223273),(369,188570405363750),(371,13577884562641187070032),(373,7748786737421893099561968374104124),(376,9961593115210722435078),(377,124825723405301817501294636),(380,557135889458790364289495687303),(381,824258248282652820),(389,14610330271413866733609),(392,262474118335261271873208705030),(399,152458630924802334858062705820768063848457),(400,272376128562311576242564104223),(402,869296994543485073),(403,72845455265533976401526924),(404,15053034108739421585474),(405,6383334645262242160775),(406,14647012062339038109700),(410,1080969475564830864),(411,1080987069898621072),(426,7785372775352454250637),(429,2292152473992968654439164059787272),(430,19647332212727234408218646),(431,1396172513494884393),(439,792336940066607211142237708320),(442,1878035133500973082),(450,1022421581635739802),(461,11363433064927097757716),(462,990909030104211613),(464,869298643609600157),(465,851279847053607069),(466,1139514621721690274),(467,1139514621251829917),(471,12617949347),(476,23690199102),(477,864795044384989340),(481,725163659088871452),(486,29319919473864323226796049),(492,869299743725289634),(493,869299742987010207),(496,990909030104211609),(500,105565935550622),(502,1035941177416278153),(504,1000352269719158943043243311136),(507,96718234826097955610812433),(510,869299743725363377),(513,15436062822),(514,14228357148),(517,548888),(520,887298196832829572),(521,896305396087570564),(522,950348591616016516),(523,124804368744580),(529,9334867748498441519252),(532,11953940565911115702276),(536,112163609419908),(537,116561924366468),(540,1612350795918467145),(546,12027664488512367419431),(547,153823748502460996121088884052152757043204),(548,12027736550504854511622),(550,1040453574143320214),(556,1724939137335353417),(557,1035941177416278150),(558,1035945575865442438),(561,29319919527907518755242016),(564,38219666111918883185151430578186289254),(569,15053020595190753755202),(571,923326993851793540),(573,132505513459798),(574,932334193106534532),(576,31132238179530654026563592),(577,986377388634980484),(578,279807395833728110513388732462),(579,119860593524899),(581,12101482989454908506180),(589,824256598612541575),(593,13209454080476232409120),(594,1491011),(595,465524889391372461626040720308648997437444),(597,869298644079050780),(598,508954591950872624),(610,508954591950872584),(617,13577312605486161862673),(619,594245072100710509292062048272),(627,138552693006420),(630,123160269340830),(631,117111411613843),(638,76471310414191377426645016),(641,29319919527915765965029384),(655,1012738319093439244299231444996),(658,19647073926779507122102294),(667,1878052727834763290),(674,19647258394221893753503752),(678,8276094665860639745236720700375072),(681,12986944723789992796192),(693,13423247432),(701,116560312967252),(704,1135030266232471708),(706,15033172021),(727,4169428067158266970160),(728,123314344747336099095494722),(730,14942159953224739758086),(734,7010555477762455486575),(744,1884387),(751,7261357674914027856799856716726276),(754,1337586683192983560),(767,10330424396850718212115),(768,999917329071923359),(769,210013633912911),(770,207994783005536658841307095046),(771,61151627840759840220177419432091844640),(776,116561118273600),(777,13429788191944442740780),(778,138554573168812),(779,131957301805228),(783,1612350795918270511),(788,990909029500002437),(790,131957436235982),(791,131957436039342),(794,16913186902),(796,10330469431197724491796),(800,554663031657996752648721997849),(804,1071983718196207782),(815,138555311210682),(818,9335070431924901527700),(823,130568157919433757775233056),(824,8302003224201131188381),(828,4169428083101185531945),(836,1751936540138848260),(837,436900847075967008),(838,1769950938648330244),(839,131955623329893),(840,7121289989798958989471),(841,14352044320389790793794),(842,1823994134176776196),(843,1842008532686258180),(844,7748447747163028619411),(845,3416405),(846,3800421130838347137049),(847,31133418915280305019871273),(848,34156139261156903927382064),(849,227055460081734),(850,3318025),(851,3350793),(853,3318029),(855,3318031),(856,3350799),(857,3481873),(858,3547409),(859,968373436425642131),(860,1139527817807437981),(862,14228717640),(863,3350807),(866,3449113),(868,3514649),(869,3547417),(870,3547421),(871,117660697198678),(872,3547423),(873,959366236432547868),(875,66497856775238581711151237),(877,3350823),(880,1589797059492610056),(881,3481897),(883,3547433),(884,1783483730447679532),(885,14499618272979467206722),(886,1819512527466643500),(887,1842030525603495980),(890,1265544484197007380),(893,3547445),(894,227053513662502),(895,3449143),(898,3547447),(899,12876304794493026664514),(900,2064469),(901,959367336615452819),(907,3547457),(908,3252551),(911,3318087),(912,3318109),(913,262472003526792244406432153644),(915,4169450589554852831249),(916,3481929),(917,3514697),(919,14942340130748496445506),(920,1860038329325281306),(921,14610298737421724516418),(922,12080840728),(923,756685010740740136),(924,80273342496868),(925,900800198816596040),(926,103366375415956),(927,31133418946813199529811985),(928,1535745066797269000),(929,3449161),(930,3449175),(932,3514711),(934,954843394345042004),(935,864771401797632064),(936,118211593429015),(937,9298059812248247607377),(938,1134987379439861884),(939,1080944183911415920),(944,3468379716618840866835),(945,963850593599782998),(947,3416421),(948,2064596),(949,11806353092076257116189),(950,3449191),(951,3481959),(954,163281839251494),(956,1724914395572043808),(957,819735405523927094),(959,10330505461644010881029),(962,3481969),(963,1035908187637710950),(966,684627416702812184),(967,1139534415078768788),(968,1008886589873487968),(969,810728206269186100),(970,3121473),(971,657604719426961424),(972,3137905),(973,8523220015354494574742),(982,2398355975300804935697),(983,53331683188767),(989,4422080338314117699579800034803847),(997,106397573627091220791820296),(1002,968389381894627481),(1008,815235655193903188),(1009,1134992872366907445),(1017,210014103412795),(1021,99516741582876),(1026,1000289707808124493122297569312),(1027,815249400364433545),(1035,12101424440460393652249),(1038,959367338091946117),(1045,711649014467035166),(1053,11806425149670295044137),(1056,968374537145360519),(1058,15089828501747556081668),(1060,7859218305040390627481),(1061,3800466176181140906009),(1062,959377233696587923),(1064,1396163717603188767),(1066,3800421132488084480022),(1067,47833118138393),(1069,12987016787981436035104),(1071,12987016787981905879113),(1073,761196308224704645),(1075,1040449724912705683),(1077,109964384379012),(1079,68009493737162028201681029),(1081,11806479219254303899693),(1082,8301958157414907936913),(1084,11806208975238779363357),(1090,210560637919254),(1098,1657386792661942317),(1104,7859069664260307075112),(1112,227056735281246),(1116,64987400661665223802036359),(1117,1080990366486618164),(1125,1860038328989442073),(1129,495452590369857609),(1137,1819512527936544812),(1141,824258248953725061),(1143,7859263343234412232836),(1145,6752319063033396625460),(1147,1445681871416770596),(1148,905316444572688534),(1149,106389641527147772022104089),(1151,118211594469399),(1152,7416406367030597566612),(1153,959350843336884357),(1155,7047444454062500708488),(1157,53198639737299335484866695),(1164,12987016787982040137801),(1172,11806353092076256960529),(1179,227055661408278),(1185,529896674200279170007562338438),(1190,123615875086332472095555588),(1194,76169742915970285777748092),(1198,8117436686677363105945),(1200,1139511323186667673),(1202,11806208974138932191261),(1203,13577312605487772336145),(1204,824258248483979412),(1205,2892057),(1206,104465887043734),(1207,210013029589023),(1208,28412966809682178847457288),(1209,116010624778388),(1210,3383639),(1211,2810185),(1212,31133308234815862963617800),(1213,423386197419933718),(1214,3383607),(1215,14508622639543973983731720),(1216,16913072200),(1217,2287643980713353723924),(1218,8486502191235465855176),(1219,3416445),(1220,3121505),(1221,138551887700040),(1222,10330568524683647590420),(1223,210014305050686),(1224,66497856869820221669744788),(1225,544759509646406076895413289100),(1226,1265559328744988697),(1227,3468379716618840883220),(1228,28412966823192977729568785),(1229,23019110462),(1230,4169428079253096161311),(1231,3383679),(1232,7822108621017824526366),(1233,11274723368),(1234,5838921759),(1235,1013428127551529110),(1236,959382182841196677),(1237,194071185047614),(1238,16979329088),(1239,8322285632),(1240,1013410532143865992),(1241,279805582186631672750512930848),(1242,2531625),(1243,3579091739247999762464),(1244,495449291633688608),(1245,4169428084752600662048),(1246,127006478499904),(1247,959382182505652371),(1248,64987621932496274090868764),(1249,423374103261970464),(1250,1855536379099480096),(1251,3800452665382795526166),(1252,3514721),(1253,55314001631154365690150977),(1254,1445708813008764960),(1255,279804976653788186213557207060),(1256,14130642861308592652320),(1257,86441664383096057816621070),(1258,1013428127752511638),(1259,1265564827913945120),(1260,12101573072442572177416),(1261,1013427028241260745),(1262,29319919473864323226796064),(1263,11363487112520941248532),(1264,210013029670967),(1265,1720437186371239983),(1266,1855518784765689888),(1267,391848904930623519),(1268,495431697299800096),(1269,2629943),(1270,292764215570382880),(1271,57429843203460139597349006),(1272,689132662241525788),(1273,1441187618577842208),(1274,16913170532),(1275,72541157451000251958239256),(1276,210022760693822),(1277,50476822428524015631474729),(1278,9297848145814540156980),(1279,8855126288044705611828),(1280,262470492037476332793191841836),(1281,824256599686299783),(1282,103366241001619),(1283,117110606307475),(1284,4058747618660606066710),(1285,7933005284632488460420),(1286,120960709206164),(1287,210013029621815),(1288,29319919527915764756774943),(1289,1720437186975481918),(1290,1139527817807241364),(1291,105015844151461),(1292,3416373),(1293,968389382095757447),(1294,4868273510211776205743998495825940),(1295,4058707070319363227680),(1296,423374103261872160),(1297,725166961448943632),(1298,3383655),(1299,116010759012502),(1300,4169428067158266871840),(1301,194070111248406),(1302,3579091736498750619670),(1303,869294244422164616),(1304,968358042658701342),(1305,689133764974657566),(1306,1896106156053831718),(1307,292766964819214368),(1308,13422362677),(1309,13422796872),(1310,11806353092076122857501),(1311,7416307274094698725521),(1312,87971199090697),(1313,106389051217826614903808017),(1314,10201571352),(1315,138548666081304),(1316,1139534965371453618),(1317,210021686714423),(1318,170428664832038),(1319,4169428084752466501664),(1320,59847953106111429574983815),(1321,1008928926440472731),(1322,554661822473859659052858130574),(1323,176475978784806),(1324,16107044917),(1325,122113314174702019414425632),(1326,10200981528),(1327,29319919473846178935898120),(1328,711652310518341665),(1329,117661972078678),(1330,188573828309086),(1331,12752183459),(1332,1441205211434975263),(1333,65894390187793823386845316),(1334,29319845686892427106058248),(1335,29319919473868721944264712),(1337,51681207705638),(1338,900803498021822473),(1339,76471236595698683505442950),(1340,3449129),(1341,100617461989524),(1342,10201243672),(1343,99517748191253),(1344,549703412597448901392638066830),(1345,69521167673649411661299865),(1346,1035946125218201747),(1347,569516498076514531763534659736),(1348,10920927384338698674214),(1349,16913170625),(1350,1139511323186667653),(1351,307042076661112988414421516332),(1352,626461136084909589234153734276),(1353,116558433525784),(1354,12987016787982039982112),(1355,1589806406750928928),(1356,29319919527907518889558048),(1357,116011094679700),(1358,12987016787981905764384),(1359,4058707070318423572511),(1361,279803768023161519357078847496),(1362,66499000473372251483439244),(1363,1261090910939324424),(1364,4169459609949992132625),(1365,810731502521982997),(1366,1787965337157812228),(1367,1080973870121197640),(1368,10330613552982870114321),(1369,117658348167263),(1370,12101392913613734617113),(1371,900818887225417780),(1372,1261090910939324436),(1373,1396151622303997977),(1374,103366375415972),(1375,279803768023161519357078741012),(1376,99136086609449551411879961),(1377,29319845686892426971840520),(1378,12101573072442572193860),(1379,869298644079460514),(1380,122060220809287),(1381,72541747719780215866728457),(1382,34156213174251582665654304),(1383,1589814653826416708),(1384,279804977834523939713378205728),(1385,16912449621),(1386,12101519022650443767878),(1387,75566055071195379098968221),(1388,12885598272),(1390,13208364209364596613161),(1391,1932088225506574404),(1393,11843318661459562856465),(1394,103366375415941),(1395,99517749108884),(1396,1474645),(1397,864776896871931929),(1398,1481701871268839432),(1399,1481701871268823048),(1400,900799097895395409),(1401,15680241428790008881193),(1402,19647332181193240051105800),(1403,756683907134595081),(1404,12214509622),(1405,391851654179504150),(1407,3579091739247999451158),(1408,10330424401798990340103),(1409,864726316384329765),(1410,2629913),(1411,19647258394216945212899348),(1412,19647332181193240051105812),(1413,4169387534761150717984),(1414,436899747228860448),(1415,6715317457704702353462),(1416,6715326459403781218327),(1417,10330505473189352775685),(1418,106389641590200916993515552),(1419,12214255669),(1420,12885426229),(1421,495449289687171103),(1422,11275313192),(1423,15200680120022714261529),(1424,1445673074249875464),(1425,10330505466592283009046),(1426,1585320401323089952),(1427,14228103252),(1428,138552692867125),(1429,10330415389651463372805),(1430,66497856775239681491239059),(1431,29319919505397767626555414),(1432,16912449589),(1433,238047958655001),(1434,53330676514847),(1435,963862685744357416),(1436,4612122917624860950560),(1437,864791745917010068),(1438,3712121683769573464158399396782088),(1439,954848893111279751),(1440,14227767349),(1441,4868332964281059952614886513688712),(1442,1139527814250397843),(1443,116561117970485),(1444,66499000599473590939918484),(1445,716156463458951304),(1447,122060220833942),(1448,8043739798320541401236),(1449,8855391971833539076169),(1450,905316444572688532),(1451,96718234826099057001496593),(1452,11806208974137992675345),(1453,76169411045732989051043988),(1454,981897982156275909),(1455,118211795779732),(1456,11806479192864883712025),(1457,7896021713497137275014),(1458,855784546461016217),(1459,22064667280066536146149396),(1460,10920801280799883444249),(1461,623979815286653655155748282501),(1462,28412966638541544515338248),(1463,210014305050718),(1464,68009493737153780857798792),(1465,2150128559605231334346751075393563),(1466,4169459608299785142320),(1467,887315241612025989),(1468,3137895),(1469,105565935476894),(1470,963857191877664901),(1471,1013428127752904902),(1472,118210789040275),(1473,900799093062967305),(1474,869298644079460476),(1475,109413689344135),(1477,71937838568131166416920721),(1478,4169459615997909925926),(1479,1950150451093905444),(1480,69521019978091384634785926),(1481,122105677222655503727239217),(1482,196823789453415),(1483,4612194981816907989030),(1484,91819959591047),(1485,815249399827603589),(1486,210012559826975),(1487,196820165517382),(1488,1657386792527913008),(1489,508963389050437670),(1490,4169428079252424933407),(1491,116561722343508),(1492,116555749425224),(1493,58337681405932862709162129),(1494,8523364151434700800150),(1495,100617259638807),(1496,87971199107205),(1497,1139510222534189209),(1498,1040435979809603759),(1499,75564874335441879278280861),(1500,47833118138390),(1501,103366240837765),(1502,1080990368634101844),(1503,8855401035659521876039),(1504,959382182505652377),(1505,124807187701924),(1506,12101573059248096878609),(1507,968391031027835033),(1508,1013430327111630998),(1509,1040432131183132807),(1511,864796144500588702),(1512,9298023808193663434908),(1513,100617462079638),(1514,7084373982553354518678),(1515,963870386419851397),(1516,279805582186631672750512873504),(1517,279805581928377254618262143007),(1518,100616455241791),(1519,1080943079768596521),(1520,1013431422462099592),(1521,3210026235789811384351),(1522,1612345297286537254),(1523,8855301943827497287845),(1525,8302003207706644906119),(1526,9298239956233342033961),(1527,6494006103054195196039),(1528,7932964725840985636894),(1529,104465887043719),(1530,12618036865012607426579),(1531,959382179284066437),(1532,8855301925678172479529),(1533,824246703410585748),(1534,9298194926832661831741),(1535,11275640973),(1536,103366643851432),(1537,1612349146650828841),(1538,1612350795918270505),(1539,138554572144741),(1540,210013231210558),(1541,123314603042287727034376258),(1542,1139540462862303411),(1544,13577312605488041033805),(1545,138003139313814),(1546,170427993546777),(1547,10330320812410021150725),(1548,11806425149670160670752),(1549,202317723689008),(1550,16913399920),(1551,7932901679850289528979),(1552,968373436358566035),(1553,64383048427809403915411604),(1554,13614134027244725207072),(1555,1612349146651091017),(1556,8276134276315008738097187422486576),(1557,138552693194853),(1558,421967749342159459622661945971799740268548),(1559,959367338091905157),(1560,702645111263600673),(1561,14228660325),(1562,1396149973036507155),(1563,968391031363379333),(1564,869295345343127702),(1565,968380035039117471),(1566,968380035039142047),(1567,1585320401255530525),(1568,1585320401255964704),(1569,968389382498754719),(1570,97318054699140),(1571,112163609419941),(1572,1139527817807634633),(1573,9297875169613139968124),(1574,990909030104211589),(1575,1612345296145539113),(1576,1720435537305067551),(1577,7674638256168252850309),(1578,84628017435285879810891796),(1579,981897982156210240),(1580,12986944721041146249247),(1581,1134987379439861861),(1582,5829680090681671606345),(1584,15033172053),(1585,119860593524836),(1586,1540282755445891091),(1587,138548264091780),(1588,3579091739247529934880),(1589,16913170516),(1590,544758000333995134208894566557),(1591,31133418946815949248471072),(1592,968387732626989206),(1593,25635987503),(1594,9298127387684947132540),(1595,980480551227314684194674253890),(1597,25636462686),(1598,63472786966907651102848931733105393708),(1599,990910129817288852),(1601,1720568578212225056),(1602,990910129817165981),(1603,508963389050380329),(1604,207993875794555024665588318212),(1605,108312969494662),(1606,1540287703248609302),(1607,10920927381589449711621),(1608,7859128224800633462916),(1609,76170185763930494244798588),(1610,14508622630536774728974344),(1611,7932955736241568268447),(1612,76170591758968490734878868),(1613,7932816107058785976420),(1614,999917328266616967),(1615,14905446628855839596585),(1616,981902380337037398),(1617,29319919473868721810046984),(1618,19647332181198188725927944),(1619,14610298741271156064322),(1620,968389382095954055),(1621,34156213124710336087703600),(1622,3468280653921994932253),(1623,227055459901495),(1624,981897982156111924),(1625,227053312335894),(1626,2398355985748178894870),(1627,16913317990),(1628,24181209923189713613799432),(1629,12101519016052702380037),(1630,959372835784401053),(1631,108207052178234428816678950),(1632,8523395679379461947524),(1633,116561655144520),(1634,170428664832022),(1635,58035486844515704842289310),(1636,959382182773817476),(1637,5903665252851260653701),(1638,1080973868241920017),(1639,14228652096),(1640,855784545655709831),(1641,846777347407708328),(1642,16912253013),(1643,138550679740470),(1644,9297861653862831333392),(1645,116560447184950),(1646,16912924726),(1647,13577312604387119996969),(1648,968382783818088601),(1649,227053513662486),(1650,14905446628856175190060),(1651,154485746229270),(1652,63778253305456582278062212),(1653,2941239),(1654,14942340134597927993410),(1655,69521167673658758919274630),(1658,720663361822457991),(1659,87421443252359),(1660,14093821435703349223455),(1661,279805582297433744278649307167),(1662,34156213124709237045723168),(1663,968361891083722887),(1664,8153897781426361991190),(1665,108313439436965),(1666,87971199090823),(1667,8264857501485405077600),(1668,968361891486441620),(1669,292766964819296278),(1670,815249400364433540),(1671,990912328840544404),(1672,12986944724889504325663),(1673,824256600089026713),(1674,5903665252851260727429),(1675,52896666541324006669254792),(1676,138553499132096),(1677,118211795796118),(1678,1139528917520457876),(1679,7859128219301800099880),(1680,122060220457095),(1681,8486358058452854882472),(1682,995348850271567904),(1683,13577312601638340927529),(1684,1441187618913247257),(1685,1724940787072729168),(1686,120960574963781),(1687,120960709206212),(1688,1135026966690889852),(1689,53198824209243672341971077),(1690,12148039828),(1691,1035925232349929606),(1692,139100368904339),(1693,24092983358),(1694,968391031162069127),(1695,824256599485046919),(1696,122060220211335),(1697,4612122917624860639254),(1698,436899747228549142),(1699,981901280825409620),(1700,120960574963845),(1701,887312492832915590),(1702,10330415389651731947542),(1703,1396163716931960863),(1704,11806208971389683367967),(1705,12544222866020157857817),(1706,436896996973273110),(1707,990909029500035205),(1708,11806353092075787296797),(1709,999917328669024391),(1710,869282149525799060),(1711,905316444102901908),(1712,210014103625815),(1713,4058720597062372016160),(1714,87971199090711),(1715,959367338091905181),(1716,66497856775238581711192197),(1717,118211594543254),(1718,29319919527907518419558425),(1719,1139528917520588948),(1720,1139528917520195732),(1721,117112082899092),(1722,2064451),(1723,887297097791078533),(1724,2398355985748178763798),(1725,11806208975237504303121),(1726,508967237945376838),(1727,62129319952454),(1728,711647912471830561),(1729,981897982155882520),(1730,122060220809351),(1731,1396163717603188761),(1732,999917328669073543),(1733,11806353092075787255839),(1734,122060220833927),(1735,118211594215559),(1736,116011228913814),(1737,188022998622275),(1738,1720428389808480311),(1739,990910129817165977),(1740,238048629940246),(1741,1139528917520589001),(1742,12987016787982039588881),(1743,1139527817807241369),(1744,1139528917520195737),(1745,11806479192865823236121),(1746,1013428127148531847),(1747,64381498707634834069553192),(1748,968373436022988947),(1749,120960574455955),(1750,67103020661321796974485639),(1751,900782054793936963),(1752,2695489),(1753,13577312605486631624745),(1754,1008928926910234782),(1755,210014103412791),(1756,122060489285782),(1757,170434436251703),(1758,1396163717401862169),(1759,100616455241875),(1760,905311496300576903),(1761,1139534415078768836),(1762,959366238378950809),(1763,108312164221061),(1764,968374535467376775),(1765,1008928925903593630),(1766,1441249191900201020),(1767,1860034479021023257),(1768,792726454291046533),(1769,12986944728737324982289),(1770,10330469432297236119560),(1771,188022998622230),(1772,10330568530181138620424),(1773,237502095745086),(1774,1585320401457225760),(1775,139102448910420),(1776,116556554960980),(1777,13577312605487772540976),(1778,1008926177124515936),(1779,279803768539683864219828297748),(1780,1000352269719158943043713048608),(1781,549710364806472495737670254724),(1782,8117526773515532419205),(1783,589329282504743889796995547270),(1784,1071983720075411495),(1785,10920927384338698674184),(1786,959370086870941849),(1787,87971199082632),(1788,227056735281214),(1789,127005673521204),(1790,981897982156013608),(1791,14905446628856040955950),(1792,6198808639032118452264),(1793,3579060199205053530143),(1794,905324141086974097),(1795,7859137233649155645572),(1796,725163654659670032),(1797,120960709206149),(1798,1139534415213011077),(1799,1441187618107940889),(1800,999917327058518166),(1801,6420241645857945133211),(1802,15089914069593136472110),(1803,1860043277261791305),(1804,5131994375935408803559223275454609),(1805,860288145685758111),(1806,11806353092076257017881),(1807,981897982155915292),(1808,999917328065093785),(1809,96716463884617087231197205),(1810,959370086871089305),(1811,4169428084752600604704),(1812,4169428084752130842656),(1813,4058720593213074628633),(1814,1860043276791914518),(1815,8117526774615245389956),(1816,1612350795918532681),(1817,4169428084751660736537),(1818,6678405983748827086872),(1819,855784545857036423),(1820,6235720160275651002503),(1821,8264965591174996852832),(1822,13208693013375725256811),(1823,1013410532143866004),(1824,100616253898804),(1825,6752323571581363363988),(1826,1013396238090027156),(1827,1589832798251384880),(1829,122406949266701350246432772),(1830,105009669398550),(1831,7822243731756700311687),(1832,235303072489566),(1833,8322318400),(1834,436896996973273113),(1835,9297920205609078169724),(1836,5645383803774993989662),(1837,6678505071188846551193),(1838,3023169),(1839,15200626083972602404881),(1840,138551887568968),(1841,508963389251969097),(1842,11342110805),(1843,233104049233982),(1844,1616854395545722935),(1845,139102516584605),(1846,1013431426018943123),(1847,1661864000788758560),(1848,12080291892),(1849,34154847921516098097430545),(1850,11806425149670294937632),(1851,8265145769249046364316),(1852,119687825583426245176467500),(1853,83018966900767),(1854,72541415930626955229036656),(1855,29319845686888028388589600),(1856,60480052248614),(1857,7342628397935618048132),(1858,9297983259302731743356),(1859,34154847921514998585786385),(1860,1616854395545960510),(1861,11806425167262682431505),(1862,4169401061503622692881),(1863,14093821435703147896863),(1864,279805582186631672750512799761),(1866,53198602834803988945272968),(1867,15680241429890661425200),(1869,72544035363752132389445656),(1870,2292187139941215097370564656316460),(1871,1008906378532282399),(1872,237502095745118),(1873,981897982156275784),(1874,8264843959344669401113),(1875,824246703410585736),(1876,19646815640836177815306257),(1877,10330361346455935041543),(1878,240188780329932567419241570324),(1880,62129588387888),(1881,208277401565688834576460889038902555557916),(1882,14093821435702678134815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696160,get4 s2696160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a50ec5ef1439 0x223c44b85ef04c6 0x379c4514263943a 0x98c459887d0bde) (w 0x287633e893c84c7 0x2a861318a718cae 0x98c550867d1151 0x37f2131c7350bda)) (q (w 0x170a550c5670aea 0x42c5a24adb9c8e 0x237432b889c95c3 0x2d1633f8b1895fb) (w 0x2d145a6c67f1139 0x25ac0be426384c6 0x2e260198514968b 0xdaa5e6c65710d1))) (q (q (w 0x22ca5f4c251049e 0x2e4c1fc4c0f94b2 0x1e6a5c9c8e307ea 0x2d4063479b97d2) (w 0x33205ac1a103ce 0x79e05681fb0962 0x2c9262fc25f1279 0x302a592c6cb0eca)) (q (w 0xbdc1664c798a6a 0x33c649b86c09903 0x17c41314cf382fa 0x132e265863684c7) (w 0x15e42b385751c3d 0x391e18988e29bcf 0x2d604b82290169 0x39261c583950dd9)))) (q (q (q (w 0x391e1fa8e4707f5 0x3584239860b0995 0x3a4e24884308997 0x2e4c72382b71bfd) (w 0x29425c9c695056f 0x42c5964e9980f2 0xd2416883fa965b 0x163c46542d1871e)) (q (w 0xc1470981f89197 0x2442709c4b30962 0x10542894eaf8bde 0x4c0068b5d002e) (w 0x17c5c94513890e 0x5de07580f502ee 0x60262fcc5f0559 0x1b040bb82b71c96))) (q (q (w 0x392e07580f50e1a 0x2e4a75bc6571021 0x3ac07a813502e2 0x146e207851a9727) (w 0x3ae6030843d12e1 0x129a75dc25f050d 0x1ec6b08c09079e 0x3aaa253c58f0986)) (q (w 0x4d475c4eab826a 0x375e09b8dd69d73 0x1c54711ce230559 0x60436386c90dc6) (w 0x317e62f888c9d7b 0x273275ec3171d79 0x225c4438b93099e 0x5c42c788831102))))) (q (q (q (q (w 0x1d9438b8b929d7f 0x133c65185c3081a 0x3b060b881730b1e 0x1c444898a7904b5) (w 0x111c5c9869511c6 0x3d418b8ec111d2 0x163c4cf8c7b01d6 0x170a223c173026a)) (q (w 0x1cac4e487cb094e 0x296a253c58f18f6 0x1b94143834704ae 0x163c63d84a70e2a) (w 0x3ac34686d50d2a 0x111c482891b01ea 0x4d44cf89750bae 0xa1a1a3c17102e6))) (q (q (w 0x170c3b286e71606 0x235434684cf0daa 0x3afc1a388d111ca 0x31ec07580f50bae) (w 0x5cc09a858f133e 0xa1e2f7893702e2 0x221c48b88e902ed 0x170c56585ef1236)) (q (w 0x1b04386821f0302 0x3aec21441778eb2 0x1a24346871b0daa 0x276442f843d091a) (w 0x1c9436e80711582 0x239444089bd0eb2 0x175c079817711a2 0xa1c2c780eb01ea)))) (q (q (q (w 0x245c4748b9282ef 0xaf43cd4347899e 0x20f43e682251c32 0x2352214c8771032) (w 0x333421484cf068e 0x16fc2e185490bde 0x5dc093813102e2 0x39c143870d0eb2)) (q (w 0x22f20b8c58f01e2 0x392c49b8ec10bde 0x22dc466887f043e 0x98c0b884a51192) (w 0x19fc2f68a710be2 0x1c043718c5e82e3 0x22340388cc5062e 0x17c409b8661135e))) (q (q (w 0x19f44a28eaf02e2 0x99418582ac82ef 0x1d2c4cd870507a6 0x2b0421e851d155a) (w 0x220436e872500e2 0x3d447088e5126e 0x163c1ac84a501d6 0x19fc2f881371aaa)) (q (w 0x99433f89bc84cb 0x4dc13181771aaa 0x28b20b8c5ed02e2 0x205a0bbc58f099e) (w 0x17c4644887d0046 0x1d743a18177026a 0x163c44f84cf0b86 0x9962f788a282ef)))))) (q (q (q (q (q (w 0x9940bb821f1699 0x5de079867d1152 0xc5c1ca838b04cd 0x21f45a682879c8e) (w 0x24dc09a85f10b6a 0x170c3b287590e2e 0x163c44f88af099e 0x19f445481770426)) (q (w 0x5c41318dfb04ca 0x5de360818082e3 0xfec1fa83c5193d 0x9960388ebc84c7) (w 0x388a185c1371621 0x170a1a3c7170dce 0x1cb43b28ac10a32 0x87c18b8265068e))) (q (q (w 0x3392132c071099e 0x15d465844298b6a 0xac06344478ace 0x30fc63b45198062) (w 0x2a8a344cddd0b86 0x10f403185210086 0x8601180208dcb 0x280238dc1710e69)) (q (w 0xc5c4ee47358ab6 0xc6c3d847cb899e 0x2f7c44b499b862e 0x167c41349bd9336) (w 0x41c08b879093bb 0xf441008a20945b 0x10d474c4a218b3e 0x2a8e05280c694b7)))) (q (q (q (w 0xd22581c391101d 0x22a24dac2ad136a 0x2e4e33e8b118b0a 0x265a62fc1070ead) (w 0x4dc109899781e2 0x322670b875898ef 0x7ea64fce170d81 0x2ac0f381f514a6)) (q (w 0x21464be885094a7 0x271a0bbcdcf02ed 0xd9c1b48275024e 0x331632b89489963) (w 0xe4407886f50305 0x119657684648deb 0x2bb609b8cf118a9 0x28942908baf17c9))) (q (q (w 0xd3a5d7c43b12ea 0xd3e1268251075a 0x2f9613e843b0d39 0x18ac14b84550bd5) (w 0x18ae06c8122852f 0x37666e786c11bb1 0x1bd6108825f0de9 0x37ee5ef8a750559)) (q (w 0x376270cc4870829 0x2c425f4e238796 0x204c10987ee9c97 0x37a67248de89d5f) (w 0x132475dc55b0b89 0x3afe18483f89d7b 0x33a26f4cde9078e 0x18a4287818b09ea))))) (q (q (q (q (w 0x52c0a2841099d3 0x15e43148ce90a2a 0xf3c75f4ce98226 0x2636109898c9d7f) (w 0x1cba760c1371179 0x30fc3974ec39ac2 0xcca143cddd050e 0xebc4234ec585b6)) (q (w 0x390e08c8e42875f 0xfec1fa831319c9 0x3aee2668eba99cb 0x766636835503b1) (w 0x27621aac7070ac1 0x2112034c069084a 0x4e44a6470780ca 0x19460b41398a36))) (q (q (w 0x25360328b2a8a37 0x320a09ec11f0279 0x15e409e4b2b933e 0xe5418783fa827b) (w 0x137426c8dfc982f 0x13762c788b089b3 0x1cea636c22319d1 0x153c6054c838102)) (q (w 0x3582674c5c30b7e 0x45c62f4d618c36 0x39241e38e7498bf 0x3b1e3978e7599ca) (w 0xb9e2fd85fd05cd 0x3392764ce4919c9 0x3532672c72f1bfe 0x3ac34b4d4d826e)))) (q (q (q (w 0x49c7264ecb81ea 0x3b3645887589c9b 0x143a767c71b0fdd 0x28da768c4f5021a) (w 0x10ec55a4ed384fa 0x3b5634a8e48956b 0x211a76bc5b51c91 0xe4443c4ed9869e)) (q (w 0x3b6e090878c90f3 0x20d265dc0671975 0x110c290485790ae 0x16d47644edd826a) (w 0x177a76fc2110c72 0xaa22efc43b17ea 0x18bc32442a98632 0x16d43bf86948c5f))) (q (q (w 0x235416588e48c93 0x19fc3bfc58f11be 0x3b8633d85f897eb 0x1d644ba8a250bbd) (w 0x29bc2e1806100ce 0x110c4b845df8876 0x26da771c13500be 0x3bc42284730a9e)) (q (w 0x31f62618c7c9dcb 0x39c3658aa712d1 0x2a9e2e18a5f0eca 0x22f2773c3c51401) (w 0x1b842e14ee99096 0x33c40c046e180de 0x66c2a7873099e3 0x1a466f8aad090a))))))) (q (q (q (q (q (q (w 0x1d0c3c286e90dca 0x188c1ca838b12ea 0x1f2c3ac875d0ebe 0x133c10c85c315b6) (w 0x1b9618b84ad0b1e 0x65c0cd843d027d 0x163c2a78731161a 0xc5426886e0827f)) (q (w 0x10dc179419b8442 0x163c2e18a6f0eb2 0xbce179875889a3 0x1b8675f8e4907e9) (w 0x170c61f830918f9 0x2724156825b1d7a 0x1c4438a899f14f2 0x1b8212dc2190e1a))) (q (q (w 0xbcc61f872f11c6 0x163c26884c30992 0xc2660b82f38432 0x25d44cf8261094d) (w 0x163c386871504b6 0xc2412dc0710432 0x4dc46288c91002 0x1294038821f025a)) (q (w 0x129e2f68ee08613 0x276466f85d30559 0x1ca437184cf062e 0x8843d444d18f0a) (w 0x1b943ff45d38432 0x8641c887ca8dc3 0x36c45e47319022 0xc246784b0d8fca)))) (q (q (q (w 0x1b943e8430980e2 0x1f943fa87ed0fe2 0x2324372880098fb 0xc5c58680db118a) (w 0x1c467846e5894a 0x1b94184891a961b 0xc262528c3118fa 0x1b961e5813715e9)) (q (w 0xd5c1a8864b1845 0x3712611c11915eb 0xf8428a864b1a06 0x46461183b50cd6) (w 0x203a5c9cb931847 0x7fc10887c3027a 0xf2c09b86e51ce6 0x22340388945062e))) (q (q (w 0xa541d28ae4827b 0xda41b388331c76 0x84459e83bf07a2 0x230c19c8e6b101e) (w 0x1c6c3f58071027a 0x22344a283171726 0x129c77088651222 0x1cec586878c827b)) (q (w 0x29dc572810d1a3e 0x49c6188295074a 0x2fcc7358a6706ce 0x1cee38d833906d2) (w 0xc2453bc3cb10fd 0x3b842eb83bf0e76 0x21fc09b8cf08e77 0x1f62586cc310612))))) (q (q (q (q (w 0x27125c9c4a518fa 0x2b2c59b887f1196 0x145c5c98b0d00e2 0xc244434acb9862) (w 0x1a5c67443099596 0x25d44e48c651597 0x19402f870d0e2a 0x163c18b8b3d1c3a)) (q (w 0x221c40487e51236 0x17e618891711d2 0xbca586c40b18f9 0x256c4a7881904b6) (w 0xc5c187812d120a 0x2c340388b3d19e2 0xc3476a425b9862 0x25d41fc83f518ca))) (q (q (w 0x19c3b287590e2e 0x133c55385c300c2 0x225c3fe87d9166e 0x96c44988831086) (w 0xce4618851700be 0x1c6c735873b0612 0xfc202fcee10bae 0x182c09f872f1c92)) (q (w 0x1a466f89370c1a 0x1d7c38b87430f0a 0x170c3b287590eba 0x133c2c7840b0432) (w 0x64a034c317095a 0x13445e2805d1c12 0x14743d787470e52 0x328a09fc4cf0b1e)))) (q (q (q (w 0x6340c781ff00ba 0x133c2c7813f024e 0x10544e58dc6827f 0x96e434864b0936) (w 0x23141e58e031d65 0x1064267813f04b6 0x39ac0d78c0f0b1e 0x15e428a8d9f15c2)) (q (w 0xc5c607413f8226 0x1cc209fce6b027e 0x39f212dc58f0cae 0x317c0c9818d0102) (w 0x20f4179c22b19ee 0xe440cd8b350f9a 0x96c4a7881904be 0x1b84459419b8b1e))) (q (q (w 0x4fc0cd88ab115e 0x21f209fc16f0816 0x17c611813f1346 0x308c2b584a7027a) (w 0x17e253813d00be 0x17c33f8c2315f9 0xefc4b688b6827b 0x24dc6048127026e)) (q (w 0x10944ba899f00f6 0x13146518759083a 0x39ac57580710b86 0x133c09e871b0fbe) (w 0x237447088e50b1e 0x19fc44088d511a2 0x28aa03dc05f1dc2 0x19fc46d413d824e)))))) (q (q (q (q (q (w 0x3b8402f85ed00f6 0x2da203dc67d00bf 0x1b24371871506de 0xb9a09fc3170d8e) (w 0xdb20cdc95b099e 0x224481405980b2 0xb9e32b894a84b7 0x224a184c4f10a51)) (q (w 0x66c18b89170bee 0x2f721b7c95b1836 0x17c44a9898f0522 0xefc2c386768523) (w 0x14ba1f8c36d1c22 0x263c2c389530bd2 0x252a212c5fd0cee 0xefc4b688af1512))) (q (q (w 0xc5c1f88275084a 0x28944cf82911126 0xdbc3c587810dce 0x19ec4a088e112b6) (w 0x5542fe867d0cfe 0x257c327894a8523 0xa46464829106df 0x38f21b7c67d06dd)) (q (w 0x1e0441c8a2502c2 0x256c267819b1c66 0x17c42fa891712a6 0x224a0cdc3390bee) (w 0x250449a819b0286 0xb9c457419b8fe2 0x10966da8d4885cf 0xa441b7819b05cd)))) (q (q (q (w 0x258a0cdc8c9126a 0xb9e4a382918d02 0x14ac29685ad08b5 0x129e32a893086df) (w 0x1932256c30307cd 0x1eaa262c25104a6 0x1eda28ec21b040e 0x81628e8827040a)) (q (w 0x15ae45280f3114d 0x14a2370c6571261 0x221a38dc5a50896 0x351a394caf714ea) (w 0x17aa398cca101e6 0x1c0b2473b8c8e 0x14b42a085b28e8f 0x188433b45418a5e))) (q (q (w 0x56c20848d18b26 0x740be490382c6 0x110c34e49a38302 0xe5c2a244438506) (w 0x35e22a2c21f061e 0xe3439149cb8796 0x268c34b4723872e 0x1c444be86c5186a)) (q (w 0x306c4ad4a2b8e1a 0x144429d858295fb 0x234451453b8a2a 0x5143cb4b0d8f66) (w 0x2cf604680890f56 0x20b43de81451905 0x64c0c68d05167a 0x2e4e3258528967b))))) (q (q (q (q (w 0x2f1620984150a51 0x184a5eec6570e71 0x3042309c6ef0eee 0x38a46ef4777899a) (w 0x249433e8921041e 0x2ffc48383a29823 0x8d41a98351100e 0xa943df880b13e2)) (q (w 0x32c45d787591ba6 0xce41a2885d0b22 0x248434085f8854b 0x117c608892d054a) (w 0xa842fc42a5924a 0x304633e8c6a975f 0x2e6420081e517a9 0x25b43f08d21051e))) (q (q (w 0x25a419c815506d6 0x306e42e891f02aa 0x18c42f682a51751 0x1a448642a59836) (w 0x249440582e50bde 0x1a1c5ec8961074a 0x235c1e882a51256 0x248c44481ff080e)) (q (w 0x20bc3a6826b1736 0x25a42c7814d028e 0xd4c1a8849b070e 0x5bc1ac885d124e) (w 0x306c60889210672 0xa962c78ba280d3 0x37845d4855d18dd 0x24940ff858f054a)))) (q (q (q (w 0xefc13a82991732 0x1f847278bf306d6 0xd1403489f10222 0x306c60889210672) (w 0xa961c88b3480d3 0x1a649180690af5 0x16ba172c317153d 0x3640b3457b862e)) (q (w 0x8c32b80048e9b 0x1c940c18ab51dca 0x4b409a8e170d82 0x29bc4b884c30992) (w 0x1c434188d7043e 0x249c47685f51112 0x24ac21d89230b1e 0x27c603487e71cc6))) (q (q (w 0x229455385ed16a5 0x163c42e821f0cae 0x24942f8888900e2 0x139a54fc0690fce) (w 0x27c454f88d70cfe 0x86c5ac44e79246 0x2a7e14c8d3e93e3 0x60c09380e705f5)) (q (w 0x304449042fb8302 0x1d2464644e789ce 0x38b43604aa78ee2 0x222a5a9c0f10c72) (w 0x21ac28a4b598286 0x13cc2b88bd71326 0x1e4a435c0e309e2 0x193c39c4993979a)))))))) (q (q (q (q (q (q (q (w 0x4400580151753 0x306e32a88689823 0x4412883530fc2 0x2f743c94c23849a) (w 0x2c0088c2318d7 0xc5c39b4c23802a 0x308e61187d698df 0x3712245c48d0915)) (q (w 0x10c2126c24d04a2 0x161c564448d9ae6 0x31f6327887a9593 0x2de44684c838e72) (w 0xf2c7334c8d8872 0x14cc67283ae99e3 0x2a742e18387091e 0x1e8c38b89c907ea))) (q (q (w 0x1e1431b898f0f4a 0xf2c438885319e2 0x308c10f84cf0c36 0x33c67378de299cb) (w 0x33c41868c8d19c9 0x308c10f83cb0c36 0x2b046d883f8991b 0x238a560c21f062e)) (q (w 0x31bc6784ce599da 0x1dec0b08be898df 0x440058015191a 0x1d8c3c38597103e) (w 0x4400a800b0b1e 0x10d45608736991b 0x2c00a85eb0be2 0x308c129824f0022)))) (q (q (q (w 0x542f88c6e84a7 0x308c10f80110016 0x2b0664682530c32 0x1e1a129c9f904a5) (w 0x1d644cf82531426 0x2c00a8ac10b86 0x308c10f84cf0022 0x27e66fc870c84a7)) (q (w 0xf443bd8c97103d 0x2c12880150796 0x93e1df824f0022 0x16c4002425184a6) (w 0x211406981350b1a 0x170c0da82650042 0xfec0c18181153a 0x134438986c70ebe))) (q (q (w 0x1cdc39c8071062e 0x21b412888610be2 0x214c008800b002a 0x308c10f84cf10e2) (w 0x93c3b140059cc6 0x4400a800b000a 0x1824434400584a6 0x16ec3ad89870cc6)) (q (w 0xebc43d83870aba 0x133c4238ed90ff6 0x865e68005109e 0x197c23c853d1c5d) (w 0x163c3b184f1098a 0xb24008800b002a 0x19ca010c02108be 0x19fc01040d387a6))))) (q (q (q (q (w 0x2172002c005109e 0x2c6a002c0051836 0x93e18b80218c36 0x9462ee84450bb5) (w 0x50c129c5f71085 0x8c3b385d484cb 0xc5c6478c950dbe 0x17dc39b806504c2)) (q (w 0x5439c800510b2 0x8e10f80110016 0x2f340118ed9109d 0x3902011cc1110f6) (w 0x1b9464a877b01ce 0xd14032831704c2 0x1442c82650e72 0x541a7874f043e))) (q (q (w 0x216412980110016 0x182443d4261800a 0x2c00a873904c2 0x3252011c0230022) (w 0x31aa130c21f062e 0x4400580150046 0x541a789928047 0x5464180110016)) (q (w 0x3872132c0110016 0x94a164c36113d6 0x94e0028859062e 0x17bc42c434f8592) (w 0x186c6144005800a 0x1a5c43888531812 0x4ac099899f0f0a 0x38741a7870d0e26)))) (q (q (q (w 0x94c01188530796 0x9943a780050f0e 0x8e008800b002a 0x267c002898f0f0d) (w 0x1d3c1298e1d0e1a 0x994008800b002a 0x141df8a66800b 0x2c00a80230ef6)) (q (w 0x31f2002cc230022 0x2c00a87390cfa 0x1443280238022 0x94e2b88514800b) (w 0x1e1a132c5711909 0x2f121a7c2750bd6 0x36643d243af800a 0x5543bd89e1088b))) (q (q (w 0x81c6c1852d024e 0xebc2c385a71056 0x11dc23e84130906 0x14b2262c005082a) (w 0x14f600284150826 0x87c1078d831466 0x11f424184c51bca 0x131628b800508ee)) (q (w 0x120c2db85b31789 0x319a2ddc00508fa 0x16ec6f285d58cfa 0x1423b847d0906) (w 0x16ec0b0852c8b77 0x16ee00284150826 0x1bf45098619069d 0x142098417143e)))))) (q (q (q (q (q (w 0xf2c1fc870d133e 0x197e2c38bc4869f 0x13140028317069e 0xb221a7c5bb0ef6) (w 0x1bfc1b042c98796 0x197e002865e898b 0x1b7e50985f10f0d 0x1e7c29681270989)) (q (w 0xd3c39b865f0dbe 0x104c2dd877b0796 0x284a1a7c005082a 0xf5c3bd465f910a) (w 0x14f428b81551466 0xce456383508a7b 0x1cdc34286408dbf 0x2f743c985170be2))) (q (q (w 0xd3c62b853d0f1a 0x14241847d08ee 0x1b9638c82508c83 0x91c3c346fd8e66) (w 0x145e2899f0c82 0x387c1d887548dff 0x7fc10986090812 0x378c2e18637060e)) (q (w 0x11dc23e8483099e 0x1c663c08759000a 0x161c38c85f71d45 0x1a1439c8de5075e) (w 0x1e341df834f18ae 0x19043c3861b0a7a 0x1423b848308fa 0x1c1475043af8dfe)))) (q (q (q (w 0x1bfe47f83628a7b 0x1bfc5e285870a79 0x1dec1d7873704fa 0x19043c384150826) (w 0x19d21d7c5bb000a 0x14b40938641910a 0x105420985290b0e 0x16ec3bd83af000a)) (q (w 0x16ee2b8850c875f 0x263233ac3391491 0x84c33a877b164a 0x1b4c2a4878d1bca) (w 0x14345e08dc301ce 0x2ea43aa87310a22 0x328420a8411082e 0x11dc23e8483075e))) (q (q (w 0xebe5ee8793000a 0x105e2d4822f1b59 0x361223bc5a51b09 0x18140c1447d8b42) (w 0x1b2c76f44838302 0x45c28845a58e2e 0x41408a87628c0b 0x51c0a887628da7)) (q (w 0x20403b87628dff 0x1f404387628e33 0x198c3ca8c188e63 0x14423b3c3990422) (w 0xd5c3c3cd73188e 0x12362468bc08f2b 0x4ae09586491d91 0x17122f2c5e50559))))) (q (q (q (q (w 0x17cc3ca47fb8ab2 0x2e22427c3510c96 0x12d40624853806e 0xc5c1534859819e) (w 0x21b62d58db890bb 0x2bea438c31719e1 0x214a47fc27d0876 0x263608b802917c2)) (q (w 0x264e2c684c3165d 0x13c401b80330a21 0x18402181808067 0x15dc2b4800c8087) (w 0x27ae2288b7e93c3 0x214c2b685630019 0x6b629f81ac9493 0x343a4dfc4f5137d))) (q (q (w 0x16846dc4a678ac6 0x2b0608982528b43 0x295452982f514a1 0x15c42e74a53814a) (w 0x9f4171852294ab 0x10ec09d859f1132 0x17d44ce896285c7 0x143a171c3d105c6)) (q (w 0x15c40898e4510d6 0xfe40ff82011036 0x226418b8ce30e1a 0x25642f685f112c6) (w 0x76c1ac813b05c6 0xb8e33e891d07a2 0x352428885cd1aed 0x29ec32b88b48a47)))) (q (q (q (w 0x1052435c67d131a 0x332432584f50936 0x25440b78c2310d6 0x195c4fe486b8cfa) (w 0x233c33e895110d6 0x23ba171c67d05c6 0x34140c9850f0056 0x8e611c85711582)) (q (w 0x24ea435c67d1661 0x173441f8a0d05c6 0x13bc72b8193045e 0x21ac4fe88b50bee) (w 0x3712171c4ff0cfa 0x104423780e10f0e 0x17340c68d050326 0x1452070c50f1782))) (q (q (w 0x37146828d030b9a 0x192c27a841515ce 0x25cc29140e181c2 0xb8c070c0e1131a) (w 0x13fc43588b513fa 0x16dc4d7867d10f6 0x148e1058d7a85c7 0x160a435c1490a59)) (q (w 0x13aa2c1c47508fe 0x112c00644eb8962 0x87c56d48ef94d6 0x25ac591498d862e) (w 0x193c455499d8b86 0x29ae69d8c0293fb 0x27f4560c67d1169 0x2c9632782e295f7))))))) (q (q (q (q (q (q (w 0x2dfe0a981490f25 0x7720f0c45d03c1 0x1334263845d96e6 0x2dd41ca86d104f2) (w 0xf445ed87a51746 0x8ac3ff88231d6a 0x2340c981ff046a 0x186c2c788af113e)) (q (w 0x53444d4b73862e 0x2dd41e883cb1046 0x49c5b987b309aa 0x2dce18b861b0b1e) (w 0x226c27a83410cc9 0x22403f84810f26 0x6340c781ff00ba 0x19fc44e831716e6))) (q (q (w 0x175c2e88afb1152 0x19942fb887c8ccb 0xb2c4514665916a 0x2bec454858f0cca) (w 0x2dce1e58ba28ccb 0x22b42f885ef00bd 0x17e45a8afb0cca 0x208a332c3cb14d5)) (q (w 0x19fc45a4afb829e 0x2ea61e58d3a9713 0x1bf642d84a30df9 0x27a2372c6e50dd1) (w 0x216e18b820707a2 0x10d426080850f65 0x163c504898d1552 0x5740ab88a7075e)))) (q (q (q (w 0x2636451812702c2 0x2d3c2d588ef0a59 0x27a60b084f11b36 0xd8a5e2ccaf0e19) (w 0x3b0a5e6c27d0a7a 0x18ec3d088e3098e 0x1e043b7860b0c1a 0x22c45d185dd171a)) (q (w 0x1f6a5c6c61b0b1e 0xdb4411814d131a 0x263630d83bf07a2 0x8ac02d80a707d5) (w 0xdac0c8879306fe 0x2c34479810706da 0x2e7c21a808500be 0x1ecc509879f0eda))) (q (q (w 0x26345ba84c109aa 0x227c4578b8d04ea 0x163c080889b1156 0x228c2f788ad0c36) (w 0x229445a867d1152 0x2e2444e83171ce2 0x38743ed405f90fa 0x284c3d2871700be)) (q (w 0x22ac5c68275131a 0x227c18b81011136 0x17bc456887d115e 0x163c5c4889d1146) (w 0x229445a867d1152 0x2c6c411405f9ce2 0x21f418b884713d2 0x1ecc332889a8f67))))) (q (q (q (q (w 0x22cc45d805f114e 0x22b45c4889d0cf6 0x21f433e85ef1152 0x39c445288a3116a) (w 0x22ca02fc8a30bee 0x17c44568e630bea 0x17c22f807b00be 0x15ae45a85170ad6)) (q (w 0xc3403085a50ec9 0xb242328a9d0ffe 0x352444d85490af2 0x56421a841302c2) (w 0x2d3c2948823024e 0x358c2c385971b0a 0x22bc44f8847043e 0x15ac45384f1116a))) (q (q (w 0x2d3a164c05f099e 0x16962c3859715f6 0x15242968d4916fd 0x27245cf85c1086a) (w 0x284c3cf87a30eda 0x36843ff82190b4a 0x22ec27882c90fb6 0x17d445984cf0bae)) (q (w 0x229c33f889d00be 0xdba164c8b50ad6 0x226c41181611c6e 0xb241df83cb07a2) (w 0x22d4278867f113a 0x15ac453805f08be 0x39c445242c98bae 0x1d62164c2c906df)))) (q (q (q (w 0x1ece26785c51bf2 0xb2616485f11159 0xb2443e80710e81 0x2adc6a9474180be) (w 0x84c02f845f0e82 0x3f63ff816f01fa 0x14a4093843508c9 0x29ba3a0c4f1169e)) (q (w 0x1d042c3899d0ea2 0x17c03888b3099e 0x229c164887d09e2 0x1c09147418ad6) (w 0x84c33d87408ea3 0x22d407e88a50ffe 0x35241e88d2481fb 0x8640a78b7f1046))) (q (q (w 0x1ffc45a867f113a 0x3f43ed85a509e2 0x2dd22d2c56b114e 0x115c77047ff862e) (w 0x28346a481070f26 0x16942968d6b088e 0xb2402f845f09e2 0x229c45a80fd0fb6)) (q (w 0x133c6d940fd8ad6 0xdba223c8b31176 0x36843ed40fd81fa 0x22d473888a50e82) (w 0x169607e856b114e 0x87c3ed8da106dd 0x15ac45388b50b4a 0x10c241436f81fa)))))) (q (q (q (q (q (w 0x205c0c18b690a02 0x227c3ed8071043e 0x1b2c43e8317099e 0x1e0c3a1878b0dce) (w 0x276403184488087 0xdba031c4cf15aa 0xdbe45a8b4d0bda 0x186c223804319f9)) (q (w 0x22b431884cf062e 0x10e3ed821f10fa 0x2b7413a8e111135 0x161c29784350bc2) (w 0x33e4411814f16de 0x10c3c08a25133e 0x19ec45988bb088e 0x3f40d78b89113a))) (q (q (w 0x22b445a856b114e 0x17c164887d06de 0x10c56088a88087 0x17e1e88a288087) (w 0x10a07ec55f0ecd 0x13544eb42c993fa 0x19321b7c21d1562 0x36406e852b0a86)) (q (w 0x111e5a285c481bb 0x2ab2224c1610a61 0x1812241c06700c2 0x53c6dc450189e2) (w 0x12bc184857c8a63 0x290a23fc49308fe 0x8242e1454389aa 0x310437e455f8b2e)))) (q (q (q (w 0x15f621684708ad7 0x358a2d2c4751b95 0x115c29645e187ae 0xd040ad836a8c0b) (w 0x1d0608b8bf68dfb 0x80c2cb83d70d15 0x10d42c38a6e8d17 0x36da3c9c52d0a56)) (q (w 0x104a3edc3cb110a 0xc246c68b4f01b2 0x208e2d28430902f 0x2b5a0d2c1a5183d) (w 0x3c3a848478ad2 0x143401a85468ea3 0x21f62b48aa4806b 0x283244dcca70d11))) (q (q (w 0x22762788d49102e 0x24a244fc4c318b1 0x2de45cf48a38796 0xb6c64048a59d1e) (w 0xad615a88a786ee 0x35ac296846d07d9 0xaac30c8df087db 0x5fa454c3171b66)) (q (w 0xebc3ab417f8e52 0x1600288768e53 0x30620d5c3170355 0x4fc0c147579642) (w 0x21de0a88bca827f 0x22ae084811b0e51 0x22b670782071641 0x222a09fc071027d))))) (q (q (q (q (w 0x2fe2457c88901e6 0x29d415588b397be 0x2b426d80c89177 0x1f0c105883291e7) (w 0x275e329893a931b 0x3b6a4fec6531239 0x3aac5564a43821a 0x67c0fc4aa58a36)) (q (w 0x1bfe0aa86fe956f 0x14c2300c5a70c01 0xd0c0d245318b56 0x290e08c8a42834b) (w 0x38e236bc2350dad 0x13dc23e4ac1845a 0x21ae27c886a88fb 0x184a423c4f3108d))) (q (q (w 0x12c423f46138bf6 0x2b5669a896888ff 0x264a246c1190919 0xc547544437886e) (w 0x5fe0b7817e9327 0x76225ac4b51c25 0x86414341d9823e 0x1fdc07c88b4850f)) (q (w 0x2bee006872895af 0x2f42586c1a1033a 0x1f543bd4b21857a 0x1782209c413082a) (w 0x3cc49145e18b2e 0x4cc076477b9262 0x154a3eac1830302 0x3b42ff45538992)))) (q (q (q (w 0x1f5403380610d2e 0x17fe329895881db 0x218a34bc3d906cd 0x54c3c847d5822a) (w 0x4541ab48638292 0x2d3613e8ba4968b 0x39825b4c6511219 0x36da5bfc90d01e6)) (q (w 0x2e2610883cb0ef2 0x23125c6c10b1b55 0x13941934ba58c9e 0x2f4624186e8864f) (w 0xafe15f82c50665 0x305449d85a7107d 0x284c3d287051b0e 0x258c1e585f112b2))) (q (q (w 0xfa2199c5870bea 0x30e441f41e383c6 0x2fe64ea883e97ef 0xb2c422859d0995) (w 0x1cac3c087a11976 0x186c3b88a250ede 0x24b417187f71c62 0x2544484895f15a6)) (q (w 0x25644b1891d0876 0x22642fb85f10bea 0x2a9c61344cb9276 0x17c44ac861b1276) (w 0x21561e588548ee3 0x2472484c7a51b6d 0x17d44b187710bee 0x24b2265c4cb1132))))))))) (q (q (q (q (q (q (q (q (w 0x2a9e171877195a6 0x14a421a8ba90bb5 0x17d44b1861b0666 0x27e443c433389e2) (w 0x352445a85711036 0x20fc1e884f1103a 0x20762db89af0c02 0x143421a89030a59)) (q (w 0x205c2c385c7114a 0x180441f881d1992 0x21ec2788333119e 0x26bc2fa89630bee) (w 0x132c2f889590b6e 0xcce4a88c2b1132 0xccc3fb82e31855 0xc6c4f9433392a2))) (q (q (w 0x1c46ec44cb8436 0x373406546018792 0x15cc0eb81ed070e 0x206c26f809b10ea) (w 0x86c1088d310f9e 0x168c2d480e703fe 0x1b0441f8c550302 0x1c46e786010e1a)) (q (w 0xf2c55387f7026e 0x4dc0bb41d78666 0xe1c65a417780e2 0xfcc1c3899083db) (w 0x206c38b811f0ae2 0x32e423382110e5a 0x206a300c0710542 0x5dc2b8872d8422)))) (q (q (q (w 0x8cc0eb84c10b9e 0x4dc1e58e730f9e 0xccc0388e23107e 0x206c08f825283af) (w 0x180420c81770422 0xc5c569892d03ae 0xf2c73987cf0466 0x2f944ac85ed12c6)) (q (w 0x1c4711883f026e 0x5de55387f70666 0x25444b183171be5 0x256438085ed0dc6) (w 0x22d45f280711b7a 0x24b417181770fee 0x5de1e5833315a6 0x332a0ebcd411bd5))) (q (q (w 0x4bc5fc42338112 0x94e55387f7024e 0x2564171c61b14d5 0xccc34085ef12c6) (w 0x27043ca45cf8796 0xe1c108804313aa 0xfcc1fc8df3107e 0x1c438686dd1c1e)) (q (w 0x2a9c3fb8333123a 0xc5c4a88ce309e2 0x24ec278829104a6 0xf2c2e7891d02ee) (w 0x173444e41778666 0x5dc3b842538b92 0xfce59888b482ef 0x5de2db8177135d))))) (q (q (q (q (w 0x17922e7c8ad107d 0x214c09385710e5a 0x29ec6868b3b04aa 0x5dc46782a10672) (w 0xccc55387f700e2 0xfbc569892d123a 0x49c0ae85ce8c03 0x4842fc87551796)) (q (w 0x10c19c84ef0c02 0xa8431883170cae 0x1fdc199891d00e2 0x24b44d78951154e) (w 0x16dc0bb88cf15a6 0x2fda173c5b705ce 0xa722e7c1270262 0x49c5ad836b167e))) (q (q (w 0xe1c5908b071a46 0x2e52300c339150e 0x49c386836b144a 0x1f3a36ecb0707f6) (w 0x1444c9804b16e2 0x95417082d906d6 0x2af46698e850eaa 0x213436e838715ca)) (q (w 0xce434282a10c02 0x186c42d883f062e 0x10c14885ef12b2 0x1fdc40d82110666) (w 0xb9c59889af154e 0x18062db8177119e 0x3a143e78d3710dd 0x2f4c10d8bf306ce)))) (q (q (q (w 0xecc1d186dd1c36 0xce4150887b070e 0x216c41f8229062e 0x26bc2f789590c36) (w 0x2a9c3fb82910b6e 0xccc0bb88cf05ce 0xece59880430c02 0xdac5f789930f9d)) (q (w 0x1d5412a82e105b2 0x2af46698a051d0a 0x180411483b315ca 0x256430d885b107e) (w 0x10c19c89af0bde 0xccc15085b71662 0x5dc4678aa70fee 0x2752021c29105ce))) (q (q (w 0x216c41f81611722 0x17bc4ac8beb0c36 0xa842db887b135e 0x233c55387f70666) (w 0x8a614882e702ee 0x29ec403803708e1 0x15c46f643b38672 0x2b5c078892d1036)) (q (w 0xb9c55387f7116a 0xccc15083b30086 0x39c1738177119e 0x9542f243b38086) (w 0x180655387f70666 0x24b440d85711aad 0x1fdc45a8ad701e2 0x1b7602182e7154e)))))) (q (q (q (q (q (w 0x29ec4d7821b0c01 0x1f3c5f6806b0dba 0x1fdc2db83b309c6 0xb9c0bb88cf154e) (w 0xccc02180e70c62 0xce4686406b8522 0x49c03583f30767 0x39c0bb88cf0542)) (q (w 0x2cea035c3330086 0x233c03583f30d0a 0x1ae02180e702ee 0xd9a173c5ef05cd) (w 0x176c70d8773171e 0xc5c114861b02ce 0x2cec5c382550012 0x29ec57383b3135e))) (q (q (w 0x10d41f986850672 0x39c173895900d6 0x5dc46782910086 0x21ec19982a1154e) (w 0x8743e740438b6e 0x8a638b88a280d7 0x1b0436587651655 0x4dc2c78bcc8523)) (q (w 0x2552199c96305cf 0x398c48e43b38112 0x6da300c9590bb7 0x1b7647581b7828e) (w 0x10c14685f50d0d 0x233a396cad3125a 0x2c8416646dd8dba 0x1a645038ae706f6)))) (q (q (q (w 0x63a1bdc4f5067a 0x11bc3c34699900e 0x38941ab864b1782 0x24b40c6818f080e) (w 0x186c4ac446f95a6 0xf5c3c38b750bde 0xd5c26a864b119e 0x258c5f68e250e7a)) (q (w 0x251c44c8683080e 0x20fc11e87cf0482 0x8b441f8591045a 0x251c569892d0e5a) (w 0x2d8c403481d8482 0x1cb4237851703b6 0x21be40e81931a0a 0x21d63a0864b1735))) (q (q (w 0x64c437883f1896 0x20742378ad3125a 0x6de0db88ce903b 0x213416e8d050ea9) (w 0x20403b875490df 0x22b65c28abc90f3 0x22d60a981490ea9 0x1c344b28387109d)) (q (w 0xd9418b897d12c6 0x24b410083c906ba 0x213e396889915a6 0x17bc246864b1921) (w 0x9f4481c959091b 0x312c41f8127109e 0x1cb444c8ad3125a 0x158c1f0484f836e))))) (q (q (q (q (w 0x10c4a3495589e6 0x64c2778e5692cb 0x240a4c8c11916aa 0x20fc2c8841912f2) (w 0x1d54625893b137e 0x17443a891d116a 0x34140c9886f024e 0x26444b28119031a)) (q (w 0x357c42683b28eab 0x21e21d9c119031e 0xfd43e78387140e 0xdea437c9651252) (w 0xdee7688a070392 0x365c27881c90f29 0x21e412288511276 0xf24437870d06f6))) (q (q (w 0x25942db887b07de 0x20fc1d9875503fe 0xdee08c818f1132 0x239a237c11908dd) (w 0x63a1bdc46f06f6 0x11be08c84ef1cae 0xdec46783390d31 0xdee08c83b308de)) (q (w 0x124c06485ed057d 0xef429d8d23016e 0x20741228b5b1642 0x2ffc42981c90b06) (w 0x24ec6e28ae71916 0xce40a381510586 0x233c36e81b702aa 0x61c4b285b70232)))) (q (q (q (w 0x6ca0dbc75506f6 0x26145c980c90bda 0xef405b853905b6 0x91459085831932) (w 0x352c1a981c90676 0x10b424b80370062 0x2f1c2788153116a 0x25942db81191b2e)) (q (w 0x2de3aa837b030e 0x9f43e7831506b9 0x123440d8959046a 0xf2405b8bd7109e) (w 0x20fc0ff811911ce 0xd643aa837b024e 0x22d205bc899036e 0x207449d8bc716ee))) (q (q (w 0x1cb41bd8119016e 0x2f435782f0816f 0x1c5c35a89291bd2 0x2cbc2e1843d0eca) (w 0x163c0378437062a 0x206c4af891d0ea6 0x14ea05ec7cf11ce 0x10b42f7858303c2)) (q (w 0x25942db80bd0c52 0x49c11581db03fe 0x233c62581870296 0x24ec3968899029a) (w 0x8b41118119029e 0x25ca05ec755016e 0x61e08c87410052 0x61c246869f12b1))))))) (q (q (q (q (q (q (w 0x25940c783b3123a 0x226411688e7017a 0x1d5405b81190e5a 0x6cc72188ce8367) (w 0x75a0d9c0b710f6 0x21ec0c783b31b8e 0x14e42c18bc7017a 0x25942db84f11932)) (q (w 0x1d5405b82230232 0x2de0d9893b1b2e 0xce408a81051d05 0x2de05b8770817b) (w 0xdaa0d9c1531b81 0x1c1c0c141b78672 0x302c3fd41d782fa 0x15342c6858908e6))) (q (q (w 0xafe02e89d883c3 0x78216dc38d1af1 0x9fc178c9c91456 0xc3470e835d0e2a) (w 0x1c5213fc21f026e 0xf2178c13705e2 0x205c664403d826e 0x8a43d2437b89e2)) (q (w 0x9f410785248453 0x1c544e48b2a8767 0x9642a243bd8e1a 0xe642ae8e7e84b3) (w 0x8a46ca442d8432 0xf2c13e8a728453 0x11be2f68686887b 0x170a076c0ed08e5)))) (q (q (q (w 0x12e402944938986 0x121e24388ee80a7 0x125e19e810506a1 0x272292c651123d) (w 0x129c48f409d892a 0xeb61d682c8892b 0xf2c53585f71115 0x2b8c3e0453b8c36)) (q (w 0x15160ff823507f2 0x1f042a6c7190311 0x25408882230176 0x35c1ba838b101a) (w 0x50405180d10006 0x283c31985971566 0x9dc09384850fe6 0x1834526836104f6))) (q (q (w 0x1c4c359897d0e1e 0x1aec35681430fd2 0x302434986a90dd6 0x267c468893511e2) (w 0xf2c18b83f90e1a 0x19f449d40038c16 0x195c16440958c12 0x25449780030147)) (q (w 0x49c068854c8007 0x4444be83610282 0x108403140958fd2 0x17bc4878e6b123e) (w 0x24bc49980950e4a 0x1c740ff86091276 0x23c449a86eb0d76 0x83c30583cb05c6))))) (q (q (q (q (w 0x86440682210f82 0xc10f86570592 0x34e42a64063925e 0x1e943828361024e) (w 0x234403140958222 0x24ec1e580951812 0x20343f481ff0c12 0xb2411087c10432)) (q (w 0x24bc001821f0cae 0x3a141188d328007 0x2560868c9280c7 0x145c19c8b7d1a19) (w 0x2b6a05dc095016e 0x258c5f684d50c36 0x163c658891d0be6 0x10c4a382130672))) (q (q (w 0x32f440d80b70fee 0x3a1401480630f9e 0x256404a83530176 0x2f4c14982ff05ea) (w 0xce444c83dd176a 0x17cc5d1896280c7 0x25642c789c7123a 0x2545f98299077e)) (q (w 0x21ec13a80630dbe 0x10c4a383390b9e 0x358a031c0b70fee 0x31430d87cf09aa) (w 0x251c341840112c6 0x1fdc10983bf0086 0x10c4a3858f1036 0x24740388b6c8177)))) (q (q (q (w 0x12405d89590bde 0x39c04a8bff009e 0x2b9c1fe858f115a 0x1a5c1b3836b057a) (w 0x173c4a3821300c6 0x1fdc44c887b0086 0x32f440d8339016e 0xdc5af4063919e)) (q (w 0x58c63a809506a6 0x25201bc93b0672 0xdc1b58ad51b1e 0xce4031893b09e2) (w 0x145c0a14037919e 0x11f423b801280c7 0x3461e983748177 0x15241df83b910bd))) (q (q (w 0x206c60081d91756 0x1f3c0ff82130956 0x133c41f836f133a 0x1a0c4b189a50b1e) (w 0x5dc4a3813710f6 0x1fdc01b8899123a 0x16444ce41d9816e 0xccc4ac42318412)) (q (w 0x22640ec85ef0be6 0x5dc4a380b70fee 0x5dc4a38143006e 0x2dc44c87f7006e) (w 0x76c0a58e58806f 0xb34529873882ef 0x21a44f7819f033a 0x76604c8177044a)))))) (q (q (q (q (q (w 0x1ce4279837901c9 0x2ac0528c63059a 0x9de43481f5015a 0x318c423837d0599) (w 0x21a405681f10156 0x1ce20f8c09b0132 0x2542149c70b02ba 0xec416482e38ca6)) (q (w 0x355446e43338756 0xa4c46281270666 0x26404b81cb04ee 0xcce04d81bd044a) (w 0xdd62d185a918c5 0xde60af81590e71 0xdd449e83331262 0x89413b81f103f2))) (q (q (w 0x72c04b809b0132 0x16ac63141f1837a 0x212c3f642778b5a 0xa5c066894900ee) (w 0x13d420a8c630962 0x24c4287864709e6 0x21a41ba893d04ee 0x87c6bc42978156)) (q (w 0x318c2188a668667 0x24f452a84db09c6 0xe1c04b809b0666 0x1fb409388dd0396) (w 0x2ac14b81f702ee 0xddc46e88c507ce 0xefc1ed8e1b114e 0x72c0de81cf03e2)))) (q (q (q (w 0x26c04c822510d2 0x30425f41bd812e 0xbf4181805b0183 0x57c00981fb08a6) (w 0x2cb40ea87390342 0x2ac0de8097044a 0x7da0f8c09b04ee 0x9dc0f881bf06f2)) (q (w 0x2ac04b809b044a 0xa5e72a88c483e3 0xcce0bb82930fda 0x15c40df893d03ee) (w 0x38ac18385bc837f 0xbe4066437981b6 0xde449e42f989b6 0x1543f688c505f2))) (q (q (w 0x7a40bb82930092 0x6fc59687390026 0x25c0de82250156 0x3020f4c1a10136) (w 0x12bc06640c1809a 0xc0c17b80c100b6 0x4c0f481fb05fa 0x2cb40ea87390342)) (q (w 0x25c04d8225037e 0x7c449880ab037a 0x1fb41bc88c4837f 0xbd452981d90526) (w 0x2ac04b822505ee 0x2d220ecc93d1262 0x2e2c14b41e98ad2 0x1dc05f804b0fda))))) (q (q (q (q (w 0x2fc0ec80cc817f 0x24f40f889310156 0x318c25884bb06ea 0x26c11281bd03d2) (w 0x28fc66440bf837e 0x231472a87ed02ee 0x2fc39c870b09ea 0x24c40df8375127a)) (q (w 0x2fe04b809b03e2 0x395449881a51935 0x386c0bb88c50fda 0x67c4348ab703ee) (w 0x332427a8738834b 0x1fb40c58a3f00ee 0x386c0f988c51caa 0xccc0fa407790d2))) (q (q (w 0x69413b893100ee 0x67c0ea8571127a 0x26443480bf059a 0x7a463180ad012e) (w 0x1de04d8225037a 0xa6c17385eb1291 0xcc4197894f111e 0x24c449e8409118a)) (q (w 0x2fe3f68385058a 0x25244a782e7111d 0x3342f58331065e 0x231405f804900aa) (w 0x7d40bb82930fda 0x24f4112819f070a 0x49c4bd40bf9262 0x1c2c0ce88c503ea)))) (q (q (q (w 0xc1413a804b0e72 0x2fc1668325019a 0x12ec25884b71262 0x25c2c3837504ee) (w 0x6f40f48c63015a 0x23741ed809b044a 0x2fe434809900ee 0x12402a84b50199)) (q (w 0xc940ce80558e72 0x2fc55b81f903f6 0x2b403b88dd07b6 0x89443481e918c6) (w 0x6f404b809b0132 0x23740de840880ef 0x24f414988c51aaa 0x24c40fa812706ea))) (q (q (w 0x1ce405281f904ee 0x6ec11280970216 0x252205fc09b00ee 0x2bb417389130bde) (w 0xcc4197894f111e 0x23146aa88dd017e 0x49c149893d1262 0x7e40fa837504ee)) (q (w 0x6ec073809b044a 0x1ce405281130fda 0x2fe04b80770216 0x9dc49e80db1261) (w 0x1864484419f86ea 0x318c1b084bf0e0a 0x7dc02b8847024e 0xbdc1668383033e)))))))) (q (q (q (q (q (q (w 0x26c11283070186 0x29408987ed0376 0x25c03b810b0e72 0x23141ed88dd077e) (w 0x26443480bf1c36 0x10c427985ba80af 0x24f426d84e318c6 0x70438187491bae)) (q (w 0x57c02483611262 0x26c11281f7024e 0x29408987ed0376 0x25c03b810b0e72) (w 0x2fc70d88c5077e 0x15e02b809910d2 0x24f4061ce551261 0x231402b837504ee))) (q (q (w 0x2fc1ed8e1b11ba 0x21a403b81130fda 0x335202bc09b0132 0x15c491807781e6) (w 0x2fe04d82771262 0x318a03bc0771261 0x6840ce832500aa 0x8940fc8ab703f6)) (q (w 0xf6c05f80970136 0x2eda02ac8690132 0xe8439c865d0686 0x2ac0528c63059a) (w 0x21a41ed8055015a 0x15604b809b0132 0x68c1a181cf176d 0x318c16687390cba)))) (q (q (q (w 0x21a405680ab014a 0x2fc04b809b0132 0xbe46aa893c833f 0x57c02488c51262) (w 0x49c631873902ba 0x7ec0d0819d059a 0x21a40cf81f9156e 0x25c04d8099044a)) (q (w 0x67e02a88dd017e 0x5dc0af80c30fd9 0x12bc26d805b127a 0xbf417b80c1019a) (w 0x231446e82cd095a 0x1da02dc8691c36 0xb1454080c182be 0x16e4348e1b00b6))) (q (q (w 0x318c0d080c103ed 0x25c04d822500b6 0x15405f80571246 0x1da02ac099033e) (w 0x1ce40ce81f702b2 0x15c491822500aa 0x151a02ac0bf012e 0xe0c1bf80e5039a)) (q (w 0x318c166873909f6 0x2b405580a503d6 0x2fc0cf805503de 0x21a404c809b012e) (w 0x87c54b88fa80ab 0x16e32c892280af 0x1ca203bc0970191 0x54c30240ad8c0a))))) (q (q (q (q (w 0x30619c8dc4817f 0x33d2061c0f30e11 0x194c4b140e580fe 0x6760a2872882ef) (w 0x193c4a7419f81ca 0xd440c2896c8343 0x68e19c8401080e 0x69668681050e51)) (q (w 0x19fc0ddc6831839 0x6fe32c892a837b 0x70608e810b0e51 0x24320e6c6530ee1) (w 0x194c02141cf8cb2 0x766328888883ab 0x194c59841e99132 0x7be03d898a83d7))) (q (q (w 0x1ca20f8c0f31255 0x7ce16e86b70366 0x2d7a0facd050e51 0x13e454141f79a96) (w 0x2ec4394834110ce 0x6ce0aa81b311f2 0x7e60b1815b0e51 0xdb20fdc6530591)) (q (w 0x23ba13bc04b0092 0xa4e0ad8b810b42 0x105214bccbd0591 0xb162878ed110a6) (w 0xbe627a816715a9 0x2d12181c0b70fed 0x1574405432584da 0x37741aa43318aaa)))) (q (q (q (w 0x1c41038ca48667 0x3afc6ff82628687 0xdd603487e684c7 0x20321bcc65311cd) (w 0x222c48f87e901fa 0x235a1bec8d91272 0x3cc497437f8ca2 0xe1632989648707)) (q (w 0x24c21d0c9ab0b7d 0x139c48643b190ae 0xf9e328892287b7 0x2ae2204cced056d) (w 0x285440044158d96 0x2a92229c0e701e2 0x3684343447798ca 0xa94164447d846e))) (q (q (w 0x347445b87950957 0x200432788cf0cfe 0x1d0408b819308fa 0x5240a78413104a) (w 0x230c462800502a6 0x2be445f84f10bde 0x3324083841288fb 0x371c280441389e2)) (q (w 0x13c42f786050826 0x22fc002847d0827 0x1ec66b447d95f2 0x231423e88c1095b) (w 0x2be445f85ef0be2 0x22fc25688c488fb 0x12d60af8604895b 0xb2436384530305)))))) (q (q (q (q (q (w 0x22dc10f814309a2 0x13c45d288cf0cfe 0x233446284ad1182 0x1f742f8887f00e2) (w 0x22fc2f788bd08fa 0x3372229c8c315f2 0x382229c4530cfa 0x44c11c40e18232)) (q (w 0x11f632883748473 0x41437f8bcb075d 0x1bba256c339022a 0x19541ba44b7872e) (w 0x14065ea82c889f7 0x2f2c02684170c5d 0x2ec408387390532 0x1e6c1178e3f057a))) (q (q (w 0x24c451088351362 0x204422980050826 0x24c45108834882f 0x204420b8155029a) (w 0x11f4002823908a6 0x223c34288dd062e 0x17c4229864f0fda 0x11f653e8374882f)) (q (w 0x15c408f88531a19 0x7642a6c3391ace 0x37ec11d890683b3 0xdfc41d871114f2) (w 0xe1c1d18bb5077e 0xd44403825517fe 0x14342833914f6 0x5fa1bfc5ef0a9a)))) (q (q (q (w 0x70c0e583a3120e 0x8ec062417f81ce 0x9545ff8a171bf6 0x1b140bf8abd1802) (w 0x1441d871114f2 0x331a0bfc3bf02de 0x2fcc342817f070e 0x49c0248ccf1156)) (q (w 0x22ac5e5815d009e 0x17bc2a681d906fe 0x194c16483390d0a 0x105c0b785f108a6) (w 0x72e32788dc82ff 0x9cc66941d98d0a 0x2fcc5e5815d16f6 0x86c3ab423b8672))) (q (q (w 0x193c47987c514ea 0xcc52482f9024e 0x201c56a8be717fe 0xe1c5908a7b0f0e) (w 0x8ec1d78ae50242 0xce40b7866109de 0x2042139c3ef0bde 0x1c4c5b082f98c9e)) (q (w 0xd9c13a82a70dc6 0x198453d8b5b04aa 0xa9e18b83ef0672 0xdf45b4865509cd) (w 0xdf61f3816f0c12 0x58429785e9036d 0x3f4404437f8b4e 0xd0e1e8834281fb))))) (q (q (q (w 0x20d21f3c90d105e 0xf9c32a89130686 0x2dec5b54343862e 0xdfc1a1827506ce) (w 0xfbc19c866106fa 0x17bc0ec8273054e 0x114c2f8841702fe 0x2abc07e890c8687)) (q (w 0x3294108840481fb 0x25b41b583bf04ea 0x1c41a1812501b2 0xc5c13982a701fa) (w 0x105c0b785f103b2 0x114c2f7833902fe 0x3f60fd85f1163a 0x3f4092c67d0085))) (q (q (w 0x202c079880c81fb 0x9d45ef897e82ff 0x49c0b3836711e6 0x201c5ff80331492) (w 0x3b1453d8ad516b6 0x48403882111642 0x38439487f515ca 0x13bc472823b1032)) (w 0x1433e86850a9a 0x303c2f7891b0672 0x273912e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4543789623710964566954029707878441),(2,1966243),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,4169428084750654242847),(17,1843363),(22,66800826099900788803485832),(25,118211795525765),(26,41542878107970445532528149560772698246),(27,9298118385985264091260),(30,11843201538727830822919),(33,16913277052),(41,126457260597391),(42,716158662146629732),(43,279803768724151304958333386777),(44,69520835587228885514117270),(45,14227898421),(47,4169428067157327216671),(49,968373432196866073),(52,116560514719828),(53,9297807599672186118169),(59,62870636581019528467644549),(61,1139527817136242775),(66,7859249834636969386117),(73,386605299501656585157741767432309592686596),(74,9298118379386046562428),(78,941346890590560388),(81,1474661),(86,72544072541029182968316036),(90,557121078272726585324201902213),(91,138550613057660),(93,1013428127752880263),(94,7342628399584885547157),(95,1040449725516685447),(96,959367338091905177),(97,712789),(104,1878034033922203674),(105,210014103363639),(106,1040432131183337631),(109,3579060199205053530137),(110,8338914727846705537171),(112,8301994199407006072985),(114,905311496703254663),(118,381133865048022566926482104952647709884441),(121,16979255381),(123,31133418816193965720936477),(126,1080990919262347318),(127,279803768023152502811975254024),(128,4169428083101386858537),(146,1843324),(148,10330559504839942021139),(149,239478005799084820490659234402112782990398207102738438),(156,123625283051928447866822660),(158,194073936511063),(159,30409701043905567223545636138074185748),(160,767606847874518221258622173202),(161,815204864639705113),(180,7895918079571503816727),(184,9335092931777203462169),(187,138554572144693),(191,1139528367697264668),(195,959366236701008005),(205,7181353014),(206,8855153311844110745732),(207,72542965488658743544701060),(208,16107151472),(209,869295345544470681),(210,72542227699965536257491076),(213,279796514173050877211459133460),(214,995397782834733202),(216,7859128224801036189853),(217,8855405539813670256793),(219,100617462005910),(221,16913014896),(222,1581168),(223,131955623329845),(224,1080981019094589574),(229,12885925952),(230,16913170485),(231,116561654906933),(234,16913276981),(235,1012719580152844817852717539348),(236,15100518464),(240,8276094665860639745236720230613024),(241,864796144030720151),(243,512564606734553706001419346056),(244,138552693555240),(245,2064437),(246,6973162027926541434902),(247,7859213787691498528840),(248,1139542661348065367),(249,8855405539813536039065),(250,8855157815443536887940),(251,7933059321781978038406),(252,1080982120351064196),(253,1474685),(254,815239503753126021),(258,864777999537676313),(262,711654512695975969),(276,3579060199205053472785),(280,240186664709748228623375212566),(281,7416311779893550694533),(284,1013427025019642009),(285,623991602350288385937352392839),(291,210021687107687),(292,31133418915280303409061913),(293,20871757886),(294,117110136397977),(295,4169428084750654185503),(296,108210888628097959395442760),(297,1013428127953862817),(300,309514328670750137589407219717),(301,959377231817392261),(304,279803767727882993844539785224),(305,122113314174702018944639008),(306,1013428127954018461),(307,8194373286364155847656212084916256),(311,98967590600869),(312,94569275629700),(313,72544072586066830724235376),(315,104465886683271),(319,170159960956085298319662338306328173600793),(322,10846928735012546469894),(323,479170744036687511012234322928332928524317),(326,8265100717857529208985),(328,154487893909536),(329,68010010372119423368839315),(331,959372835784204340),(333,819750800968704134),(334,1035923583082487942),(335,1035927981128999046),(337,16913006656),(338,436884901539864605),(340,10920981420936351916049),(346,57733181517058012800630920),(347,122113314206249757130006560),(349,307041168527758110209454997532),(351,12101681167631332745284),(352,14362320982),(353,103366241173637),(354,66498779207022258014027910),(355,423386198091161625),(356,1474612),(357,508963389050642505),(358,102266259734690),(360,96725429056282854917668884),(363,13577312605485356417069),(365,37781330218942360132517910),(366,905323041642455173),(367,508963387104223273),(369,16912252981),(370,34156213111183592139259935),(371,34155954870289454655152153),(373,7748786737421893099561968374104124),(376,3579439764325121099514802445084853701166964742),(377,8855396509522657943664),(380,10470006812),(381,84631559696593965801480200),(385,138550612819992),(388,122060220833990),(389,819741999438700567),(392,262474118335261271873208705030),(399,152458630924802334858062705820768063848457),(400,272376128562311576242564104223),(402,846776247359053957),(403,72846082454832482526281868),(404,15053034108739421585474),(405,6383334645262242160775),(406,14647012062339038109700),(408,954848891298914397),(409,3925099952609621029030692009547774545323360284),(410,1080969475564830864),(411,1080987069898621072),(419,1072075721021279122924192833544),(423,7932757550916841644097),(426,2515281262251981731506388558430236),(429,2292152473992968654439164059787272),(430,19647332212727234408218646),(431,1396172513494884393),(439,34155733495824480477560849),(442,116560514154520),(444,138551350526005),(445,8191322759758337032324),(449,1139533865389129813),(450,16912220213),(461,11363433064927097757716),(462,990909030104211613),(464,4058720597063177322528),(465,851279847053607069),(466,1139514621721690274),(467,1139514621251829917),(470,139101174472756),(471,80273342496881),(472,963857188387299353),(473,255044966942238445339484086294),(476,23690199102),(477,864795044384989340),(478,176478126465056),(481,725163659088871452),(486,29319919473864323226796049),(492,869299743725289634),(493,954873084446957652),(496,990909030104211609),(500,105565935550622),(502,1035946125889290377),(504,14094280846850437333102),(505,16912908412),(507,96718234826097955610812433),(510,869299743725363377),(513,15436062822),(516,53171412006154455839760145351451254816),(517,548888),(520,887298196832829572),(521,69823399142052321287127094),(522,1950141653927010324),(529,9334867748498441519252),(530,67708074105658291420119173),(532,17613609744135224044321812649938690054),(534,4612122911576070422557),(536,112163609419908),(537,116561924366468),(539,3579060206902842753046),(540,1612350795918467145),(542,463922443028193321),(545,463918594066161671),(546,210560839245846),(547,29319845686869884097708052),(548,8191322758108935544991),(550,1040453574143320214),(553,131956898971702),(556,1724939137335353417),(557,1035941177416278150),(558,26125523834744543262775689672621798926481331822614),(561,29319919527907518755242016),(562,24181209932196912868540424),(564,38219666111918883185151430578186289254),(567,138553969082560),(569,15053020595190753755202),(571,65969876568185734030741041998471602201),(573,132505513459798),(574,116560514711576),(575,9298167940976609992911),(576,31132238179530654026563592),(577,14647043593583743614985),(578,279807395833728110513388732462),(579,8043748803320638677191),(581,1477231810236194886),(582,8523355128291520618628),(585,12986944728737727979552),(586,14363033686),(587,103366240968851),(589,824256598612541575),(593,13209454080476232409120),(594,1491011),(595,14362001493),(597,810701263602966557),(598,69822218406311467728904278),(602,1040449725516734599),(603,123617277219031559224901678),(610,231451358846998),(613,11806425149669824995345),(616,1052283189273656539128162230280),(617,13577312605486161862673),(619,594245072100710509292062048272),(620,8043721778971679006760),(622,1860048775423991895),(627,954863732155646025),(629,8855446084306689687696),(630,123160269340830),(631,117111411613843),(637,116560514293784),(638,76471310414191377426645016),(640,7084373975405857783860),(641,29319919527915765965029384),(649,66498963818600725992767636),(652,7674732831760427630725),(653,10330361346456203501573),(654,711647910324084761),(655,1012738319093439244299231444996),(657,11806208975237504294929),(658,117661972275286),(664,120410952949913),(667,1878052727834763290),(669,64684947449463680600121399),(670,170981642264670),(672,8265109732204750291094),(673,106389641527148872808505361),(674,291308459982455647738063773732161980973104),(681,12986944723789791436832),(687,1585320400517324825),(693,3992312526887182991684210138175631144860008480),(701,4169428067158266970153),(702,7859249834636969312389),(704,1135030266232471708),(705,1135030266232430748),(706,15033172021),(720,123709756727446),(722,123160269267102),(727,4169428067158266970160),(728,123314344747336099095494722),(730,14942159953224739758086),(734,7010555477762455486575),(744,1884387),(745,702640713217089569),(746,123704857116804),(749,76169705891859604941054039),(751,140212453967637467543171887135978464477209),(752,4058720589364112654367),(754,14508622630536774728990728),(767,138553900974133),(768,76170813038783647179350103),(769,210013633912911),(770,1040449725516660871),(771,61151627840759840220177419432091844640),(776,116561118273600),(777,37480722248663321169739820),(778,138554573168812),(779,131957301805228),(783,1612350795918270511),(788,990909029500002437),(789,6641530511650326749316),(790,131957436235982),(794,16913186902),(796,10330469431197724491796),(800,51681207705622),(804,8215069157966257656968425051930630),(815,4169428083101185531926),(818,495452588222111785),(823,130568157919433757775233056),(824,8302003224201131188381),(826,9335070436322948079797),(828,4169428083101185531945),(836,8032705744873831707113114852130845),(837,436899745081057309),(838,1769950938648330244),(839,131955623329893),(840,7121289989798958989471),(842,1823994134176776196),(845,3416405),(846,3800421130838347137049),(847,31133418915280305019871273),(848,34156139261156903927382064),(849,227055460081734),(850,3318025),(851,3350793),(853,3318029),(856,3350799),(859,968373436425642131),(860,1139527817807437981),(862,14228717640),(863,3350807),(866,3449113),(868,3514649),(869,3547417),(870,3547421),(871,117660697198678),(872,3547423),(873,7896021699202881994838),(875,8117414155484079988869),(877,3350823),(880,14362001461),(881,3481897),(882,59485184138905808337738996160338968620),(883,3547433),(884,1783483730447679532),(885,14499618272979467206722),(886,1819512527466643500),(887,1842030525603495980),(890,30527775260712291088408584),(893,3547445),(894,118209782268051),(895,824242854582845526),(898,3547447),(907,3547457),(908,7895895594564756512854),(909,1013428127752904905),(911,3318087),(912,3318109),(913,2535563672459985595237813312790574),(915,4169450589554852831249),(916,131951194325124),(917,3514697),(919,14942340130748496445506),(920,7895967656007152246870),(921,14610298737421724516418),(922,17614238568165740544017971682778382365),(923,756685010740740136),(924,80273342496868),(925,1071983719068778662),(926,103366375415956),(927,31133418946813199529811985),(929,3449161),(930,3449175),(931,6715326495144419672197),(934,7895918115861831000198),(935,864771401797632064),(936,810733705035423879),(944,3468379716618840866835),(945,963850593599782998),(947,309519165960660268822827343897),(948,2064596),(949,11806353092076257116189),(950,3449191),(951,3481959),(952,16913170556),(954,163281839251494),(955,13577312605488041173069),(956,1724914395572043808),(957,139102583947364),(959,72544035579977141976752192),(962,3481969),(963,959382182773956756),(966,684627416702812184),(967,1139534415078768788),(968,1008886589873487968),(969,532377691032703401500380233736),(970,7859258841285797519508),(971,657604719426961424),(972,3137905),(982,2398355975300804935697),(983,53331683188767),(985,34155954870292204642353184),(989,4422080338314117699579800034803847),(997,279803768797938281253037219872),(1002,815244452025278597),(1005,60477502054422),(1008,815235655193903188),(1009,1134992872366907445),(1017,210014103412795),(1023,34156213111191840087326761),(1026,1000289707808124493122297569312),(1027,815249400364433545),(1035,8191322759755786788996),(1041,8265145757703167262852),(1045,711649014467035166),(1053,11806425149670295044137),(1056,968374537145360519),(1058,15089828501747556081668),(1060,7859218305040390627481),(1061,3800466176181140906009),(1062,959377233696587923),(1064,1860034479222349855),(1065,120960574595205),(1066,3800421132488285806614),(1068,7637744768020833730696),(1069,4169459592354249039897),(1070,10920981434130827100196),(1071,12987016787981905879113),(1073,8265109703064537825376),(1077,118210788794515),(1078,120410952949910),(1080,279807697917532493240246542368),(1081,11806479219254303899693),(1083,1040432131183157383),(1086,66196547657539709675143308),(1090,210560637919254),(1098,1657386792661942317),(1101,8032705744873831626048321559461917),(1102,999920077985456290),(1103,12986944720490987782175),(1104,7859069664260307075112),(1105,11806353092075787198481),(1106,4169428083101722484767),(1107,105016045478050),(1108,61150491971345420812094130642745630728),(1109,1080963426908545158),(1111,1139528367697362984),(1112,227056735281246),(1113,1080969473349263401),(1116,64987400661665223802036359),(1117,732933046185684404675587416102),(1125,1860039978256883737),(1129,495452590369857609),(1137,1819512527936544812),(1141,824258248953725061),(1143,8043748802220925706402),(1147,1445681871416770596),(1149,106389641527147772022104089),(1151,3800421132487614603286),(1152,7416406367030597566612),(1157,53198639737299335484866695),(1164,12987016787982040137801),(1179,227055661408278),(1185,529896674200279170007562338438),(1190,10330415394599735599109),(1194,1013430326977274009),(1198,8117436686677363105945),(1200,1139511323186667673),(1202,16912449632),(1203,13577312605487772336145),(1204,824258248483979412),(1205,2892057),(1206,104465887043734),(1207,210013029589023),(1208,28412966809682178847457288),(1209,116010624778388),(1210,3383639),(1211,2810185),(1214,3383607),(1215,14508622639543973983731720),(1216,16913072200),(1217,2287643980713353723924),(1218,8486502191235465855176),(1219,3416445),(1220,3121505),(1222,8264852992934283845665),(1223,210014305050686),(1226,1265559328744988697),(1227,28412966733120985450618902),(1228,28412966823192977729568785),(1229,756683909819277361),(1230,240188780329932554224498057238),(1231,3383679),(1232,7822108621017824526366),(1233,1261025489527685125),(1234,5838921759),(1235,1013428127551529110),(1236,959382182841196677),(1238,16979329088),(1239,8322285632),(1240,1013410532143865992),(1241,279805582186631672750512930848),(1242,18135842865286575351300104),(1243,3579091739247999762464),(1244,495449291633688608),(1245,4169428084752600662048),(1246,1080956279209861169),(1247,117111143178387),(1248,64987621932496274090868764),(1249,423374103261970464),(1250,1855536379099480096),(1251,3800452665382795526166),(1252,3514721),(1253,292766964819165206),(1254,1445708813008764960),(1255,279804976653788186213557207060),(1256,14130642861308592652320),(1257,86441664383096057816621070),(1259,138552827101237),(1260,12101573072442572177416),(1261,1013427028241260745),(1262,864777996249784384),(1263,11363487112520941248532),(1264,995412629462950021),(1265,1720437186371239983),(1266,1855518784765689888),(1267,391848904930623519),(1268,76472491149954224238117023),(1269,1040455223410835663),(1270,292764215570382880),(1272,11806208974137992618001),(1273,1441187618577842208),(1274,16913170532),(1275,72541157451000251958239256),(1276,176479200403518),(1277,50476822428524015631474729),(1278,138551887462453),(1279,8855126288044705611828),(1280,262470492037476332793191841836),(1281,824256599686299783),(1282,103366241001619),(1283,117110606307475),(1284,4058747618660606066710),(1285,7933005284632488460420),(1286,120960709206164),(1288,29319919527915764756774943),(1289,1720437186975481918),(1290,1139527817807241364),(1291,105015844151461),(1292,3416373),(1293,968389382095757447),(1294,16979361888),(1295,4058707070319363227680),(1297,725166961448943632),(1298,3383655),(1299,116010759012502),(1300,4169428067158266871840),(1301,8296300305348318085153005750108166),(1302,8265100695865148883040),(1303,869294244422164616),(1304,968358042658701342),(1305,689133764974657566),(1306,1896106156053831718),(1307,292766964819214368),(1308,13422362677),(1309,13422796872),(1310,11806353092076122857501),(1312,87971199090697),(1313,959366236432547864),(1314,10201571352),(1315,138548666081304),(1317,210021686714423),(1319,4169428084752466501664),(1320,59847953106111429574983815),(1323,176475978784806),(1324,16107044917),(1325,51083240913905368058355783),(1326,10200981528),(1327,29319919473846178935898120),(1328,711652310518341665),(1329,117661972078678),(1330,188573828309086),(1332,1441205211434975263),(1334,29319845686892427106058248),(1335,29319919473868721944264712),(1336,16979329077),(1339,819747495520755752),(1340,3449129),(1341,100617461989524),(1342,10201243672),(1343,99517748191253),(1344,549703412597448901392638066830),(1346,1035946125218201747),(1348,10920927384338698674214),(1349,16913170625),(1350,1139511323186667653),(1351,307042076661112988414421516332),(1352,626461136084909589234153734276),(1353,116558433525784),(1354,12987016787982039982112),(1356,29319919527907518889558048),(1357,116011094679700),(1358,12987016787981905764384),(1359,1040432131183206535),(1360,9335047913926496157736),(1361,62870046294216368882516103),(1362,8052809885368284702762095335383058),(1364,4169459609949992132625),(1365,810731502521982997),(1366,1787965337157812228),(1368,10330613552982870114321),(1369,117658348167263),(1370,99135717629532080812924953),(1373,1396151622303997977),(1374,103366375415972),(1375,279803768023161519357078741012),(1376,7121204408210355814535),(1377,29319845686892426971840520),(1378,12101573072442572193860),(1379,869298644079460514),(1380,118211593625671),(1381,479136350120297425260026517543042636890116),(1382,34156213174251582665654304),(1383,1589814653826416708),(1384,279804977834523939713378205728),(1385,16912449621),(1386,100617461874836),(1388,12885598272),(1389,34156213124710336557350944),(1390,13208364209364596613161),(1391,1932088225506574404),(1392,139102516387987),(1394,103366375415941),(1395,99517749108884),(1396,1474645),(1397,864776896871931929),(1399,1481701871268823048),(1400,900799097895395409),(1401,15680241428790008881193),(1402,7859213798691984056468),(1403,756683907134595081),(1405,8855419053362740609158),(1406,202326246514736),(1407,3579091739247999451158),(1408,10330424401798990340103),(1409,8264843959344669630517),(1410,2629913),(1412,19647332181193240051105812),(1413,4169387534761150717984),(1414,72543150154257864512987270),(1415,6715317457704702353462),(1416,15033860192),(1417,10330505473189352775685),(1418,106389641590200916993515552),(1419,12214255669),(1420,12885426229),(1421,495449289687171103),(1422,11275313192),(1423,15200680120022714261529),(1424,1135012671898640540),(1425,10330505466592283009046),(1426,123709353566309),(1427,14228103252),(1428,138552692867125),(1432,16912449589),(1433,238047958655001),(1434,53330676514847),(1435,963862685744357416),(1436,4612122917624860950560),(1437,864791745917010068),(1438,5903647235698736742416),(1439,954848893111279751),(1440,14227767349),(1441,4868332964281059952614886513688712),(1442,846776246755074181),(1443,116561117970485),(1445,716156463458951304),(1446,4169428079252424957983),(1447,122060220833942),(1448,8043739798320541401236),(1449,255041944922882352690147565590),(1451,96718234826099057001496593),(1452,7896021707445729148953),(1454,981897982156275909),(1455,118211795779732),(1457,7896021713497137275014),(1458,855784546461016217),(1459,22064667280066536146149396),(1463,210014305050718),(1465,4169428083101386858534),(1466,4169459608299785142320),(1467,887315241612025989),(1468,3137895),(1469,105565935476894),(1470,963857191877664901),(1471,116561655029832),(1473,900799093062967305),(1476,4058576463180920496153),(1478,120960574529683),(1481,122060220711091),(1483,4612194981816907989030),(1484,91819959591047),(1485,815249399827603589),(1486,210012559826975),(1487,196820165517382),(1488,1657386792527913008),(1489,508963389050437670),(1490,12214837302),(1491,116561722343508),(1492,197369719693367),(1493,58337681405932862709162129),(1494,8523364151434700800150),(1495,131956832010281),(1496,87971199107205),(1497,1139510222534189209),(1498,1040435979809603759),(1500,47833118138390),(1501,103366240837765),(1502,1080990368634101844),(1503,8855401035659521876039),(1505,124807187701924),(1506,176477925023799),(1507,968391031027835033),(1508,1013430327111630998),(1509,1040432131183132807),(1511,864796144500588702),(1512,2150116177182228783602249391816713),(1513,100617462079638),(1514,7084373982553354518678),(1515,963870386419851397),(1516,279805582186631672750512873504),(1517,279805581928377254618262143007),(1518,80273342496821),(1519,1080943079768596521),(1520,1013431422462099592),(1521,3210026235789811384351),(1522,3800421132487614603289),(1523,8855301943827497287845),(1524,12282257558),(1525,8302003207706644906119),(1527,6494006103054195196039),(1528,7932964725840985636894),(1529,104465887043719),(1530,76473413563718547853205568),(1533,824246703410585748),(1534,9298194926832661831741),(1535,11275640973),(1536,103366643851432),(1538,1612350795918270505),(1539,138554572144741),(1540,210013231210558),(1541,123314603042287727034376258),(1542,1139540462862303411),(1545,138003139313814),(1547,11806208965891655467037),(1548,11806425149670160670752),(1552,968373436358566035),(1553,1335320),(1554,13614134027244725207072),(1558,421967749342159459622661945971799740268548),(1559,959367338091905157),(1560,702645111263600673),(1561,14228660325),(1562,1396149973036507155),(1563,968391031363379333),(1564,869295345343127702),(1565,968380035039117471),(1566,968380035039142047),(1567,1585320401255530525),(1568,1585320401255964704),(1569,968389382498754719),(1570,97318054699140),(1572,1139527817807634633),(1574,990909030104211589),(1575,1612345296145539113),(1576,1720435537305067551),(1577,7674638256168252850309),(1579,981897982156210240),(1581,1134987379439861861),(1582,5829680090681671606345),(1583,8855396506223854534768),(1584,15033172053),(1585,119860593524836),(1586,1540282755445891091),(1588,3579091739247529934880),(1590,76472417308913291784069273),(1592,968387732626989206),(1593,25635987503),(1595,29319919505384022590332953),(1596,1010193228122421061514877747227),(1597,25636462686),(1599,990910129817288852),(1603,508963389050380329),(1604,1589827299619561545),(1605,108312969494662),(1614,999917328266616967),(1615,1265568126448885833),(1617,29319919473868721810046984),(1618,19647332181198188725927944),(1620,968389382095954055),(1621,34156213124710336087703600),(1622,3468280653921994932253),(1625,227053312335894),(1627,16913317990),(1628,24181209923189713613799432),(1630,959372835784401053),(1631,108207052178234428816678950),(1632,8523395679379461947524),(1633,116561655144520),(1634,15435874357),(1636,959382182773817476),(1638,1080973868241920017),(1639,14228652096),(1640,855784545655709831),(1641,846777347407708328),(1644,9297861653862831333392),(1645,116560447184950),(1646,16912924726),(1647,13577312604387119996969),(1648,968382783818088601),(1649,227053513662486),(1650,262472608284849956900842233900),(1651,154485746229270),(1652,8276094662233603991441753449431069),(1653,2941239),(1654,14942340134597927993410),(1655,69521167673658758919274630),(1656,279807697917532493240246599712),(1657,3579060181061098192916),(1659,87421443252359),(1660,14093821435703349223455),(1661,279805582297433744278649307167),(1662,34156213124709237045723168),(1663,968361891083722887),(1664,8153897781426361991190),(1665,108313439436965),(1666,87971199090823),(1667,8264857501485405077600),(1668,968361891486441620),(1669,292766964819296278),(1670,815249400364433540),(1672,12986944724889504325663),(1673,824256600089026713),(1674,5903665252851260727429),(1675,52896666541324006669254792),(1676,138553499132096),(1677,118211795796118),(1679,7859128219301800099880),(1683,13577312601638340927529),(1684,1441187618913247257),(1685,1724940787072729168),(1686,120960574963781),(1687,120960709206212),(1692,139100368904339),(1694,968391031162069127),(1697,4612122917624860639254),(1698,436899747228549142),(1700,120960574963845),(1701,887312492832915590),(1702,84628017354219986402648089),(1703,1396163716931960863),(1704,11806208971389683367967),(1705,12544222866020157857817),(1706,436896996973273110),(1707,990909029500035205),(1708,11806353092075787296797),(1709,999917328669024391),(1710,869282149525799060),(1712,1720437186975457367),(1713,4058720597062372016160),(1714,87971199090711),(1715,959367338091905181),(1716,66497856775238581711192197),(1717,118211594543254),(1718,29319919527907518419558425),(1719,1139528917520588948),(1720,1139528917520195732),(1721,117112082899092),(1722,2064451),(1724,2398355985748178763798),(1726,508967237945376838),(1727,62129319952454),(1728,711647912471830561),(1729,981897982155882520),(1730,122060220809351),(1731,1396163717603188761),(1732,999917328669073543),(1733,11806353092075787255839),(1734,122060220833927),(1735,118211594215559),(1736,116011228913814),(1737,188022998622275),(1738,1720428389808480311),(1739,990910129817165977),(1740,238048629940246),(1741,1139528917520589001),(1742,12987016787982039588881),(1743,1139527817807241369),(1744,1139528917520195737),(1745,11806479192865823236121),(1746,1013428127148531847),(1747,64381498707634834069553192),(1748,968373436022988947),(1751,900782054793936963),(1753,13577312605486631624745),(1754,1008928926910234782),(1755,210014103412791),(1757,170434436251703),(1759,100616455241875),(1763,108312164221061),(1764,968374535467376775),(1768,792726454291046533),(1770,10330469432297236119560),(1773,237502095745086),(1774,1585320401457225760),(1777,13577312605487772540976),(1779,1139532216055480348),(1782,8117526773515532419205),(1783,589329282504743889796995547270),(1785,10920927384338698674184),(1786,959370086870941849),(1787,87971199082632),(1788,227056735281214),(1790,981897982156013608),(1791,14905446628856040955950),(1792,6198808639032118452264),(1793,3579060199205053530143),(1794,905324141086974097),(1795,7859137233649155645572),(1796,725163654659670032),(1797,120960709206149),(1798,1139534415213011077),(1800,999917327058518166),(1802,15089914069593136472110),(1803,1860043277261791305),(1804,65894242622850078675615876),(1805,860288145685758111),(1806,11806353092076257017881),(1808,999917328065093785),(1810,959370086871089305),(1811,4169428084752600604704),(1812,4169428084752130842656),(1813,4058720593213074628633),(1816,1612350795918532681),(1817,4169428084751660736537),(1818,6678405983748827086872),(1821,8264965591174996852832),(1823,1013410532143866004),(1825,7859137233648753041561),(1827,122113314206249757130063904),(1828,14905446628856040898589),(1829,71939277558301698171330695),(1830,105013494661207),(1831,7822243731756700311687),(1832,235303072489566),(1833,8322318400),(1834,436896996973273113),(1837,6678505071188846551193),(1838,3023169),(1839,15200626083972602404881),(1841,508963389251969097),(1842,11342110805),(1844,1616854395545722935),(1845,139102516584605),(1846,1013431426018943123),(1850,1000352269977598010409147957277),(1851,8265145769249046364316),(1852,119687825583426245176467500),(1853,83018966900767),(1856,60480052248614),(1857,7342628397935618048132),(1859,34154847921514998585786385),(1860,1616854395545960510),(1861,11806425167262682431505),(1862,4169401061503622692881),(1863,14093821435703147896863),(1864,279805582186631672750512799761),(1865,114912388489348),(1866,53198602834803988945272968),(1867,15680241429890661425200),(1868,59848063818106017361830023),(1869,72544035363752132389445656),(1870,2292187139941215097370564656316460),(1871,1008906378532282399),(1874,8264843959344669401113),(1875,824246703410585736),(1877,10330568516987066195975),(1878,240188780329932567419241570324),(1879,8486204919017993150497),(1880,62129588387888),(1882,14093821435702678134815),(1883,10469416988),(1884,3468379739159299039239),(1885,12987016787980898795549),(1886,12986944719391476154397),(1887,1441187618040913952),(1888,7379517332449589927959),(1890,8855301950424768430248),(1891,435580207154399965940830382033066233430045),(1893,15089733919008555704326),(1894,194071386447966),(1895,9334863232799689334808),(1896,120960574726291),(1897,3800322046148986871840),(1899,2150098845719558013830939430526982),(1902,12618036868861837647879),(1903,3568500366793346693032449944603238202729480198),(1905,31133308234798268361678855),(1907,2150158270771006118245676999884844),(1908,495231025639410751768709570585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b945028a9f0e51 0xce400280d50746 0x253c139868e81ab 0x3f622985f101fa) (w 0x1ec23781a30325 0x24e440385ef00d2 0x69408a8ad502aa 0x19543fa833910ee)) (q (w 0xf745da41a3929e 0x225c0a1894484e7 0x17bc03d41a38346 0x301c079892b054f) (w 0x2b20d1c94f0346 0x55420940ad83f2 0x2b21a1c453000a 0xdf62bc8ae11a92))) (q (q (w 0x7e405683411759 0x253c0d180a286ff 0x68e07e84530be2 0x22221bec4f106f9) (w 0xf9e44783dd8caa 0x134433787131c39 0x87c2678071068e 0x2b242324405862e)) (q (w 0x1c43c98127133a 0x226220bc4cf0827 0x153644784658c9e 0x58416482a51041) (w 0x2a843358d6b157a 0x1ff41bf80331a92 0x19fc278837d1102 0x1556447854d07ba)))) (q (q (q (w 0xdb432585e90a59 0x114c2f885548b47 0x21ac2f486fc8aab 0xebc14c8a268b53) (w 0x22a456c40ad815a 0x1d943af86e70f0a 0xe4578805d0b82 0x15fc0e38235021e)) (q (w 0x9bc30b866d0a92 0x2f5434385a506ee 0xda420083eb16f6 0x179c32584f70b0e) (w 0x17a42968c130a5e 0x7fc6e385ef052a 0x71e2d480ad1762 0x1745378b3511a9))) (q (q (w 0x70c11a803915e2 0x19b41c383bb038a 0x2dec29c826f0c2e 0xfac34385a50b66) (w 0x10d422885870802 0xdb47088645067e 0x71c0db836b19c2 0x2b45d88dc703fe)) (q (w 0x17c41a183750b52 0x76c0d180fd08a6 0x29a201cc5550bde 0x70e1078597139a) (w 0x2d3c6b5842506fd 0xe423e81c589e2 0xe60ed80fd08a6 0x1f420e3ca4314f5))))) (q (q (q (q (w 0xdf40e387df0956 0x1fdc27d80330cfe 0x58c0fc87ed148a 0xe6229803902aa) (w 0x2cec5e58a4309f5 0x1fb43e98161187a 0x12b44b441c78672 0x145c00281c702aa)) (q (w 0x1be0378e08838f 0xb241a1865906e9 0x114c0d18039038e 0x1fb40e380a284df) (w 0xe413784530346 0x30ec1ef85a28073 0x13e41bf41c782c2 0x71454540ad815a))) (q (q (w 0x3f422981c70cfe 0x1e2c1d38606838f 0x1b9c405875f052a 0x13440e68643144e) (w 0xb242098df30dea 0x50c18b84cf00e2 0x8240e288d7121a 0x17bc28b800503b6)) (q (w 0x7160e2882e84df 0xb2436384050305 0x235c0a1821f09a2 0x2bac3c9429580e2) (w 0x1c414a84f106fa 0x3214ac517099e 0x13c46a48d6b0aea 0x17bc0568295121a)))) (q (q (q (w 0xa560a182c8815b 0x71443680ad0d0d 0x13c420b40ad84de 0x23744918913043e) (w 0x4fa056c5ef015a 0x133c55584130c96 0x23744898143043e 0x28a09fc16f0a2e)) (q (w 0x2b409f81c58286 0x145c0d180fd08a6 0x71c2aa85ef0072 0x87c18b85e4815b) (w 0x13c4209413f80e2 0x2fc446b8209038f 0x133c093825f027e 0xd0e0198c2e84df))) (q (q (w 0xdf41bbc2a51011 0x2354486882d13fa 0x248c10f81c686fb 0xdf4267826f11ba) (w 0xe40d180630592 0x17bc22980ad02c2 0x11418840638aaa 0x2afc584897f04ae)) (q (w 0x20d410f8317027e 0x3e4038865711ba 0x4fe0e2891281f3 0x18c09f80f90529) (w 0x145c0cd81a30bae 0x2b40b081270072 0x18e2aa85ef08a6 0xce45728273158d)))))) (q (q (q (q (q (w 0x8242cb899c81f3 0x195c4898835099e 0xe42f78161024e 0x3e416481a30aaa) (w 0x114c05681f900c6 0x4c41184039800a 0x5bc0b882e280c7 0x195c01c8931068a)) (q (w 0x3cc03d8374815b 0x4fe1ef8cd08263 0x195c498813105c5 0xe422985f1015a) (w 0x1ec23240ad8bde 0x4c6445888f0bde 0x4c40e2c8af03d1 0x2fcc7268bca8263))) (q (q (w 0x343408683af0b1e 0x1f2a0e3c33901f2 0x163c2678ead14fe 0x140e382a31302) (w 0x7a62f7807b0672 0x71c3af8af30fbd 0x133c304858f0b86 0x7a43f287ed0606)) (q (w 0x71e2f7807b000a 0x21dc0d280f908dd 0x8320d2c339000a 0x1240278691018a) (w 0xebc5ff82d91796 0x2b1c0868cd3157a 0x3e41398cbd1a1a 0xeba0f4c1ff0672)))) (q (q (q (w 0x343408f810d0476 0x30c43ef420d8672 0x2cec0b380d515d6 0x83400480070242) (w 0x1ec0d281c703d2 0x3562f78131000a 0x83c3f48e431061 0x6960f488d90286)) (q (w 0x3894237866b0589 0x1fa425688770182 0x157a0e3c3390286 0x49c418817b12d6) (w 0xebc14c8bcb027e 0x1fa4073810d00e2 0x71c07c8e071a1a 0x35448784cf034a))) (q (q (w 0x4c419c80050bde 0x3e606184e681ab 0x2dfa098c651164d 0x35424a80f90bde) (w 0x133c21640d58592 0x23744898811062e 0x4fe2ae876681f3 0x35207cc64f01f1)) (q (w 0x114c2f88039015a 0x24f201cc1a301fa 0xa9c49040ad8c9e 0x24bc056894701e6) (w 0x13c41a1837e81ab 0x68e630892082f7 0x114c58880d502f6 0xe601c80fd0be2))))) (q (q (q (q (w 0x247a06ac64f12c9 0x17b401c40fd87b6 0x5ee4f08d488073 0x6962b189eb16a1) (w 0x18e20e3cb770591 0x5ec66441e9826e 0x1bbc1e3827e82f7 0x87c1ac84a503c2)) (q (w 0x198c16a83fa83c3 0x1b0c36489870e2a 0x262475e420d872e 0x120c399860f0cc6) (w 0x1574074820d0302 0x8361cb82b9043e 0xbc44e483c103c1 0xd642528715007a))) (q (q (w 0xf0416d403d843e 0x21443ac8d1083c3 0x8ee0ce818c8463 0xeba137c31b0799) (w 0x9ce6b88ae1023a 0x49c4cf8a4b169d 0x49c222867684ff 0xf2c294852d0b0e)) (q (w 0xae64cf8db68533 0x1ca2162ca450fed 0xe0c49042d582a6 0xb1633e82c485b3) (w 0x1faa16dca7d0fcd 0x182439342e3858a 0x20ba178c8e50f6e 0x2482188c0f300f6)))) (q (q (q (w 0xb221a1c07b01e6 0x19ac3ca437d8586 0xdfe6cb84f10232 0xdfc1c1c6551241) (w 0xb242f78343125e 0x2b44b2893d0cae 0x16a1bfc2e30be2 0x19f41c2405b8cae)) (q (w 0x33fc394439786fe 0xb5616a8cc0874f 0x64c5ef81ed1775 0x52c394811503fa) (w 0x4c20f6c127028a 0x25941cb82c901c2 0x308c171837f0cfa 0x80c50840e18be2))) (q (q (w 0x1042171c587104e 0x34bc6a48107017e 0x23621bfc4f1141a 0x17c4611837f054e) (w 0xac012849c854f 0x62c3348337001a 0x43c6b48d1508a2 0x333a012c2d50a5e)) (q (w 0xb22153c8e7054e 0x53c17141f783ee 0x13c42288d6b0a52 0x15d403d8c5711b2) (w 0xe456c88d70ace 0x235426785490be2 0xb8e47280e10bde 0xb8c40185790c21))))))) (q (q (q (q (q (q (w 0x72c47388dd054e 0xb540a48cc0854f 0xb8e32888e685ab 0x1cea153c5ed054d) (w 0x53c63843378096 0x12345bb8bc6872f 0x193c328892303f6 0x2eec0fa43bb8be2)) (q (w 0x28bc08883ab0d6e 0xcdc30243c1846e 0x1adc0c8872908ae 0xfca19bc5171466) (w 0x19fc1dd83c7816e 0xf3633f83c68777 0x17bc51d43db854e 0xfae32783da87bf))) (q (q (w 0x61c0c98943031d 0x123408c84ef000e 0x248c0fd803906b2 0x117c1dd85f107d6) (w 0xf6c153865107be 0xd44325879483f7 0xc22153c3ab023e 0x152463443bb8b5a)) (q (w 0x22746a4882287b7 0x165c1eb83db1a5e 0x1f5c07085b70072 0x1fda1edc7d309e2) (w 0xf7e0fd87df0cfe 0xf7a1f5c6550fcd 0x7ee0fd87ed0c9e 0x8ea1efc3510591)))) (q (q (q (w 0x8ee1158cf703fa 0x8c21f9c6510f7d 0x34141a74231899e 0xd3e35b811103fa) (w 0x384202c5b70d0d 0x17b433081fb07de 0x3cc03d89228827 0xe5c0e18834882f)) (q (w 0x133c20b893108a2 0x244c2f6894f062e 0x104c2f88951111e 0x10963f680e103f6) (w 0x204400482230049 0x161c2a4855705aa 0x1c544e485c30b8a 0xf2c61185b707f2))) (q (q (w 0x133c0e18835029e 0x17b44a783171226 0x3840fd8039111e 0x254420b89310fda) (w 0x2ba2012c5f10826 0x88440887c5069e 0x24c401281ff0432 0x253c2f881fb082e)) (q (w 0x104c4a887ed0bda 0x15d41bf402581c2 0x105c49880251246 0x308c2f8895118c6) (w 0x17bc21287ed0826 0x17bc54a8912804b 0x165c53487151392 0x3842988835041e))))) (q (q (q (q (w 0x17b44a78317004a 0x17c444781fb0fda 0x24c42f78416804b 0x104c2f88951004a) (w 0x9405b80a2804b 0xf246dd44178826 0x1c344be803903f6 0x192c3028090884b)) (q (w 0x63c1a882350052 0xd461db8bb3031a 0x83c1fc84250146 0x17c40fd80e10792) (w 0x10b620b80250072 0xa407f806f0325 0xd445d98a3104aa 0x6bc20b85f101c2))) (q (q (w 0x10b4410882d0146 0x2b42037c0250be2 0x1b5c0398549007e 0x54c0a487370036) (w 0x6e11a805d0316 0x328c56185950b61 0x37fc37786a50036 0x133c44983870712)) (q (w 0xafc0c5401b841e 0xfd438884250e86 0xf2410782c90036 0x221c4448821069e) (w 0xc3418d8317046a 0x1294037899b0626 0x17c40fd80e106b2 0x222200dc0250072)))) (q (q (q (w 0xd5201fc8870842 0x227c2e285c30a66 0x83c2678421083a 0xafe2cb80e080df) (w 0x1d4164827b1511 0x302c11a86a7069e 0x12942e18e8d15e2 0x27243888a7906b2)) (q (w 0x1d618b83f90e2a 0x97c11a834f0591 0x1d42e182ad15e2 0x109c15f85bf0a96) (w 0x272457e806f121a 0x1c4c38a8a790f0a 0xf2410783f90e22 0xe40708359094a))) (q (q (w 0xc5c0d785ed0826 0x7ec2f88025007e 0x20bc210882c807f 0x6e012801b007e) (w 0x24ac01fc6550049 0x6e2f6801b00df 0xb2403ac6570049 0x17c400d814f06a2)) (q (w 0x17b4037401b882e 0x6540cc814080df 0x11cc1c580d10d7e 0x302466f860b090a) (w 0x1c4c4be899f0f0a 0x188c310870d0e1e 0x202c10c887107f2 0x12941e58655124e)))))) (q (q (q (q (q (w 0x133c28b803906b2 0x7ec18b802501c2 0x17c41ee801b00de 0x2045784141804a) (w 0x18142c383af0b82 0x201c325833d0a56 0x27241b08127031e 0xfe4386871512fa)) (q (w 0xe432b82c90796 0x17c44438317004a 0x155c0fd821900de 0x2434070801b1012) (w 0x8643fc401b8282 0x26f2037c3f914d2 0x1c3403783070192 0x12c425e83cb19c6))) (q (q (w 0xe5c6b58309024e 0x159c5ae802b08a2 0x35bc6cf8cc90062 0x6c2788b5f06fe) (w 0x17c40fd8c2301c2 0x6e20b85ed0072 0x1a3c27880bf18bd 0x1be00d85ed004a)) (q (w 0x195c16481fd066d 0x174c4048cab0c32 0x2c2c0ff8219041e 0xc5c2f6802501c2) (w 0x7ec01c83cb00de 0xb5408a80a280df 0x6c611806f0b0e 0x28a037c5ed004a)))) (q (q (q (w 0x6c03781418222 0x942f883dd004a 0x41c05f872880df 0x6c03784f1022e) (w 0x464051401b8bda 0x2c2c2c78a6280df 0x6c45780390432 0x38420b80250be2)) (q (w 0x5040bf40a383f6 0x9400d806f0146 0x7c449c40bf882e 0x17b4012806f017e) (w 0x2682037c01b082e 0x2ecc0c681930052 0x5fc11180750592 0x24ac11880a30622))) (q (q (w 0x7ec07080f3121a 0x6c03785ed0072 0x290203ac5f1082e 0xf2c00180ff0a8a) (w 0x16dc1648bb304aa 0xc5c07080250072 0x195c0fd85ed1272 0x247c051842102fe)) (q (w 0x22bc03a890f1272 0x105c2f680250be2 0x2bd203ac06f0036 0xc35082c9070e) (w 0x133c18b83cb0cae 0x1ec445890f1272 0x17b400d806f00ea 0x7ec07085b7082e))))) (q (q (q (q (w 0xe01280390be2 0x6e001803f0fcd 0x169461884b504e5 0x35242c384311616) (w 0x3842db889d1a5e 0x1f6401c81fb1846 0x17b43fa87e909e2 0x1fdc2f8801b00f6)) (q (w 0xf6a012c0030826 0x360c61884510776 0x942b385750af2 0x1fd426787e903f6) (w 0x17c400d807b0bda 0x1f9407084130fee 0x2c52001c5ef0006 0x4dc0b4401b8772))) (q (q (w 0x20441cc883a804b 0x1e9438b864f111e 0x20641cc8b88807f 0x72c1e58db7007e) (w 0x386201fc6190ae2 0x2b44b2406f801a 0x28e700889880eb 0x206418b803d07f1)) (q (w 0xf610f8399102a 0x257c4ad813f1029 0x87c6a240bf8bf6 0x3fe2f6872881c3) (w 0x3134090885312e5 0x3fe76880ff027f 0x24bc49e834301a9 0x239407c88e68283)))) (q (q (q (w 0x3e40d041699102 0x1c465c417f963a 0x6664b1891d099e 0x4dc575803d1af1) (w 0x1c4268403d8286 0x25444b1891d0d8e 0x50c09b817f02fa 0x10a440c417f95d6)) (q (w 0xd6425280f9007a 0x206421b820c807b 0x3e46a1803d1236 0x39c28a84190332) (w 0x50c05f817f026e 0xd6425281690a9a 0x1ec5ac403d95d6 0x208c697403d807a))) (q (q (w 0x1c2788309096a 0x267410982f8817f 0x28ec0d0858f099e 0x2d6407cc137163a) (w 0xe401e867f006e 0xf62f685f10006 0x5a6664864b1a19 0x3fc01d803d0281)) (q (w 0x5a408f803d8be2 0x3fc00385f1017e 0x5fe37188ba817f 0x1c2f885091a19) (w 0xf20ccc0ff0c96 0x47c07f80bf08ae 0x2fe0cc8515007b 0xf605f803d0a1d)))))))) (q (q (q (q (q (q (q (w 0xb1c46a89990f6d 0x368c17c40bf826e 0x3fe1e587a50e2e 0x12fc38084db02fd) (w 0x17ac13a805106ca 0xb1c33985870c32 0x11540b783cb01fe 0x6660e5817f826e)) (q (w 0x28aa0d0c3171a15 0x68440c82eb0422 0x17f439784730efa 0xb1c33985990b3a) (w 0xd6425283cb01fe 0x12240d0c1cb026e 0x2c7416081990026 0x1c8a0ccc03b0bae))) (q (q (w 0x206440a86230912 0x5fc1cc86730026 0x72c1e580ff058e 0x22020f8c359094a) (w 0xe6440640a38146 0x7c60f881fb91b2 0x13cc27881990146 0x205474e40a38c8e)) (q (w 0x19cc2cc859d1032 0x3fc1638399071a 0xb3c0fd81cb0796 0xe1c0f88bc31a06) (w 0xb020ccc359094a 0xec2eb81990342 0x338c4b788268077 0x8140bc86c1133e)))) (q (q (q (w 0x12402780c71706 0x18141298587024e 0x1401d837b096a 0x5a4073811f0146) (w 0x19f42db89650d0a 0xe400185f10bda 0x11e424484991d26 0x28c2868b1d0862)) (q (w 0x4fc3948169023e 0x17b433e89650d0a 0xe4768803d0b6e 0x17bc16485f10006) (w 0x141c28587948077 0x178c72587f8807b 0x3fc0bf8399173a 0x7ec00981cb08aa))) (q (q (w 0xe409088170e52 0x16dc4b280050006 0x28c54d85108147 0x172c2b68563007a) (w 0x259458e84ef0b8e 0x17b42b785710b6e 0xb0a01ec3870be2 0x352c28880a38c96)) (q (w 0x31e2f684ef0e52 0x72a07fc4f10349 0x2a405882051396 0xb0409b803f097e) (w 0x158c0098d8d08aa 0x25942e385cb0ada 0xc2f8856f0b6e 0x2a601e85ed0072))))) (q (q (q (q (w 0x2c646e82f111a9 0x4dc0588bdf1a15 0x2bc76287948163 0x2c406785190be2) (w 0x144420c802b0062 0x1ca409080030072 0x2c8476240b189de 0x4842f88c53018e)) (q (w 0x5a62f684ef0e52 0x5a425c80af1bdd 0x342f8803906b2 0x2be2f684ef0e52) (w 0x28c2f58b210535 0x28e323803906b2 0x8144e589dd017d 0x12e40638b211502))) (q (q (w 0x2c432380af0146 0xb040b58137007e 0x1ca4090800d01fe 0x13bc58e803d0152) (w 0xc0b7803906b2 0x15b42b185ed0be2 0x171c2e685cb0ae2 0xf62db856f12ca)) (q (w 0xf201fc01315f5 0x2d64497403d8d0a 0xe407c80028147 0x17c401b80ad0153) (w 0x2be15385ed0cfe 0x19fc2f8864f006d 0x2c72058c03d127a 0xdc05780b10286)))) (q (q (q (w 0xf42f880030cfe 0x239415487b6806f 0x1b1c67186e31102 0x2bdc12a81790d82) (w 0x17ac0168bc3040a 0x16b46c780490486 0x1ca425884bd0976 0x39c0908817024e)) (q (w 0xfc3ca84511ad6 0x159c2ba866b0146 0xf40b7868700f6 0xe42f88003006e) (w 0xb62f6800509de 0xb403d84f10145 0xf42f880030d0e 0x17b42f7803b006e))) (q (q (w 0x7bc0a1402d8592 0xb44888913110e 0xec01e85f10006 0x382016c2c90bde) (w 0x28c0a082a3026e 0x1d1a057c0030072 0x35ac1848cc90b5a 0xfc05784f108a2)) (q (w 0x15a42bb85ed09de 0xdc0168579023e 0xd6401d8549007a 0x17c4001816f0072) (w 0xf9a016c5ef0592 0xe0a01bc5170286 0x145c16483dd0286 0x24f40a1888e8077)))))) (q (q (q (q (q (w 0xf4016803a807b 0xc16485f10a2e 0x60426886c68077 0x235c4958923043e) (w 0xf609b80710186 0x2be079864f15a5 0x7140d1803d16fd 0xc01c803b0146)) (q (w 0xb42f782c90be2 0x4c433e89648077 0xee01d85b7005a 0x15cc7368565007d) (w 0xfe00b803e807b 0x13a2058c64f0085 0x1c58681d3012e 0x31e3108d62817f))) (q (q (w 0x17c400180370345 0x2eac1f940378d0a 0x14495882f06de 0x190460083bf0ca2) (w 0x2a42c783ab134a 0x28c09b81c50346 0x19fc34280370ee2 0x17c400180390076)) (q (w 0x1601685ef0592 0x12016c12f1ba9 0x33343e640058bda 0xee009806e806f) (w 0x1be2c4854f15fd 0x170c61f85931d8d 0x129438687591d76 0xae438640a386b2)))) (q (q (q (w 0x38632c80048153 0xfa07cc6570009 0x157a07fc5670aea 0x2ccc3d241418772) (w 0x28c13f89828287 0xf2c10f800501e2 0x28e26780030072 0x39c30281271305)) (q (w 0x28c4088d7104e6 0x13c42f6894f1296 0x141a281711262 0xc50e821f02de) (w 0x19fc01c88dd0796 0xc2f789128007 0xe07080f91246 0x20d2002c6530009))) (q (q (w 0x3e44a840398c9e 0x28ea001c003000a 0x24c2002c0430bee 0x12051c8350b4e) (w 0x19f40ea40058cfa 0xf444fc8d2881c3 0x13e40ac852a81f3 0x5640af874e82d3)) (q (w 0x27d46198cce82d7 0x21720b8cccf0cfe 0x15e46ab417984fa 0x159c01a850e82ff) (w 0x31e41d040358cb6 0x7741b886ef1ac6 0xc4c38b86d11a52 0x33e458d87a5061a))))) (q (q (q (q (w 0x87c30d83d10b2e 0x5843ed887e8333 0x224c44181991042 0x223433f8881024e) (w 0x19ec44b861b0cfa 0x66644c80031122 0x29dc410888518a1 0x1f640aa814f10fe)) (q (w 0x225c446861b0332 0x19fc33d867d1102 0x49c00188911132 0xeac16441998cc2) (w 0x6966a487368343 0xb220e2c4f10e35 0x50c62841d39bea 0x75630d85e08287))) (q (q (w 0x7be58e867f1131 0xe5a0f8c14f1ab9 0x112c45c42058896 0x10bc43e8512841b) (w 0x8944f0809718fe 0x94e08e8da68463 0x3524042853909b1 0xf444cd8a1e810b)) (q (w 0x1f644108085040e 0x22040aa816103f2 0xc242c38d1b09e2 0x224430d863103de) (w 0x29dc32f40858006 0x161c093808510fe 0xc18488911a36 0x2160f78881086a)))) (q (q (q (w 0xb2212fc2650591 0x444164411f823e 0x9964b682c88223 0x37f213dc4cf159d) (w 0xcf4164427f8b5a 0x192c09f8d0c8537 0xb22151c2c90a1e 0x3c416842a795ca)) (q (w 0x9b416442a98422 0x9a613482c884db 0xb2215cc3530591 0xea416442bf873e) (w 0x46608c82c88587 0x48a163c3570591 0x46c1644123868a 0x42608482c88237))) (q (q (w 0xb22082c1050591 0x454164410d821a 0x48609082c8822b 0xb22135c26b0591) (w 0xd2c16442d58672 0xbc61a682c885d7 0xb22188c33b0591 0xed41644337876e)) (q (w 0xcee1f082c88673 0xb2219ecabd0591 0xe8c1644343951a 0xd3653d82c88697) (w 0xb221a7cbbb0591 0x2b9c1644351978e 0xd5e1d282c886a7 0xb221b7cb3b0591))))))) (q (q (q (q (q (q (w 0x2e6c164437197a6 0xdfe35c82c886f7 0xb221c4cc210591 0x2d8c164439791d6) (w 0xe8666982c8873f 0xb221d1c73d0591 0x213416443a589de 0xeae4d482c88753)) (q (w 0xb221dacd1f0591 0x2fcc16441b18362 0xee623482c8876f 0xb2216ec2dd0591) (w 0x2fac16443bb9382 0xf766a582c887b7 0xb221f0c3fd0591 0x1f8416443f39b52))) (q (q (w 0x104e48082c887fb 0xb2220bcc370591 0x359c164441d9b2e 0xa3614682c88843) (w 0xb22212c6b70591 0x212416441fd83fa 0x10a64b082c8884f 0xb22216c95d0591)) (q (w 0x38d4164442f95aa 0x111650282c8886f 0xb22228ce5b0591 0x39ac16444539766) (w 0x115e69c82c888ab 0xb22232ce250591 0x108c164446989fa 0x11be1a28ece8847)))) (q (q (q (w 0xb2217dc2fb0591 0xd14315424d849a 0x121676882c888f3 0xb22244c7950591) (w 0x281c164448d937e 0x12ae33a82c8892b 0xb22256ce430591 0x22ac16444b59486)) (q (w 0xd161a287508973 0xb2225dc9550591 0x6dc16444bd8faa 0x2de05b82c8836f) (w 0xb2225fc9730591 0x2f416444d1968a 0x61e0c382c8817b 0xb22060c0c10591))) (q (q (w 0xc0c16441f383e6 0x136636982c88607 0xb22192c3250591 0x125c1644095812a) (w 0x7b60f682c8892f 0xb221e0c3c10591 0x4fc164423b8476 0xb261ce82c8827f)) (q (w 0x13621cec0031249 0x139e0c6819100fe 0x1d8a128c61b04a1 0xfa274c15d02ae) (w 0x2762277c5690aee 0xc344f644f995de 0x107c27c44fb8502 0x30b450080f500ce))))) (q (q (q (q (w 0x25f44cf8c3501a6 0x133c6b1858b0b26 0x3854194441f8c36 0x1e041fa88fb0c6e) (w 0x164c20f870d0eb2 0x13ec6788d630626 0x133c1e5861b043e 0x2e64157829c8653)) (q (w 0x20c220fc19106d6 0x6a227cc82f01e6 0xe3425b41a98a7e 0x25d43628476871b) (w 0x238a23bc70d0e22 0x1ccc23b876b182e 0x153c2c782190e5e 0x16d43b044778ab6))) (q (q (w 0x238c3748eab155a 0x305c75f851b078a 0x11dc1de82910ed6 0x1d8223bc58f0432) (w 0x13c44ed40e981d2 0xa4e00a8293096f 0x13c46548e0b0ba9 0x121c29642938526)) (q (w 0x1c6c05d81650b42 0x269c5e4801282cb 0x13c40b24487889e 0x5a27dc4b70526) (w 0x12dc06c89a70b42 0x1ce4327809481b3 0x369425b84171522 0x169c18484f10e36)))) (q (q (q (w 0x2546a48122812b 0x25627880d909f6 0x14342088153090d 0x5bc31481071846) (w 0x19c206cc4b709e2 0x2ec0b2872909c2 0x36404a8d570216 0x143c25b829309e2)) (q (w 0x6f4472409589e2 0x158c0e2803e8177 0x2562f980950ada 0xe7206cc3150901) (w 0xff40c6416596de 0x8b416e80e5033e 0x7160798ad2833f 0x2e8a149cb930571))) (q (q (w 0x1c621ebc59707ae 0xff60c681910206 0x62a20bc59f0595 0x247a0c5c07f02a6) (w 0x120649884a7164a 0x1d8a243c3cb0f65 0x33dc6fb8193022e 0x33c225bc08b0456)) (q (w 0xff2270c31b0442 0x20346cc8235024e 0x20c467c82a50f4a 0x24bc27087c1096e) (w 0x24e430d83cb0902 0xff600189330bea 0x12cc27984750f75 0x29c1828cc90c5a)))))) (q (q (q (q (q (w 0xc8c0b68bd70516 0x1cc40c782bd096e 0x1342053c119074a 0x28cc135813f0cd6) (w 0x78c053824503b6 0x108c3988193031e 0xff422a8119074a 0x1204001886108be)) (q (w 0x247c2fa835911b2 0x29e160893b094e 0x24e4053853b121d 0x236400189330bea) (w 0x5b61078cfa814f 0x45426c86ff1405 0x1bfc1b741db85aa 0x230437081db072e))) (q (q (w 0xb0436740a7814e 0x2f5c5d840a7814e 0x135418c8b7483b7 0xb9446c42458c36) (w 0x186c053888b0b2e 0x120449780031266 0x19ec49c867f05cb 0xc66160893b03fe)) (q (w 0x218432984ad0a49 0x24ca191c3191062 0x7ec0ff80031da6 0x222c11183231182) (w 0x20c411688d9014e 0x155c3d941fb8632 0x27ea191c91f077e 0x24e41b584d50c36)))) (q (q (q (w 0x24bc33d814d05aa 0x2364053888b0902 0x20c411587c1045a 0x24cc0fd893b0632) (w 0x295c45143fd8006 0x24cc1fe88c104fa 0x1f04240892f0006 0x2364053888b0456)) (q (w 0xff618c8831045a 0x1e1449c84d51a4d 0xe441fd87130cf6 0xc540fd893b07fa) (w 0x8ac46c880d0f82 0xc64418822d0446 0x24bc001893303fe 0x7ee053888b0902))) (q (q (w 0x1dac75f8c171dcd 0x11ec49c43198432 0xecc46042c18582 0xb7409386ff1466) (w 0xc499890f09ce 0x120449786e103f6 0x29c44582c1062e 0x28cc107835c8767)) (q (w 0x864406435d824e 0x63402e8111194a 0x24bc37081fb0322 0x9f416083170902) (w 0x29c00189331116 0x7b40ed835c87fb 0x18c437081fb07fa 0xb0418b8481125e))))) (q (q (q (q (w 0xc499888b04fa 0x23041e580a71182 0xb540fd837a83db 0x14921aec6e103da) (w 0xd7437f836f0232 0x7b637083ef03da 0x20c4256832316c9 0xb54406821905ca)) (q (w 0xc49988610852 0x1b841f78481125e 0x7b449d83b30582 0xc243893285cb) (w 0x24bc17288c10582 0x8642ab83b30902 0x5e2191c481125e 0x1b8422982550eea))) (q (q (w 0x9f40f6893b0582 0x230400189331116 0xa8a0bcc0a705ca 0x247c08c81d30cd6) (w 0x24ec0bc880d0646 0x7ec05386e103da 0x29c33f88d8814f 0x153c39a40a78c6a)) (q (w 0x163c612863a82f3 0x9446041d38c36 0x1ac3fb40258616 0x7b6547863c80d7) (w 0x1a8a0fdc79d16dd 0x33a2160c58d0882 0x8644dc42e58dde 0x16ac13f430b8c36)))) (q (q (q (w 0xfc01a852884ff 0x31246218a1b04fe 0xd627888430be6 0x57c0ac8aa10349) (w 0x13c4184852d0b5a 0x1ec418380c8807f 0x28943c084d31bc6 0x7bc440861b173e)) (q (w 0x225a064c0031122 0x126424880c90cf6 0x2a8422d850d009a 0x169c2d6827f111a) (w 0x14c21a888709e2 0xd601a8003007e 0x13c401a81990a55 0xed415287fc806b))) (q (q (w 0xfe0f7888104a6 0x225c26789d11d1d 0xfc506867b0a92 0xc448820f0b2e) (w 0xd441081ef1102 0x11e4542403f910e 0x94c1da88a10e6e 0x13c4001878f1c1a)) (q (w 0x32401f888c8193 0x2142cb88a4807f 0x17cc04a8897111a 0x22040018891007e) (w 0xfe01a882103de 0x17cc44b80851149 0x7bc44080031122 0x36142c380351042))))))))) (q (q (q (q (q (q (q (q (w 0x17e201ac4f1007e 0x153433d80350006 0x8443bc898e806b 0x21658e8124807f) (w 0x99a064c5f300f5 0xe541c58e49061a 0x170c263872f1c8e 0x22c410c870d0eb2)) (q (w 0x225c185855b0a9e 0x224444188930192 0x153401a888b0006 0xd459b81ef1102) (w 0x115201ac085111a 0xd43fe888f0cae 0xf3c4f140358a9a 0x326186863a810b))) (q (q (w 0x56620d84c908c1 0x666235849d11dd 0x164c2dc80c91401 0xd601a83e68193) (w 0xe72059c0b30609 0x267c06941a58cb2 0x7be32b877a81a7 0x2292129c26b058d)) (q (w 0x4dc42a42678b3e 0x46416a841284ff 0x22c046807a860b 0x253434a826280f7) (w 0x8c608e8230811b 0x2d7a131c2b506cd 0x9d45d142b5804e 0xd7658788be8647)))) (q (q (q (w 0x24bc1d9c6e10529 0xed605387e90cfa 0x3af4033832d1135 0x1b244e4818302fa) (w 0xff62fa803487cf 0xecc01a43b5876a 0x1b1a1d9c0a70fd2 0x2d9c0c185d91d2e)) (q (w 0x87c18b8071157e 0xecc33e892e88b7 0x118669586728767 0x20c413282a709d1) (w 0xefc1e583d11182 0x1ca40ab874c88d7 0x94223ac3b704ca 0x1bac38f853511f6))) (q (q (w 0x12a414286d50db2 0x49c0ee81df05da 0x1e144e4836b0eee 0x9d402286d10eda) (w 0x1e943cf87a10f46 0x2acc67c88a51746 0x9a423a8e1b1062 0xcf415383a31262)) (q (w 0x23c449a88c105aa 0x24e430d82a110c2 0x1fa410f80031266 0xd82022c46b014e) (w 0x24e40eec61b0496 0x11423580031266 0xed41d9867d125e 0x1f02125c67f11b2))))) (q (q (q (q (w 0x1db42658b9f14b6 0xf9c2b542518e2e 0x12e424a880d123e 0x10d46e88e990e52) (w 0x2e7c18387c104ea 0x27244f984cb0bba 0x1e7c3d187170eda 0x186c47889350f4a)) (q (w 0x19cc49c80e7043e 0xc49989390c36 0xd8605387e908d6 0x1e943cf828b04a1) (w 0x9ac14d898f075e 0xd8421182c707be 0xd641258127004a 0x24cc430846b008a))) (q (q (w 0x24e405387e90006 0x19fc46c83b3076a 0xfa012c67d125e 0x274062403f8796) (w 0x59c3e08049019a 0xefc45383011d22 0xd9c559824301c6 0xa241b884e90c9a)) (q (w 0xbac2e8803f1182 0x87c001893310c2 0x24bc05387e911b2 0x2302022c80d070e) (w 0x24cc30d834d1712 0x27605387e90006 0x1d32022c26b0089 0xdc41318e1b0092)))) (q (q (q (w 0x38e178828908ea 0x1fa4001803f1265 0xe1c19b880d014e 0x24e433f88d9004a) (w 0x9c131403f876a 0xfc460828901c6 0x2034022809d05e2 0x199c19c8357066e)) (q (w 0x19f446c8025070e 0x24e405388610cfe 0x2a2012c3b3076a 0x1b84012403f8c36) (w 0x218c2278d1a804b 0xea41d580950822 0x13c41a8824d084e 0x4640e38cc8808b))) (q (q (w 0x29c022835109e2 0xafc0d483f2808b 0x9341ee84110342 0x4640f88351083a) (w 0x2a60268d1a813b 0x38e08c8153031e 0xeb40b3c651016d 0x11602281a28353)) (q (w 0x112121c4330419 0x192c1ef40458d0a 0x41414d82b88497 0xa2e161832484a3) (w 0x20f201bcaf1006d 0xafe46688190d16 0xbae48685571011 0x1142db828d0261)))))) (q (q (q (q (q (w 0xc0633f80b685e3 0x33ac62742f185e2 0x276071809c864b 0xe9a071c15506e1) (w 0x1a0c11e842503fa 0xd860f985f8847b 0xf7c0c7864b07d9 0x169412143a78006)) (q (w 0x17e4505852f0a82 0x101c24b872902a6 0x16dc04e8361045a 0x1a0c0b780031846) (w 0x16942758470813b 0x151c0cc42438a4e 0x2ffc0d382431726 0x192c18885f90c2a))) (q (q (w 0x13441a783a70c8a 0x5bc0018c2306fa 0x7c41458009047a 0x71c1a88581022a) (w 0x2634183c10cfe 0x274004840706c1 0x29c17880030d06 0x14b2004c0450b6e)) (q (w 0x54c0c7804d0496 0x7440d6842c808b 0x20642ae82be809b 0x192c244409d928a) (w 0x2e7441b419988ca 0xcc20d3c003118e 0x1e8c4e4885f0332 0x2422f8e63034e)))) (q (q (q (w 0x69e00184028333 0x193c4628b4d1069 0x293a0d6c5f7006a 0x20b440482030aba) (w 0x66400481a7035a 0xe8c180809d015a 0x8dc12981f4815b 0x2ffc0264199892e)) (q (w 0xc440cc8237058e 0x13605683df092e 0x34140c6839f07bd 0x13412080090a2e) (w 0x64c0148728809b 0xf7c14d80ad9a0a 0x136163804d045a 0x1320ccce9f1065))) (q (q (w 0x664004404d8d06 0x1d644cf81648333 0x1efc198858f0a86 0x6a402641659016) (w 0x6663428198834f 0x2cf448a8b4d1179 0x6a426785028353 0x123404884190172)) (q (w 0xebc02e85490752 0x34140c981db0546 0x2acc203828d006a 0xc00485170332) (w 0x20ba05cc04d0d0a 0xcc440588bf0d16 0x2dc0d080b90ca2 0x2e60cc804d075a))))) (q (q (q (q (w 0x68405c86830139 0x1a1402683ad016e 0x64c0c38090813b 0x13fc0cf823b1a0a) (w 0x1a0c04e804d080e 0x19440b2892a8123 0x2dc34180090476 0x27404881a1075a)) (q (w 0x12f40ce4009809a 0x2b0402684071aba 0x263418009013a 0x1944490828d0121) (w 0x13400483ad016e 0x69c1ba40098d0a 0x2b2048c00902de 0x9943418407028e))) (q (q (w 0x24412683d90182 0x26004804d0586 0x2408c83ef02e1 0x13603e80348013) (w 0x186c5b78b7915b9 0xc0a48a8480fb 0x27676685c08123 0x261e686530011)) (q (w 0x9c1ab828904c5 0x9ac16a839706fa 0x20cc10387ea804f 0x86400c40b794c2) (w 0x83c3fc40b98f22 0x3a943f541498432 0x80441541659862 0x5c608a81050032)))) (q (q (q (w 0x20ac10a80810f55 0x2043d441998ff2 0x664100820b0032 0x6346828193028e) (w 0x2e641b5401983fe 0x6408c81711c9e 0xdaa00cc1ff05aa 0x640a682d50096)) (q (w 0x17520b8c0191362 0x5c471f8115020a 0x7fc0c640198032 0x6600c811102e3) (w 0xb54340837b0e51 0x7fc00c8151028e 0x1e44107882a8033 0x7f46c0898c8333))) (q (q (w 0x5340a881470332 0x203a0ccc01903fe 0x11442e987c3042a 0x624040802906e2) (w 0x5bc61181ff022a 0xdba040c1990032 0x66421741898222 0x248416c8166833b)) (q (w 0x2e667b80b882cf 0x8543e1819d020a 0xfbc4198189101e 0x62604081990032) (w 0x4140a480b90ba5 0x5c404080190222 0x10ba040c1990312 0x804107880f0222))))))) (q (q (q (q (q (q (w 0x6600c81990102 0x25c1a780b503a1 0x1e9c10f87c28103 0x86c11087ea816b) (w 0xcf450b8bee8173 0x4241a580990f22 0xdc470d83e30236 0x2194132842f06d6)) (q (w 0x311419e417185aa 0xd2c04c832b17de 0xdc470d811b086e 0x308c132842f06d6) (w 0x7fc16a8171043e 0x2e405a80b7035e 0x345c1b340998032 0x25c70d834b0052))) (q (q (w 0x5c61a983df0572 0xb5461184370f1a 0x46c0b84189835e 0x62410f88651c76) (w 0x2d404c815d02ae 0x7fc16a80b70172 0xf405f40998032 0xc9c26d84df09c6)) (q (w 0x2ac08d809718a6 0x55c0ae82f50baa 0xf616a83e506ce 0xd2c2ea811b0101) (w 0xf4011815702ba 0x1f5c103881e8047 0x58c32a83b0807b 0x81c41784451056)))) (q (q (q (w 0xf41a582d50362 0x2ee43f440818032 0x1f4c1ef843702c6 0xb5409381af0102) (w 0x264011803d0696 0xe8201ec01903fe 0x58c41788311cca 0x204415811f057a)) (q (w 0xb5415383df088a 0x7fc04c8023040e 0xcdc01c80428103 0x26401182070102) (w 0x1a043fa403983fe 0xf7c1c3857b0103 0x1fbc0d782d5086e 0x25e01a83d10006))) (q (q (w 0x13943fa861b0ffd 0x2ae01a87ef0982 0x167c05582f70199 0x1241db803d0fd2) (w 0x25c0038163009e 0xe43e983d10006 0x7fc00c80990046 0xc20b87ee807b)) (q (w 0x7e421b8396812f 0x1fd404b87e902c6 0x1f4c01e80050d02 0x640ff80230072) (w 0x202002c099035e 0xd9c18a8275172e 0xe5c70d87ed006a 0x11a43c683530086))))) (q (q (q (q (w 0x1f4c0ae8157086e 0x1e9c001820b0fde 0x6bc00c82d51846 0x1f12011c0050132) (w 0x55c3cb83430162 0x8c10d851d02ba 0x1f02002c099000a 0x1f1414783db015e)) (q (w 0x47c08487bf0f2e 0x86c217836b0236 0x8e002809905aa 0x8c217811f08f9) (w 0x312011c0050032 0x1441478be717fe 0x7fc1f787290096 0xd2c19e81090236))) (q (q (w 0x2fa41b583710d02 0x1404c82d5085e 0xb140b240058046 0x10a011c019000a) (w 0x8c108867d05f2 0x1600c800502ca 0xa5200cc67d107d 0x7e454240238a2e)) (q (w 0x210401383af0bee 0xb540018023006a 0x644198631103e 0x6d423b4019907e) (w 0x49c18586c102fa 0x17dc01a85011162 0x1fe47148ab3105a 0x19f441b84551066)))) (q (q (q (w 0x6441884f90006 0x20a441c800507de 0x19ec41e4019907e 0x316a00cc83f0032) (w 0x8e39c87290cf6 0x3622013c0170075 0x2e405a40398b5a 0xf600189848077)) (q (w 0x372025c2071aa1 0x82c1fb405181be 0x25e26a826e8103 0xd204cc61b10b5) (w 0xcbc01a40ab84d2 0x2de2fb8034816b 0xd205cc2b10069 0x23c01a408b8116))) (q (q (w 0x21e0438034811f 0xd2041c0830069 0x9ac01a407980f2 0x3161578034817f) (w 0xd206ec2890069 0xa3c01a40df8566 0x5c6150829e806b 0x9c20c4c2a10539)) (q (w 0xa8419a41998542 0x67e12184ec833b 0x2ec0de85f311a9 0x6a62cb8d6c834f) (w 0xc3f7800911bd 0x3146df8022835b 0x282062c087009a 0x3401140418082)))))) (q (q (q (q (q (w 0x32a006c0170026 0x8a009c0cf008e 0x35ac02c40178206 0x5a023c4f11a36) (w 0x5540c8818d1b92 0x51401140179762 0x32740c440598296 0x32e08e88168143)) (q (w 0x8a067c155008d 0x52e32584f50936 0x346a0dac0bf0181 0x10d403e41c799de) (w 0x36340af85870a5a 0x9d465f407d89e2 0x267c5b783f10b0e 0x64a0e8c61b144a))) (q (q (w 0x148c3e141db945a 0x8ac0ed41f187a2 0x10ec13341db99ee 0x45405f82c683eb) (w 0x3040a5878683f3 0x34f401141fd8232 0xcc1a6420b9d06 0x3a245cf40338242)) (q (w 0x346c5a784350b0e 0x7441df89e4842b 0x86e002816104ca 0x35c4570811d0045) (w 0x71e27881c6845b 0x2a2015c02b0569 0xbf40c440498092 0x56c37e80a986d2)))) (q (q (q (w 0x2a41b542378682 0x2243c881470682 0x312054c00300fe 0x1340438791028e) (w 0x76c5ab87c2847b 0x7d46ed88330e2e 0x203c1b68391077e 0x46408981ff006a)) (q (w 0x236c0c78191145a 0x8f4001893f0012 0x30c49083fd128a 0x5340fa883283b7) (w 0x24fc1fe894503b6 0x76e00488db0006 0x2446d8e691c61 0x24fc48881db1186))) (q (q (w 0xff44a241db8006 0x37416641db83b6 0x76e05b81da83eb 0x8f6386897d06bd) (w 0x236c2f982df1289 0xc49f81db0012 0x248421a857c8483 0x2dd405788a50982)) (q (w 0x20cc30d859f07a2 0x5440a3814d0f22 0xc49f82411186 0x17cc4a28317127a) (w 0x2be0ed800911b6 0xc140898b03139d 0x230c327894705b2 0x236c001893f05be))))) (q (q (q (q (w 0x7fc07389450012 0x24f4057818f0322 0x2be0ed85170be6 0x195c082829b0825) (w 0x26944198d07127a 0x2a404488c30046 0x1fe0ed80af00fe 0x12b42178e7b1065)) (q (w 0x2446d88650232 0x1f0a044c51702ce 0x7fc115805d01b2 0x23fa054c18d031e) (w 0x269441980a9024e 0x230c06189210232 0x76c00488db0112 0xc49f807f1222))) (q (q (w 0x19ec5d740898ca6 0x1fc04489470153 0x8a03fc00303b6 0x13404380df04a2) (w 0x38ec70d82648113 0x2be43280bf0156 0x38ec19e837106ad 0xd32061c865015e)) (q (w 0x20cc05780c30242 0xc49f82cb0b3e 0x2dc48883fd128a 0x2be2c2851705b2) (w 0x26d2061c0791215 0x16ba06cc06504ba 0x23206fc31711c6 0x1b2438782ad02ea)))) (q (q (q (w 0x1bdc37c8a190dc6 0x1a5406f825713be 0x2f72046c31701b2 0x64206cc04d010e) (w 0x2ac19e40c5818a 0xd40b181b681bf 0x37e19c80de828f 0x1f720a8c07f125d)) (q (w 0x8a0b3c21f000a 0x2e00a800b0022 0x1fda008c31b12cd 0x1faa00ac83f0412) (w 0x51406c415182a2 0x55413241458326 0x19ac02281f682eb 0xc7a0edc41d0232))) (q (q (w 0x20c39441f780da 0x159c006407980f2 0x8c04d80c28107 0x3b7a04dc231001a) (w 0x45c01140c38256 0x13c408c8d72822f 0x200c10188268257 0x5843e941498292)) (q (w 0x8c617e8a808407 0xdb4167833f03e9 0x36bc47e41f586d2 0x31e2c980c68483) (w 0x42101c1550405 0x642121ce8b1cba 0x92e0458223029e 0x93638b86fb05a1)))))))) (q (q (q (q (q (q (w 0x164c26186251ac5 0x1d943b984a284a3 0x1d644cf860284a7 0x95e26185930b86) (w 0xada0a0c5970281 0x158412987210e2e 0x162c4dd426386aa 0x1182131c4cf04c6)) (q (w 0x36442244267899e 0xefc1e588bf02c2 0x1d0c245843504ce 0x161c2cb8783105e) (w 0x98c2478acd0c6e 0x98e26788ed124e 0x1efc3f3824b105d 0x886110821f041e))) (q (q (w 0x6bc33082631219 0xc5de892b073a 0x2dc32c822107fa 0xf2c1b687dc8443) (w 0x16940af8215077e 0xc3f784f11b1e 0x170a125c5b70862 0x2452131c4cf04f6)) (q (w 0x14b421a82631afe 0xc2db85a502be 0x99e20c858709e2 0x10d43b284151a35) (w 0x98e26782630b86 0x92c10f82670861 0x296405b824b9b42 0x22746978d49045a)))) (q (q (q (w 0x15241fe822109e2 0x35c04942218016 0xadc0be86490d56 0x1c5c36586cd049a) (w 0x297c3b2806100ce 0x3c474382190b86 0x28f2033c4cf0722 0xdd41ae803f807e)) (q (w 0x202c1c8892b073a 0x24e110865907fa 0x1e143f988950191 0x10243868713133e) (w 0x156c17584cf00ce 0x24c05b82190a9e 0x202c49388ed1256 0x8841fe8659177a))) (q (q (w 0x33c40040938006 0x54c10a83bf0796 0x204c08380b717ba 0x174402840c98006) (w 0x35ac6cd8051801a 0x11e41a28123038e 0x32440c417d89e2 0xe445e28a3c8193)) (q (w 0x33c0648b17049b 0x54c2d2819103ca 0x2dc06c8bdd0862 0x161c1fe817d020e) (w 0x22746978a0d1a92 0x884001809309e2 0x24e00585b70a92 0x24e04983ef0809))))) (q (q (q (q (w 0x2c1df81f511c5 0x42c50d8bdc8193 0x33e2788801104a 0x1fba049c3fd0125) (w 0x2042085c8130226 0x70a0fac7ed0226 0x7b20e1c317099e 0x1c4c50c878513be)) (q (w 0x8a0f6c3170e1e 0x36ca0c5c18b0466 0x1c4c0f687850c3a 0x8860018cc483db) (w 0x15240738a0d1681 0x7d422d89128467 0x32a406741f58cae 0xc5c16f802103ea))) (q (q (w 0x35240e08a5909e2 0x15240d784f1141a 0x273c4a840cf9682 0x258c40d87e30432) (w 0xc5d741f5819e 0x54c68d844f04cf 0x3524506810717ba 0x35240be854909e2)) (q (w 0x152400184f1141a 0x1fcc1cd8a0084d3 0x286426385b9010a 0x1c3438781ed133e) (w 0xe4410c83fb139e 0x202c18b855b0a9e 0x249c476892b177a 0x8cc06781f504d2)))) (q (q (q (w 0x88400186530126 0x5e0aa8016810b 0x2542042c6590109 0x195c32980850cf6) (w 0x28346a4817c810b 0x29c2049c00309e2 0x2160428385010a 0xf0c11a870d03e1)) (q (w 0x230c0aa801703a2 0x8da00bc1af05be 0x32007c003001e 0x142067c4db09be) (w 0x48c0e38d6b0856 0x28346a4834508f2 0x14600184f11a5e 0x38ca091c67b03d5))) (q (q (w 0x2b7c728417d899e 0x16940b58d1b086a 0x161c22f84cf0862 0x209a0b5c8db0832) (w 0x32a450d88b70286 0x237c30d816b11aa 0xc46d87df11ca 0x13c46a48d2f113a)) (q (w 0x8b433f800b0a92 0x48c04285490126 0x71e30d84608127 0xde2049c09300b5) (w 0x194c00a41ed810a 0xc6548bae802b 0x13c42a48a0d0382 0x195c03e883483e3)))))) (q (q (q (q (q (w 0x331430d8cdd0286 0x70400181f102ee 0x291c2a48051141a 0x24c1c281230126) (w 0x1cac56289fc80fb 0x87413141f19ca2 0x2ec0f889150f8e 0x25120f8ca470006)) (q (w 0x10d40f8893f1afe 0x89c0af8aa31a36 0x3a4c21885a50932 0x704024807d016e) (w 0x1442c3841901ce 0x22746978a0d1a92 0xc042854909e2 0x2c091809303da))) (q (q (w 0x602024c093039a 0x12203ec483065a 0x2c62024c653024a 0x21402480938012) (w 0x2162cb89ba8093 0x2f42091c61f0dc9 0x60c174837301ae 0xaa40dc83fb088e)) (q (w 0x87c1c880f10ed6 0x16fc75e8ce481af 0x1c543b282a90ed6 0x1b0c36486cb1432) (w 0x320dcc391043e 0x2c166400d90da 0x73600583568383 0xf620d8c00b0361)))) (q (q (q (w 0x2c70d41ed8016 0x7d60058c6c83e3 0x2f210ec00b1139 0x2c4f440bd8016) (w 0x8ce0058238844f 0x32a11bc00b1415 0x2c10540cb8016 0xfe1c8803e8017)) (q (w 0x186c0e887810021 0x63408180d88417 0x195c30941038322 0x24340be882e8473) (w 0x5f63f389251256 0x98e13c8c730555 0x2d3a134c0030bfd 0x1d64093899f048e))) (q (q (w 0x91e2678a9d088e 0x14c664807900ed 0x32c01e816908fe 0x19fc001821d0a52) (w 0x26a029c0b509e2 0x16b42d584ef171a 0x1ac40d80b500a6 0x194c0ff867f0b6e)) (q (w 0x5633f8213002a 0x14e33f8177048e 0x33f444a8c730639 0x35d4346861b0de2) (w 0x184036899f0f0a 0x171456187590ebe 0x3d407584cf002a 0x14c07385110832))))) (q (q (q (w 0x19fc59484f104d2 0x196433f817707de 0x5633f8a470092 0x32c08e824b0a19) (w 0x13c450a857904e6 0x23f438b80d71026 0x1bec36684cf0d96 0x254c4ab88fb0eca)) (q (w 0x196449282690006 0x2b12029c00311be 0x35ac21a80ff1a5a 0x1d7409387431a36) (w 0x13c42678a9d088e 0x200c194880080c3 0xca445f406b894a 0x12940358d7111ae))) (w 0xd7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,231),(2,100609676443681),(4,1581209),(5,7933059319032997625988),(6,968387183273828502),(7,118209782112297),(8,13577312605487772475409),(9,7674638256168252833927),(10,4868310679546705723809932127936552),(11,4543792112890850521006530326175785),(12,55314185976978668372869145),(13,34156250018198482768502816),(16,4169428084750654242847),(17,9798992004),(18,16980295766),(19,119860929085644),(21,118211795296389),(22,10330469445491778330632),(25,968391030155026484),(26,100616522227752),(27,1080973871396167761),(28,118211392823431),(29,1008889889078911009),(30,999917329072111816),(31,34155954870277360027344925),(32,9961593105865477586959),(33,16913277052),(34,7932946712547625590836),(35,69521167687169557197676694),(36,14429167669),(37,11806208971389683359769),(38,84121834545192),(40,8117535783460545953845),(41,39881201086846309213321663410510143513),(42,716158662146629732),(43,279803768724151304958333386777),(44,87421443301508),(45,1736757),(47,4169428067157327216671),(48,344405636525108733898700416913397772394516),(49,29319661219451688064376857),(51,153825244086834822874643075203301361557529),(52,116560514719828),(53,189336717162666763635464242075084388056404974840807449),(55,3579078225696647258134),(58,16913268832),(60,1080944184649654312),(61,9335011852140034465879),(62,8052809881137044397161287738605572),(63,123155570753623),(64,11806425149670160588817),(65,1139532216055480524),(66,4169428084751660744735),(67,84121834528808),(68,84121833865256),(69,84122371432488),(70,10323037393352326603737091088841672559692043403270),(71,110511187370024),(72,118210923012243),(73,10268180533),(74,123709488275657),(75,4169401061503622676497),(76,4169428067156857446425),(78,34155954870293305429196832),(80,569519521387268814209994252329),(81,1013432518416449566),(83,14362550358),(84,139103657590825),(85,95118829191208),(86,8855180337290299998354),(87,9335061408225321213992),(88,16913277029),(89,4827723574395753611402740665286790),(91,1646632),(92,11879620648),(93,16107044928),(94,896316941429547060),(95,90718635196456),(96,959367336950964276),(97,29233155004771096251301176074476658079882593640454),(98,824246703007907880),(99,4169401053807980822560),(100,122108259965006746925654056),(101,999917329071710357),(103,123709689569425),(104,1878034033922203674),(105,227056533594167),(106,16912261216),(108,689131016530862120),(109,3579060199205053530137),(110,100617059360808),(111,1139511322648936488),(112,1843253),(113,968374536943902772),(114,905311496703254663),(116,3468379716619109343251),(118,381133865048022566926482104952647709884441),(121,16979255381),(123,31133418816193965720936477),(124,4169428067158132514841),(126,963886881913102420),(127,1139542661952872654),(128,4169428083101386858537),(129,5903665252851259973672),(130,84122639949876),(132,86321663205428),(133,8486461622547485261848),(134,117107988783156),(136,86321931657268),(138,84122639835188),(139,959350843269857414),(140,117108257234996),(141,86321663090740),(143,117108525670452),(144,117107988668468),(145,487303127007551872439282497747231332294700),(146,1843324),(148,10330559504839942021139),(149,968391031631585332),(152,1736829),(156,123625283051928447866822660),(158,194073936511063),(159,120960574332980),(160,436893148481052697),(161,495449289015943193),(162,48362899538334372673789992),(163,968374534258720808),(164,864778000343506977),(165,7859263335537226973316),(168,123159664394264),(172,12101501008251732959302),(178,1008892088639037473),(179,5608247083309310836769),(180,122060220391571),(181,304930057352788854581666315308507140268096),(182,34155954870292205112139807),(184,1035927981061619753),(186,968378385771470900),(187,138554572144693),(188,2150175606465101724096830399414301),(189,7859258844585137512596),(190,594280739913930667179069153364),(191,1139527817203261573),(195,959350842464444468),(196,1035923583015108649),(197,532374971318814406173913153682),(204,94569074032681),(205,7181353014),(206,1080969475564634153),(207,4868332969419031669536101363744904),(208,106115556941876),(209,15034122336),(210,14227914805),(211,7516782656),(212,3579082717203190243353),(213,279796514173050877211459133460),(214,6845628440),(216,959364588843016244),(217,8855405539813670256793),(218,7859137218253643218984),(219,100616455241780),(220,46691283527551332721547979277117661209),(221,16913014896),(222,1581168),(223,131955623329845),(224,12483674284),(225,4169401049958750429215),(226,8322211925),(227,508966138433634366),(229,12885925952),(230,139100905914420),(231,116561654906933),(232,15237978979419355488359),(233,279805582297433748127946768416),(234,34155954870285606364381215),(235,1012719580152844817852717539348),(236,15100518464),(237,1139528917520162868),(238,508963386902896662),(240,4611978784842451255318),(241,864796144030720151),(243,512564606734553706001419346056),(244,84628017399257081986621460),(245,2064437),(246,106115691372716),(247,139102583947317),(248,105015642783903),(249,8855405539812126695476),(250,9335011878529253220505),(251,18610672720312785016853357644136726537),(252,846760851511083048),(253,228706002722910),(254,7859213795941325766708),(257,968374535332282392),(258,968387732828315801),(261,532369530783493072993483497489),(262,7933032307332046069895),(266,7933059300886693339198),(269,532369531115534466318107836464),(270,122060556394709),(272,835637),(275,9335020892328396513439),(276,3579060199205053472785),(278,1139528917520195718),(280,4503170358718679673772333790838926),(281,123709353599129),(283,968384434159108228),(284,37480722140567034172653612),(285,8855153311843909509172),(286,1445712109395959849),(288,1035937873041948739),(289,4169459609948045950993),(290,34155954870293303415611409),(292,31133418915280303409061913),(294,3579091724402445164573),(295,4169428084750654185503),(296,3800466171783631323168),(297,1945611670383091744),(299,463924093235306528),(300,309514328670750137589407219717),(301,959377231817392261),(303,1013428127953821748),(304,279803767727882993844539785224),(305,14094645594431802384392),(306,104465886789684),(307,16107765801),(310,95118829854772),(313,9335020892325443321969),(315,104465886683271),(319,3800421132488285806617),(322,10846928735012546469894),(323,479170744036687511012234322928332928524317),(328,154487893909536),(329,8191322751509583790132),(330,436896446344929305),(331,959372835784204340),(332,7933045816475888656439),(338,436884901539864605),(339,103366375022644),(347,122113314206249757130006560),(348,97867541938228),(349,307041168527758110209454997532),(352,1860043277463117903),(354,15100739608),(355,103365100077108),(356,990909030104014900),(357,508963389050642505),(362,12282388532),(363,13577312605485356417069),(365,14228324376),(366,905311496300437556),(367,508963387104223273),(369,138551350698048),(370,479136350120297425260026634645980542402589),(371,34155954870289454655152153),(377,8855396509522657943664),(381,84631559597455950127243272),(385,138546787024920),(388,122060220833990),(392,12550823988),(396,435579043897361967706576557386363562172445),(400,272376128562311576242564104223),(401,752163267090825278),(402,1400676113659125801),(404,18777495630924891019267112596622712857),(406,14647012062339038109700),(409,3925099952609621029030692009547774545323360284),(411,139100905775156),(413,990909030103982132),(414,103366375276596),(419,1072075721021279122924192833544),(422,100616321007668),(424,968391031027605556),(425,97868145918004),(426,2515281262251981731506388558430236),(429,2292152473992968654439164059787272),(430,7822239228153448603702),(439,864791743836618804),(440,100617059221556),(443,60452046801771206751461407),(446,103366039478324),(447,1139527817807241268),(449,123159530217568),(450,16912220213),(452,968361341596360756),(454,15089999660526313381934),(461,11363433064927097757716),(462,14227914836),(466,117111411335220),(475,104465886666804),(476,38219666111917371400678599988664385588),(477,64987621797387179248566300),(478,176478126465056),(483,16912687228),(491,4169428084749983072287),(494,887312490618208308),(495,103366039601204),(496,869299743725330484),(499,71282001449566533714321265632336879636),(500,105565935550622),(501,116558433919000),(505,968358592548855860),(510,1974312),(513,15436062822),(514,138554572800097),(517,548888),(521,7416392842487618764852),(526,990910129816936500),(527,69519986937908557163733142),(528,959367336950997044),(532,1139511321576022068),(535,100615381483572),(536,112163609419908),(537,116561924366468),(540,1612350795918467145),(542,463922443028193321),(545,463918594066161671),(546,103364630306868),(547,29319845686869884097708052),(550,1040453574143320214),(553,1139500876215558196),(554,139102516387892),(555,139098758209588),(556,1724939137335353417),(558,26125523834744543262775689672621798926481331822614),(561,29319919527907518755242016),(562,959370086669557812),(567,9334737104521325355032),(569,15053020595190753755202),(570,594275903398918904926748835892),(571,17614238568164833406926900441416704025),(577,14647043593583743614985),(578,120960574447668),(580,7859258841285797249076),(585,12986944728737727979552),(586,117110606028852),(587,103364361871412),(589,824256598612541575),(594,1491011),(597,9335070436322948079668),(602,959348643239198744),(604,1080950232232017972),(605,1013430326977044532),(607,116009483796532),(610,231451358846998),(613,11806425149669824995345),(619,594245072100710509292062048272),(622,1860048775423991895),(624,34156213124698790678741009),(655,1012738319093439244299231444996),(667,1878052727834763290),(670,170981642264670),(672,8265109732204750291094),(673,106389641527148872808505361),(681,12986944723789791436832),(705,1135030266232430748),(706,15033172021),(722,123160269267102),(734,7010555477762455486575),(744,1884387),(749,76169705891859604941054039),(751,140212453967637467543171887135978464477209),(768,76170813038783647179350103),(776,116561118273600),(777,37480722248663321169739820),(779,131957301805228),(788,990909029500002437),(790,131957436235982),(800,51681207705622),(804,8215069157966257656968425051930630),(818,495452588222111785),(828,4169428083101185531945),(836,8032705744873831707113114852130845),(839,131955623329893),(842,1823994134176776196),(845,3416405),(846,3800421130838347137049),(847,31133418915280305019871273),(850,3318025),(856,3350799),(862,14228717640),(866,3449113),(868,3514649),(869,3547417),(872,3547423),(877,3350823),(880,14362001461),(881,3481897),(884,1783483730447679532),(886,1819512527466643500),(898,3547447),(907,3547457),(919,14942340130748496445506),(921,14610298737421724516418),(927,31133418946813199529811985),(929,3449161),(930,3449175),(944,3468379716618840866835),(948,2064596),(950,3449191),(951,3481959),(952,16913170556),(959,72544035579977141976752192),(962,3481969),(972,3137905),(982,2398355975300804935697),(983,53331683188767),(997,279803768797938281253037219872),(1017,210014103412795),(1026,1000289707808124493122297569312),(1058,15089828501747556081668),(1061,3800466176181140906009),(1068,7637744768020833730696),(1081,11806479219254303899693),(1101,8032705744873831626048321559461917),(1106,4169428083101722484767),(1112,227056735281246),(1113,1080969473349263401),(1125,1860039978256883737),(1129,495452590369857609),(1137,1819512527936544812),(1147,1445681871416770596),(1149,106389641527147772022104089),(1157,53198639737299335484866695),(1164,12987016787982040137801),(1179,227055661408278),(1202,16912449632),(1203,13577312605487772336145),(1205,2892057),(1208,28412966809682178847457288),(1210,3383639),(1211,2810185),(1214,3383607),(1216,16913072200),(1223,210014305050686),(1226,1265559328744988697),(1227,28412966733120985450618902),(1231,3383679),(1233,1261025489527685125),(1238,16979329088),(1239,8322285632),(1241,279805582186631672750512930848),(1243,3579091739247999762464),(1244,495449291633688608),(1249,423374103261970464),(1250,1855536379099480096),(1251,3800452665382795526166),(1252,3514721),(1253,292766964819165206),(1254,1445708813008764960),(1257,86441664383096057816621070),(1259,138552827101237),(1267,391848904930623519),(1272,11806208974137992618001),(1273,1441187618577842208),(1275,72541157451000251958239256),(1279,8855126288044705611828),(1280,262470492037476332793191841836),(1284,4058747618660606066710),(1286,120960709206164),(1289,1720437186975481918),(1292,3416373),(1293,968389382095757447),(1295,4058707070319363227680),(1297,725166961448943632),(1298,3383655),(1300,4169428067158266871840),(1304,968358042658701342),(1306,1896106156053831718),(1307,292766964819214368),(1308,13422362677),(1310,11806353092076122857501),(1314,10201571352),(1320,59847953106111429574983815),(1324,16107044917),(1326,10200981528),(1327,29319919473846178935898120),(1330,188573828309086),(1334,29319845686892427106058248),(1335,29319919473868721944264712),(1336,16979329077),(1353,116558433525784),(1356,29319919527907518889558048),(1358,12987016787981905764384),(1362,8052809885368284702762095335383058),(1364,4169459609949992132625),(1366,1787965337157812228),(1368,10330613552982870114321),(1370,99135717629532080812924953),(1373,1396151622303997977),(1381,479136350120297425260026517543042636890116),(1389,34156213124710336557350944),(1392,139102516387987),(1397,864776896871931929),(1408,10330424401798990340103),(1410,2629913),(1413,4169387534761150717984),(1417,10330505473189352775685),(1419,12214255669),(1423,15200680120022714261529),(1424,1135012671898640540),(1425,10330505466592283009046),(1432,16912449589),(1436,4612122917624860950560),(1438,5903647235698736742416),(1439,954848893111279751),(1441,4868332964281059952614886513688712),(1443,116561117970485),(1445,716156463458951304),(1447,122060220833942),(1449,255041944922882352690147565590),(1455,118211795779732),(1463,210014305050718),(1465,4169428083101386858534),(1469,105565935476894),(1470,963857191877664901),(1483,4612194981816907989030),(1487,196820165517382),(1488,1657386792527913008),(1489,508963389050437670),(1490,12214837302),(1491,116561722343508),(1492,197369719693367),(1495,131956832010281),(1502,1080990368634101844),(1503,8855401035659521876039),(1511,864796144500588702),(1516,279805582186631672750512873504),(1517,279805581928377254618262143007),(1520,1013431422462099592),(1521,3210026235789811384351),(1522,3800421132487614603289),(1530,76473413563718547853205568),(1533,824246703410585748),(1534,9298194926832661831741),(1538,1612350795918270505),(1540,210013231210558),(1541,123314603042287727034376258),(1542,1139540462862303411),(1548,11806425149670160670752),(1560,702645111263600673),(1562,1396149973036507155),(1564,869295345343127702),(1567,1585320401255530525),(1568,1585320401255964704),(1569,968389382498754719),(1576,1720435537305067551),(1582,5829680090681671606345),(1586,1540282755445891091),(1593,25635987503),(1595,29319919505384022590332953),(1597,25636462686),(1603,508963389050380329),(1604,1589827299619561545),(1605,108312969494662),(1615,1265568126448885833),(1620,968389382095954055),(1621,34156213124710336087703600),(1622,3468280653921994932253),(1625,227053312335894),(1627,16913317990),(1633,116561655144520),(1634,15435874357),(1636,959382182773817476),(1638,1080973868241920017),(1644,9297861653862831333392),(1645,116560447184950),(1651,154485746229270),(1652,8276094662233603991441753449431069),(1654,14942340134597927993410),(1656,279807697917532493240246599712),(1657,3579060181061098192916),(1660,14093821435703349223455),(1662,34156213124709237045723168),(1664,8153897781426361991190),(1668,968361891486441620),(1673,824256600089026713),(1676,138553499132096),(1687,120960709206212),(1698,436899747228549142),(1700,120960574963845),(1702,84628017354219986402648089),(1703,1396163716931960863),(1705,12544222866020157857817),(1706,436896996973273110),(1708,11806353092075787296797),(1709,999917328669024391),(1712,1720437186975457367),(1713,4058720597062372016160),(1714,87971199090711),(1717,118211594543254),(1720,1139528917520195732),(1724,2398355985748178763798),(1726,508967237945376838),(1727,62129319952454),(1731,1396163717603188761),(1733,11806353092075787255839),(1734,122060220833927),(1737,188022998622275),(1738,1720428389808480311),(1742,12987016787982039588881),(1743,1139527817807241369),(1754,1008928926910234782),(1755,210014103412791),(1763,108312164221061),(1774,1585320401457225760),(1779,1139532216055480348),(1782,8117526773515532419205),(1788,227056735281214),(1793,3579060199205053530143),(1794,905324141086974097),(1796,725163654659670032),(1803,1860043277261791305),(1808,999917328065093785),(1811,4169428084752600604704),(1813,4058720593213074628633),(1828,14905446628856040898589),(1833,8322318400),(1834,436896996973273113),(1839,15200626083972602404881),(1841,508963389251969097),(1850,1000352269977598010409147957277),(1851,8265145769249046364316),(1852,119687825583426245176467500),(1856,60480052248614),(1866,53198602834803988945272968),(1869,72544035363752132389445656),(1875,824246703410585736),(1879,8486204919017993150497),(1880,62129588387888),(1882,14093821435702678134815),(1883,10469416988),(1884,3468379739159299039239),(1886,12986944719391476154397),(1887,1441187618040913952),(1888,7379517332449589927959),(1893,15089733919008555704326),(1894,194071386447966),(1899,2150098845719558013830939430526982),(1902,12618036868861837647879),(1905,31133308234798268361678855),(1908,495231025639410751768709570585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c47083cb038d 0x5ac286406d8bf6 0x35c42bc80cb023a 0x16dc030821f15d6) (w 0x49c0e8406189e2 0xca43ac8447117e 0x23b446b88fb043e 0x133c036804900c2)) (q (w 0x5843fc40618a2e 0x379c4018d6b02da 0x1de2788a0d1ae2 0x23ec0b081d10eb1) (w 0x1ac03b88d702fa 0xc03080e701e2 0x12402984cf00da 0x296432c8517002a))) (q (q (w 0x99c52e8015080a 0x8b40af8214802b 0xf2c01f882d1012 0xc48a861b0286) (w 0x14e33f88d51236 0xc10a83bf008d 0x9cc1bb882c808f 0x2454023816302c2)) (q (w 0x11e33f88d50006 0x246c02380531179 0x260400a87e5039e 0x2ea45cf4015802a) (w 0x186c2788299086a 0x14e00a8a70808f 0x5602980150709 0x272029c6551249)))) (q (q (q (w 0x3142030c19103fe 0x2e7c413876f0f42 0xc245a78435029e 0xc82035c61b0012) (w 0x1840a788270292 0x2445b806b0b0e 0x161c030406b8c36 0x11c4124061969e)) (q (w 0x53c0aa806b02da 0x88452c84cf00c2 0x36402484f11b3e 0x1fe2023c0150122) (w 0x6440a78a31021e 0xfc1218e090326 0x5b458b861b0796 0x36400481a5168e))) (q (q (w 0x1a201fc4cf0122 0x54024803f0cb2 0x243438047037e 0x22fa00ac585002a) (w 0x38400a403f80d2 0x196401f40159472 0x561338014808f 0x12640c82a51079)) (q (w 0x310c13980ff00a1 0x52028c4f11436 0x195c7294061816e 0x35f2035c65300d3) (w 0x14b429584350b0e 0xb7c66240778c36 0x2542048c00314b2 0x195c491883500a2))))) (q (q (q (q (w 0xc5c01086530cb2 0x8b4024409b8442 0x542788ca9044e 0x2c5c04d81bf02ee) (w 0x1ac00a80610122 0x24fc04c88328093 0x16c001809500a2 0x54030806b0092)) (q (w 0x2a4a028c049070a 0x5402887eb012a 0x2540df40518092 0x12400a8051128a) (w 0x1edc45989668093 0x165c1078b0a80a3 0x18616f8b1680b7 0x1ae1fd81d10e19))) (q (q (w 0x82c5114091862e 0xe440354099829e 0x1840d981ff0132 0x2dc1108317029e) (w 0x8441240618126 0x841058e0880d7 0x7fc048839102aa 0x18403581550366)) (q (w 0x2dc11082df062e 0x25402340618126 0x24c11082df1186 0x540248061016e) (w 0x19f400b880e808f 0x2441c9839112ca 0x11c0aa81b303fe 0x88404980b700c2)))) (q (q (q (w 0x19ec52c80150092 0xa94409401583d6 0x11046bf4017906e 0x87c4cb40478b1e) (w 0xb0426389c48093 0x120c644868880c3 0x87c2c78c9f0306 0x1ae5a9812d01e2)) (q (w 0x2464f88b051561 0x24e10c89cd1ab1 0x270a04ac58f0499 0x41c08b40998796) (w 0x8642ae89b68137 0x204c7318808813b 0x3b043f240b59032 0x1ef2065ce63126e))) (q (q (w 0x1f343e387c31cc6 0x398c3f240d78f82 0x1ac46340e18fea 0x129412688c9117a) (w 0x2543ee40eb8b1e 0x3ae05a877f01d6 0x24fc07ac27f1185 0x3ac0a8891111b6)) (q (w 0x3ae0018015004a 0x322070c0e10fdd 0x156c0dc8a990c92 0x254c4ab87cb00ce) (w 0x19e1c8800311fa 0x398c482895b00d5 0x4d4096812700ce 0x147a033c58f0092)))))) (q (q (q (q (q (w 0xd240c18ce9003e 0x22c450c86c10eb2 0x3c41c881fb14ca 0x246c2c78049025a) (w 0x19c4748917122a 0xc3bf80e10006 0xe440d580ae803f 0x19c74d404991b6)) (q (w 0x7c07540678006 0x7fc00180b50cfe 0x3aa064c015004a 0x203c078867f0092) (w 0x3240a889451222 0x258a064c015004a 0x275c00186530c02 0x3241c280e1802a))) (q (q (w 0x8ac04b80d68193 0xe442c78e63002e 0xc05a80090efe 0x32400a80a700fe) (w 0x8ac39f80d6812f 0x163c04b8957107a 0x2d4004877f054a 0x5406480a700fe)) (q (w 0x2aa406b40978006 0x246c416861b0456 0x1dfc1528097122a 0x1fc05a80090b1e) (w 0x5406480a70006 0x19c33f88de812f 0x1d943658d4d118e 0x398c267846f0b86)))) (q (q (q (w 0x54012858f0006 0x1ac33f88e480cf 0x255c482895b0fea 0x54012800300ce) (w 0x84c4fb8eae80cf 0x5401280b500ce 0x1b046a640678006 0x1f9410980cb117a)) (q (w 0x1ac33f801e80d7 0x245448d87e50426 0x5401280b500ce 0x26546a6401f8006) (w 0x230c33f804880cf 0x251421d80f100ce 0xc49f891102a2 0x26b2024c015004a))) (q (q (w 0x54440780490422 0x38400fc015003e 0x31200fc01f070a 0x24c463814d0f96) (w 0xc73184cf002e 0xe4400a80a70b1e 0x17401b8a6e802f 0x2544668ea705e6)) (q (w 0x255c5df892b107a 0x163c3bf82a5002e 0x29c07980090006 0x29c00180b5002a) (w 0x2540534017802a 0xefc5ec4037802a 0x3a9c04d80c504ee 0xdc45e8bfb029a))))) (q (q (q (q (w 0x24342c782a5105a 0x3cc00b89151236 0x243bf82190722 0xc00a80a7016a) (w 0x7c053807f01c2 0x1b8200bc015012e 0x31dc58b401f802a 0x1fc400488e0806f)) (q (w 0xf4c1cd82e48093 0x19e4379875907aa 0x4e4674405d9162 0x1743ac836301f6) (w 0x124458853d14ca 0x2dc16f827d094a 0xdc58b858f0442 0xde00b801f0b1e))) (q (q (w 0x2ec46683910131 0xde00f858f006e 0x1263fb800911cd 0x321c3ee8009116d) (w 0x6b405d858f016e 0x5c01b82130432 0x2446e4037803e 0x75c674405d8fda)) (q (w 0x2522033c6c10eb2 0x1c344cf858f16de 0xe4400186571832 0x1ae0348a59016e) (w 0x5243ef8e050f6d 0x86410b80490cfe 0x5c01b806b0426 0x98200bc653003e)))) (q (q (q (w 0x201434a806504ba 0x33cc3b08135011a 0x5c75b401f8b1e 0x5e32981250b0a) (w 0x24ea01bc0a70fd1 0x1dfc46d4049804a 0x23633f895880d7 0x1a52049c5db12c9)) (q (w 0x25d415b8c651626 0x1d943ac87170d96 0x87c2c78eb90b86 0xc4a988fd099e) (w 0x25e05b8914812b 0x20da04ac003012a 0x245411184cf0f5e 0x2b8406c80b70326))) (q (q (w 0x256404a87ef0216 0x2560d78003127e 0x3d204cce631471 0x25404c8911015e) (w 0x54024801700d2 0x12400b80950126 0x24e05b8069002a 0x35c00887991d69)) (q (w 0x88c11a861b105a 0x2b8408980d90326 0x12404a80030fca 0x540498151002e) (w 0x32242e1409980d2 0x2dc04c409b899e 0x5c02480951cc6 0x1a400a809302a2))))))) (q (q (q (q (q (q (w 0x88c0a281028133 0x2dc04d891c8177 0x2ec41f820f0b22 0x54404c87f70226) (w 0x12400b80950126 0x8e2049c069002a 0xf1460c8ba1071e 0x1c343c084cd079e)) (q (w 0x163c49b8adb143e 0x88410f83170c36 0x302c3d28d60812b 0x7c0b98ecb068e) (w 0x87c30d8adb026a 0x364a00fc3170b1e 0x163c758801f14ca 0x1241108095062e))) (q (q (w 0x16140348093002a 0x2561118bfa803f 0x70c6aa8837118e 0x380c46340998006) (w 0x5fc0fa814b106e 0x63204dcd9f0006 0x26441b81270446 0x42c04d89150386)) (q (w 0xc5c0d780030fde 0x26600b801502a2 0x22f441681130129 0x7d452e40958fca) (w 0x540a88021012a 0x26e00b82df062e 0x2094089814b1b3d 0x2540bf809b0fa6)))) (q (q (q (w 0xc5c00b82df0042 0x1a4049809902a2 0x398c00f80150092 0x54404980490132) (w 0x2cc40348015003e 0x7e19985be802f 0x71400b81ef1259 0x49452c80150092)) (q (w 0x5e0ae8022802b 0x862ac84c914d9 0x1f4a00ac6530029 0x1f9a034c8270012) (w 0x19ec00a403f807e 0x364c4bb8ab4802b 0x116463d4093881a 0x9d42de40958bfa))) (q (q (w 0x26621d89c71412 0xc492869f007d 0x5600a81ea8137 0x107a05dc0b70fc9) (w 0xc117814d1a26 0x129410983e6818b 0xb4c16b40c986b2 0x33b4249872e8197)) (q (w 0x35e10c8ebd187e 0x2432041c5750105 0x8a06cc90f038a 0xc442c40e182b6) (w 0x53c102800c8063 0x35c7248318801b 0x3c60aa842e81d7 0x76a079c8f71b15))))) (q (q (q (q (w 0x5422a40f5802a 0x3fe1fe891a81f7 0x98c61f8ebd01d5 0x1b8c38a876504a6) (w 0x1b1c36486cb133e 0x212c4ac40eb8d82 0x245477489108207 0x42e6738b22820f)) (q (w 0x49c0758c3911c9 0x2d4109897105f6 0x233441e82d508aa 0x2f941248093012a) (w 0xc22f82cb0876 0x24e00a858f00e2 0xc22f835b17e9 0xbea04ac4cf00e2))) (q (q (w 0x115475785c312d6 0x18c41b8095118e 0x163c0498957099e 0x18e00a80710006) (w 0x3c2049c39901ed 0x2cf204ac0150232 0x1a7c6a787e51c12 0x359432040b584fa)) (q (w 0x2d43f787c7046a 0xf2c00181af023e 0x1e94382858f0452 0x202205ac0151b2a) (w 0x28f2075c69f0126 0x2d4075881317fa 0x19846ca87a50e2e 0x96447140b58006)))) (q (q (q (w 0x11cc422838d1386 0x844b886270e5e 0x163c46982571672 0x8621d8071043e) (w 0x8c11b81530a59 0x3c610c881281d7 0x752076cc4101d9 0x154c07640f78412)) (q (w 0x1c4438a86c51392 0x71402440ed843e 0x68419b8686821f 0x541364113802a) (w 0x47600a82b8822f 0xb1a096c01507bd 0x5408f4135802a 0x41600a8104823f))) (q (q (w 0x452086c0150219 0x540904115802a 0x4e600a82d48243 0xcda0a1c0150621) (w 0x5419d4145802a 0x53600a89fe8293 0x9920a9c0150679 0x541a64163802a)) (q (w 0x5ce00a82a682d7 0xd4a0bbc01506a1 0x540e6417d802a 0x60e00a837082ff) (w 0xe220c8c01506fd 0x541d241a5802a 0x6ce00a82ba8357 0x6c20dcc0150529)))))) (q (q (q (q (q (w 0x541db41b1802a 0x70e00a83b8837f 0xdf20e6c01505b9 0x541dd41cf802a) (w 0x75600a83dc83a3 0xfca0ebc01507c1 0x5420941db802a 0x7be00a841c83d7)) (q (w 0x10a20fac0150841 0x5421741fb802a 0x82600a8444840b 0x115a105c01508a5) (w 0x5417d420f802a 0x88600a825e842f 0x1212113c01508c9 0x542444229802a))) (q (q (w 0x8e600a8494845b 0xdba121c0150955 0x5425a4247802a 0x6de00a81b68497) (w 0x2f2126c015097d 0x540c340bd802a 0x30600a80c0830f 0x7ca129c0150605)) (q (w 0x5414b41f3802a 0x96600a82c884af 0x42212ec0150975 0x5411d4109802a) (w 0x44600a81108477 0x4fa08cc0150231 0x540d0413f802a 0x97e00a84b88343)))) (q (q (q (w 0xa4a08dc0150235 0x5423a4261802a 0x6600a801884c7 0x112132c015092d) (w 0x5405f4045802a 0x1600a8004817f 0x7f2055c0150155 0x5407141fd802a)) (q (w 0x22600a808881c7 0x37a0fcc01503f1 0x5410d40df802a 0x51e00a81468437) (w 0x6d2019c0150065 0x540b341b5802a 0x4ae00a812a82cf 0x63200ac01502e9))) (q (q (w 0x73402c8023020a 0x46c01140e581ca 0xe2c0ca80d08237 0x15440cb853681a3) (w 0x120c73c41758b36 0x4a401688730096 0x1c0c4be86c90e1a 0x81c1e481e11576)) (q (w 0xc5c02f402d825e 0x17e1df8a288097 0x235c472867b05c5 0x2d7c01580308253) (w 0x47c2788cc902f6 0x371c0068cc88063 0x4640bb812b029e 0x4196400d89e2))))) (q (q (q (q (w 0x7dc37486490302 0x1b2c61a8c731c92 0xe2c4f982d30e0a 0x3922000c3cb07ea) (w 0x43b280d718e6 0xf2c10f83f513e6 0x3bc03e889a8003 0x1f64e480c91d7a)) (q (w 0x32608681210045 0x3be09080bf0239 0x8c086815b048d 0x43609c814701de) (w 0x1b0418682830185 0x37e45148e810e1a 0x35a08ec3cb0c36 0x87c73a80c312d6))) (q (q (w 0x1b1461a807c8187 0x1c34388871512fa 0x1d7409984c480fb 0x39d418680d70186) (w 0x87c1e5807d13e6 0x694088818a8187 0x70206bc223029e 0x76c09a83810156)) (q (w 0x2ae0fc8023020a 0x38c22680a1036d 0x91c05e852e8143 0x4ae05f8134820b) (w 0x48409541338046 0x97c099412b8046 0x4ae11c812a8267 0x382084c1090235)))) (q (q (q (w 0x4240b58205017e 0x193c02440bf828e 0x7c40b140e19262 0xdac01a80c88237) (w 0x5de1fe868682b7 0x12a436889d31059 0x48c3d2815f0b26 0xe2c5cf8db70256)) (q (w 0x272c5d48387072a 0xf2c30d8215024e 0x245c07f89151012 0x30c400187e5117a) (w 0x9407d80f5016e 0x10c40af85a481ff 0x3524697821d0496 0x1f4a091c4f1141a))) (q (q (w 0x20c0b6812b0072 0x133c09185490cd6 0xc3f787f5042a 0x48e05b80f507fa) (w 0x1f41f387a30001 0x57c10a895b1032 0x39c06484310b4a 0x28346a48d2f043a)) (q (w 0x61e580b709e2 0x74441c80c31079 0x4ac11680391ad6 0x152433580830352) (w 0xe605b84f107fa 0x254c4ab80c31025 0xf2c09180390002 0x3d461883fd0006)))))))) (q (q (q (q (q (q (q (w 0x19ac095400181f6 0x231a01ccd8d043a 0x3fc00088cd1c4e 0x3ec1fe80031862) (w 0xe42c384a501ea 0x2bac7134001804a 0x237c3ef88d511ca 0x2dc01c85870002)) (q (w 0xc08680fb01ea 0x60bb802507fa 0x242a01cc1110089 0xc1c02a8079044a) (w 0x138467888350f8a 0xe43f6821f01ee 0x51446281330796 0x252430d820f017e))) (q (q (w 0x2dc48984cf0006 0x1ca02ac3fd129e 0x119c282843f003a 0x106c0ac86a51aa6) (w 0x1fcc31b86130dda 0x1a6c4cf87430f0a 0x1d6c3ac875d0ebe 0x171418d830d0626)) (q (w 0x204410c855719fa 0x244c30d84cf00aa 0x23744918949129e 0x2dc33080031296) (w 0x4661801d87fa 0x1560bb8025016e 0x19541aa860b038d 0x34c3ac40738cc2)))) (q (q (q (w 0x1cc02b8a9d0366 0x1b46b183130b16 0x154267825119e2 0x1a3c30d8e810502) (w 0x12940d786610796 0x4cc01c83eb043e 0x7405f8145041e 0x5dc01283fd0002)) (q (w 0x9405f801d19b6 0x294202bc00102ee 0x12bc25881e70462 0x89405281c31686) (w 0x57c3e3830700f2 0x3b441b84cb13e6 0x87c26780c70282 0x24544ab89250796))) (q (q (w 0x15c4a988c70fde 0xe405f84a50006 0x51410783fd0266 0x40bb8025016e) (w 0x94000801d0c22 0x53c5a5403982ee 0x2804068882e80af 0x1db43df843900ae)) (q (w 0x1e743cf831b0626 0x2dcc5098cab0502 0x156c2a783cb0c36 0x37e472f87be80e7) (w 0x5b202bc61b00ae 0x15c417859700e6 0x19541e584cf1016 0x195401f40578816))))) (q (q (q (q (w 0xff4347808900ae 0x154267806d07d6 0x400e83fd0d1e 0x14c01c8177004a) (w 0x94000801d0006 0x58408d405582ee 0x2dc661405781be 0x30c02b88be80e7)) (q (w 0x133c120880b105e 0x21432a8003016e 0x1a3c03984cf00da 0x941fe801d043e) (w 0x74001805500a6 0xe40bb80250002 0x94000801d0c22 0x3d40d1400182ee))) (q (q (w 0x24f407d8382803b 0x43408e88c28073 0xc49f894111ea 0xff44a280b71222) (w 0xe40b2880f0fd6 0x24f41c188db003a 0x60bb80250002 0x7610e85830079)) (q (w 0x96278811f1991 0x82409980070ed2 0x434180b70342 0x16940af8076800f) (w 0x352469780c90862 0xe600e84f1141a 0xe42a48ecd1231 0x260465b801d0b0e)))) (q (q (q (w 0x40dd80b70006 0x19fc03a8769000e 0x3462000c0e10002 0x8b2003c4f10322) (w 0xac3f281930392 0x96400380250372 0x1e2788001023e 0x1fbc3e880930fb9)) (q (w 0xe60dc87df04a6 0x3d42f981b90fe9 0xf60de80011a32 0x2541e380931179) (w 0x20240dc87e501ea 0x1c01e88d5122a 0x1e0008003037a 0x1f7c3ee803b1395))) (q (q (w 0x72401881930372 0x8b4343863f070e 0xcc0158d6b024e 0x64412c802502f6) (w 0x117c2788001023e 0x160c6da4025800e 0x2a006c00d03de 0xe4005c1390066)) (q (w 0x4001801d001a 0xc01280a90356 0x36003845f0002 0x117c0068683175d) (w 0x1e0008003000e 0x49c21a832506c9 0x3613e852b0a52 0x954459827d01e5)))))) (q (q (q (q (q (w 0x82c41e8235119a 0x1fd406b81f303f6 0x17cc0d389570372 0x7600080031a32) (w 0x8dc0c28d5b0a81 0x192c0e7812d0046 0x185a006c265001a 0x73c09a8c0d022e)) (q (w 0x13dc0134025822a 0x8c21980eb041a 0x342d28e77004a 0x1c51b838704ca) (w 0x1fd40f988190432 0x255c13e83cb0372 0x3600080030be6 0x8ac459823d07f1))) (q (q (w 0x255c34383cb001a 0x7cc40c82190006 0x17cc47281b90fea 0x662006c001003a) (w 0x7940a9801d96f6 0x2840bf8025822a 0x55400a80e303d6 0x7cc00688cd0272)) (q (w 0x17cc34381b90fea 0x554102400d8002 0x1c00686bc804f 0x4441118d08801b) (w 0xc60dc82da8057 0x2ebc33d813104a5 0xce0b7845f0006 0x8140c18b3f0311)))) (q (q (q (w 0xc201cc203036e 0x1c000800d0066 0x3400482da801b 0x1e00081b9000e) (w 0x193c006c67b128d 0x1e0038945127a 0xc63ef82df0fdd 0x14a4225862d0165)) (q (w 0x6740e0818f033e 0x75411a81170052 0x192c0a181710046 0xfa40f9820b041e) (w 0x1a1c089812d008a 0xc4088802b175e 0x18c4000800306b2 0x9143da4033800e))) (q (q (w 0x231c2cb83d1046a 0x9c41281f3116e 0xc088802b175e 0x2c1f5402b8c62) (w 0xac3f687dd001e 0x6e400380010066 0x8ac028402b8002 0xf5c51288270f02)) (q (w 0x186c13e8665180a 0x4540c740338c62 0x38840b4823708da 0x2c2c41b8587029e) (w 0x7fc01981ad00b6 0xc0188baf03e6 0x5d4500403b8c62 0x13341ca838b04f2))))) (q (q (q (q (w 0x26cc5d1879d0942 0xf4467c88a502da 0x20041ae88250b2e 0x161c191403d862e) (w 0x5405081b7077e 0x161c710404582aa 0x27245cf8543086a 0x443c08789144a)) (q (w 0x66c01e822b0f6a 0xd7440081ff0c36 0x3d401f8045116e 0xc5d7868703e6) (w 0xec205802b0c62 0xe2008c001000e 0x1f74007800b049e 0xac00180110fbe))) (q (q (w 0x4600080070076 0x4140bf8025083d 0x5407180270d0e 0x1fbc463813902aa) (w 0x4001803b0022 0x40dc80070c62 0x19fc32782528023 0x441f781b900ba)) (q (w 0x86c41940118002 0xb7c46180050096 0x24fc0038001062e 0x352003c0030022) (w 0x24f400388db0cfe 0x6e43f440078022 0x1c4978001014e 0xd40bf812a8003)))) (q (q (q (w 0x78c04c400781ba 0x5fc0c78127009e 0x2b4026891b0172 0x93401180b7044e) (w 0x524114813f0c96 0x246a008c00312ae 0x49c70b818f011e 0x15242df8d450eb2)) (q (w 0x53440c82190022 0xff44ab88e50fea 0xc2c7825301f6 0xd640008517021e) (w 0x9608188e68023 0x19ec4ab884b11c9 0xc0008011004a 0x961fe892a8023))) (q (q (w 0x428b810f0022 0x6d405b81fc8023 0xfc1fe87f5119a 0x1ac402081de8057) (w 0x1d2c23986d1006b 0x1bc66684c905de 0x20f44e38a090a42 0x7c409385df04a2)) (q (w 0x2efc1b3836b077e 0x1c06f88191236 0x3ec10f8139016e 0x255c4728963119a) (w 0x163c1fe890512b6 0x43c008802b0006 0x43c01280010a2e 0x5da008c0010a2e))))))) (q (q (q (q (q (q (w 0x272008c0110cc2 0x252440889130876 0x49c68040258c9e 0xe612d86290057) (w 0xae28a802b031d 0x71400f8aa50e65 0x118a00fc21f1bba 0x163c187839508ee)) (q (w 0x302400f403b843e 0xef44cf86c51392 0x3afc38687110e2a 0x163c0748cad0dd2) (w 0x206200fc03b043e 0x5f40cc403d8cf6 0x18a4287864b049a 0x10633d87f4807f))) (q (q (w 0x52c12140458232 0x19ec4ab843d119a 0x17442c7803f0072 0xf402082190006) (w 0x2a201cc04501f6 0x412980390006 0x19ac09f40398022 0x5ac0be812d0332)) (q (w 0x377426b403d8272 0x267c3b28a5f1812 0x1b04365829100ca 0x7c3d68aa5155a) (w 0x39c0908263077e 0x3b8c07488cd007a 0x258c07d88191096 0x17cc482895b12ae)))) (q (q (q (w 0xc2c7851708be 0x41a020c21f02de 0x41ac81370216 0x327c10b4045843e) (w 0x247412480710032 0xc2c78959119e 0x18c48d404b843e 0x104022804b0cf6)) (q (w 0x44000803902de 0x19ec47340398006 0x346201cc03911ca 0x11601c80418cc2) (w 0xaa025c0b50001 0x126c0fe8c8b030e 0x2e9409c80050182 0x12c52281190356))) (q (q (w 0x44000858f008a 0x84463402b8072 0x395425288bd1192 0x962c78024808b) (w 0x1f243e387b90041 0xbd417f8e950f7a 0xa404883bf06ce 0x49c4e18b7d005e)) (q (w 0x5f410283870332 0x47c0fa81b1025a 0x1040228139004a 0x145c015816f043e) (w 0xc00880010b1e 0x8601c81cb0072 0x9628b810f174d 0x3f404d8be5117d))))) (q (q (q (q (w 0x43c1ce802501b2 0x4401081310a2e 0x6f401081290002 0x36c00d8e2a8023) (w 0x44000858f043e 0x1d1476e401b8796 0x2e8c50982850f3e 0x9600180968043)) (q (w 0xa616f80f11615 0xcc1eb80e500d1 0xa446f806b04fa 0x20b409380348053) (w 0x86411d818f19d2 0x245c40487bd0112 0x18c407d8119016e 0x1e943ac86d10176))) (q (q (w 0x11c26e8aa90502 0x398c30d8b731426 0xd6425280010b1e 0x63a015c3cb0022) (w 0x133c04485c3027a 0x204c08c8219004a 0x42c7802b0fde 0x9600880fb0006)) (q (w 0x94015c0b700d5 0x44318800104a6 0x6c01540258006 0x443188001004a) (w 0x3ec01440258006 0x42c782530062 0x9400180110c62 0x6c17388de8053)))) (q (q (q (w 0x4400080250052 0x398c489401b8006 0x960018949016e 0x22f4014c1b503f9) (w 0x231a017c0bb016e 0x117c73187ef0052 0x1172014c003005e 0x1e941ca82790da2)) (q (w 0xf4467c8bdb1746 0x8ec0c78825024e 0x133426a87b500f6 0x152404181d3093e) (w 0x398c10c88bd007e 0x23244638801062e 0x163c08c803d116e 0xbe31880fb0006))) (q (q (w 0xdac0a9815d0039 0x2e8c5ec8275070e 0x4840648263077e 0x1fbc0b38139007a) (w 0x145c01787df0fba 0xa420580030b1e 0x77a00ec2530c62 0x1e9401086d105da)) (q (w 0x2e8c50980190db6 0xefc0f8812719d2 0x22c41b3836b0eb2 0x202409c800701be) (w 0x3ec05b88bd122e 0x163c6bf840f1cc6 0xc01580008043 0x7c43d780188053)))))) (q (q (q (q (q (w 0x37c48a8367099e 0x231c05b8139000e 0x2bac01480210006 0x74318868701f6) (w 0x1e00080110036 0x163c01d81791371 0xf40df80c88033 0xf3c1e280191002)) (q (w 0xc5c7588a1f077e 0x19a00cc0fb0b1e 0x200c01e88b101ce 0x103c00c88e1116e) (w 0x163c30d80611afe 0x2a9200cc0fb15d6 0xefc00f83f9160a 0xf4074812104c6))) (q (q (w 0x254c47e8813062e 0x145c00c88df118e 0x2bac0b780030b1e 0x1c00e863101f6) (w 0x18c4000801b0d0e 0x198434340078022 0x1e0088631000e 0xe7473180b701b1)) (q (w 0x428b8011021e 0x32c0d94019800e 0xf3c1e28c19050e 0x287c38687590f02) (w 0x22fc00280611162 0x2ef400c8101062e 0x235c49388ed073a 0x42c78517021e)))) (q (q (q (w 0x1c00180110c62 0x6400381308033 0x6633f8252800f 0x19fc73180b71239) (w 0x440008003011a 0x268c565401b800e 0x232c36087591602 0x129409b858f01d2)) (q (w 0x3ec409821306b2 0x6c173895912a6 0x4400380190006 0xb84009401d8002) (w 0xffc0f6840102a6 0x8a401181bf03ae 0x336426085491bda 0x84c6ce85c30b7e))) (q (q (w 0x2ebc21a881b0eb2 0x233c6bf82571162 0xc318858f12b2 0x6c00e867f0032) (w 0x4e00380110002 0x9200cc64f00b9 0xb9c201401b8c9e 0xfbc00c80030036)) (q (w 0x22c458f88108037 0x163c462894904ae 0xc00c801b0c9e 0xfbc00880010026) (w 0x19fc3b84011800e 0x440988011000e 0xa0476b81e8800f 0x1a746bc84430d82))))) (q (q (q (q (w 0x4609b843b1966 0x1c4a280070019 0x4405b8910801b 0x23d40a882df0796) (w 0xc49f85171282 0x3ec03f8165101e 0x1c0008947001a 0x48402f82628023)) (q (w 0x18c407d807f02ca 0x4446180af062e 0x145c4a38003127e 0xf4003800d0002) (w 0x251c00888c3015e 0x1c4d780070002 0x4e40ad82048003 0x24f43278000801b))) (q (q (w 0x600381a3000e 0x162003c94f0d02 0x460c68193010e 0x4e13081850a5d) (w 0x2c200cc1250001 0x1e00080070cfa 0x540718bcf0155 0x7ba004c009028e)) (q (w 0x4200dc11917c2 0x1a008c22f0232 0x76462894905be 0xc05b801f8c9e) (w 0x86000867d078e 0x2ebc044801b0261 0x18c433e83c70042 0x401b8003000e)))) (q (q (q (w 0x4a00dc001058a 0x245bd85c90332 0x31420f8115017a 0x55400a80e3004e) (w 0x291400081390006 0xdc00d867d0086 0x3e2004c3ef0002 0x1c40889490732)) (q (w 0x4e00082210c9e 0x22fc1ce812f03b9 0x244a00ac3d1000e 0x12944a588c5005a) (w 0x1c00980150caa 0x2dc00480190006 0xe6409389ca8027 0x28c4088b4f0422))) (q (q (w 0x41108009118a 0x4c400980190c9e 0x64001801f0032 0xfbc08681308013) (w 0x2c09840138032 0x640048013001e 0x24c432780490013 0x6400081d90012)) (q (w 0x2e001801c8013 0x8fc067808b0199 0x77c18387c5013e 0x80409d8be30102) (w 0x204441a83990b3e 0x24119825d0022 0x263c3d286d10e2e 0x2524000867d0086))))))))) (q (q (q (w 0x3e00383cb0006 0x1c140078d870fd9 0x2524005898f0f4a 0x1c46280030796) (w 0x19f4000400b8012 0x2594327800a801f 0x2e00085b7001e 0x2e00581310031)) (q (w 0x1a1400581cb0031 0x1a14000400b8002 0x252462e89128003 0x193c0018009000e) (w 0x5a007c019016e 0x3bc05b800d0356 0x4c4007800b0272 0x28d40b5400d8032))) (q (q (w 0x2c8460c81090e22 0x55c0118173070e 0x9d40c48b97106a 0xefc0b181bf06ce) (w 0x198400181391452 0x1c18b89e707de 0x1400c8009001a 0x6400184030016)) (q (w 0xc00081ca8007 0x32 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h92 h108 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2696160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3945,(R u1 Z3 1),(R u1 Z3 1)⟩,Z780,(R u128 Z1642 128),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z178,Z4019,Z178,Z178⟩,Z954,(R u101 Z1896 101),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,(R u85 Z1169 85),Z2135,Z3577⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1487 85),Z2378,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z797,Z1726,(R u63 Z2814 63)⟩,⟨⟨(R Z323 u5 5),Z4037,(R Z323 u5 5),(R Z323 u5 5)⟩,Z989,(R u37 Z1959 37),Z3339⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,Z1213,(R (R Z2195 u44 44) u59 59),Z3649⟩,⟨Z648,Z1529,Z2409,Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3981,(R u1 Z100 1),(R u1 Z100 1)⟩,Z822,Z1782,(R u121 Z2939 121)⟩,⟨⟨Z392,Z4055,Z392,Z392⟩,(R u85 Z1064 85),Z2011,Z3432⟩,⟨⟨Z534,Z4135,Z534,Z534⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3715⟩,⟨Z708,Z1554,(R Z2459 u64 64),Z3908⟩⟩,⟨⟨⟨Z150,Z3998,Z150,Z150⟩,Z899,(R (R Z1839 u44 44) u52 52),Z3158⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1108 85),Z2054,Z3510⟩,⟨⟨Z557,Z4159,Z557,Z557⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2354,Z3762⟩,⟨Z754,Z1587,(R (R Z2619 u52 52) u59 59),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3949,(R u65 Z21 65),(R u65 Z21 65)⟩,Z784,(R Z1653 u92 92),Z2764⟩,⟨⟨Z182,Z4023,Z182,Z182⟩,Z967,Z1905,Z3317⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,Z1187,Z2152,Z3602⟩,⟨(R Z612 u92 92),Z1501,Z2383,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,Z807,Z1737,Z2829⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1971 37),Z3372⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1219,(R (R Z2217 u108 108) u123 123),Z3656⟩,⟨(R Z668 u69 69),Z1537,Z2417,Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z836 1) 21),Z1791,(R u121 Z2943 121)⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R u85 Z1069 85),Z2022,Z3437⟩,⟨⟨Z542,(R Z4141 u114 114),Z542,Z542⟩,(R (R Z1309 u25 25) u28 28),Z2329,Z3722⟩,⟨Z713,Z1559,(R u128 Z2471 128),Z3912⟩⟩,⟨⟨⟨Z157,(R Z4002 u114 114),Z157,Z157⟩,Z920,(R u116 Z1847 116),(R u128 Z3199 128)⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,(R u21 Z1131 21),Z2060,Z3521⟩,⟨Z561,(R (R Z1390 u92 92) u123 123),Z2362,Z3783⟩,⟨Z762,(R Z1602 u127 127),(R u116 Z2630 116),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3953 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z789,(R u101 (R u65 Z1692 65) 101),Z2777⟩,⟨⟨Z190,Z4027,Z190,Z190⟩,Z971,(R u101 Z1932 101),Z3322⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1195,(R (R Z2167 u108 108) u122 122),Z3616⟩,⟨(R (R Z616 u92 92) u108 108),Z1512,Z2389,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,(R Z1761 u114 114),Z2859⟩,⟨⟨Z344,Z4045,Z344,Z344⟩,(R u116 Z1028 116),(R u101 Z1986 101),Z3390⟩,⟨⟨Z519,(R Z4125 u114 114),Z519,Z519⟩,Z1228,(R Z2222 u123 123),Z3663⟩,⟨Z677,Z1542,(R Z2431 u127 127),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z873 65) 85),Z1808,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R u21 Z1077 21),Z2029,Z3467⟩,⟨⟨Z546,(R Z4146 u114 114),Z546,Z546⟩,(R (R Z1337 u92 92) u122 122),Z2336,Z3742⟩,⟨Z718,(R u63 Z1563 63),(R Z2537 u114 114),Z3918⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,(R Z932 u114 114),(R Z1866 u108 108),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,(R u21 Z1143 21),(R u121 Z2093 121),Z3546⟩,⟨Z566,(R u21 Z1455 21),Z2368,Z3791⟩,⟨Z768,(R Z1627 u28 28),(R u124 (R u116 Z2682 116) 124),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3957,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z793,Z1712,Z2806⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,Z982,(R u101 Z1938 101),Z3328⟩,⟨⟨Z501,Z4109,Z501,Z501⟩,Z1201,Z2188,Z3620⟩,⟨Z624,Z1516,(R u63 Z2394 63),Z3880⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,Z816,Z1771,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R u21 Z1048 21),(R u101 Z1997 101),Z3417⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3670⟩,⟨Z694,Z1546,Z2437,Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,Z895,Z1813,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1103 85),Z2044,Z3505⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1341,Z2343,Z3758⟩,⟨Z723,Z1580,Z2613,Z3922⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,Z943,(R u101 Z1891 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z475,(R Z4087 u114 114),Z475,Z475⟩,(R u85 Z1158 85),(R u121 Z2106 121),Z3569⟩,⟨(R Z586 u28 28),(R u85 Z1478 85),Z2374,Z3821⟩,⟨Z774,(R (R Z1631 u28 28) u64 64),(R u116 (R Z2696 u114 114) 116),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,Z781,Z1646,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z179,Z4020,Z179,Z179⟩,Z956,(R u101 Z1898 101),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,(R u85 Z1170 85),(R u58 Z2136 58),Z3578⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1488 85),Z2379,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1727,(R u63 Z2815 63)⟩,⟨⟨(R Z326 u5 5),Z4038,(R Z326 u5 5),(R Z326 u5 5)⟩,Z995,(R u37 Z1961 37),Z3341⟩,⟨⟨Z506,(R Z4116 u114 114),Z506,Z506⟩,Z1214,(R (R Z2196 u41 41) u59 59),Z3651⟩,⟨Z651,Z1532,Z2412,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,Z826,Z1785,(R u121 Z2940 121)⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,(R u85 Z1065 85),Z2016,Z3433⟩,⟨⟨Z538,Z4136,Z538,Z538⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3716⟩,⟨Z709,Z1556,(R (R Z2460 u44 44) u64 64),Z3909⟩⟩,⟨⟨⟨Z151,Z3999,Z151,Z151⟩,Z901,(R (R Z1842 u44 44) u52 52),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1109 85),Z2055,Z3512⟩,⟨⟨Z558,Z4163,Z558,Z558⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2356,Z3763⟩,⟨Z756,Z1591,(R u116 Z2621 116),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,Z785,Z1659,Z2765⟩,⟨⟨Z184,Z4024,Z184,Z184⟩,Z968,(R u37 Z1907 37),Z3318⟩,⟨⟨Z492,Z4100,Z492,Z492⟩,Z1189,Z2161,Z3613⟩,⟨(R Z613 u108 108),Z1503,(R u63 Z2385 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,Z1749,Z2851⟩,⟨⟨Z334,(R Z4042 u114 114),Z334,Z334⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1972 37),Z3378⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,Z1220,(R (R Z2219 u108 108) u123 123),Z3658⟩,⟨(R Z669 u69 69),Z1538,Z2421,Z3897⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z842 1) 21),Z1796,(R u121 Z2944 121)⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,(R u85 Z1073 85),Z2023,Z3439⟩,⟨⟨Z543,(R Z4142 u114 114),Z543,Z543⟩,Z1319,Z2330,Z3724⟩,⟨Z714,(R u63 Z1560 63),(R u128 Z2475 128),Z3913⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z923,(R u116 Z1850 116),(R u128 Z3200 128)⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,(R u21 Z1133 21),Z2061,Z3522⟩,⟨Z562,(R (R Z1391 u92 92) u123 123),Z2365,Z3784⟩,⟨Z764,(R Z1603 u127 127),(R Z2646 u123 123),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,Z790,(R u101 (R u65 Z1698 65) 101),Z2778⟩,⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,Z979,(R u101 Z1933 101),Z3323⟩,⟨⟨Z498,(R Z4106 u114 114),Z498,Z498⟩,Z1197,(R Z2168 u122 122),Z3617⟩,⟨(R (R Z617 u92 92) u108 108),Z1513,(R u63 Z2390 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,(R Z1763 u114 114),Z2862⟩,⟨⟨(R Z348 u69 69),Z4046,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u116 Z1031 116),(R u101 Z1987 101),Z3395⟩,⟨⟨Z520,Z4126,Z520,Z520⟩,Z1230,(R u37 Z2278 37),Z3665⟩,⟨Z678,Z1543,(R Z2432 u127 127),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R u65 Z875 65) 85),Z1809,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),Z2030,Z3488⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,(R (R Z1338 u92 92) u122 122),Z2340,Z3746⟩,⟨Z719,(R u63 Z1566 63),Z2560,Z3919⟩⟩,⟨⟨⟨Z162,Z4008,Z162,Z162⟩,(R Z933 u114 114),(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,(R u21 Z1144 21),(R u121 Z2096 121),Z3563⟩,⟨Z567,(R u21 Z1461 21),Z2370,Z3792⟩,⟨Z769,(R (R Z1628 u28 28) u64 64),(R u124 (R u116 Z2690 116) 124),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,Z794,Z1723,(R u63 Z2811 63)⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,Z983,(R u101 Z1940 101),Z3333⟩,⟨⟨Z502,Z4110,Z502,Z502⟩,Z1202,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3632⟩,⟨Z625,Z1517,(R u63 Z2398 63),Z3881⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,Z818,Z1773,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z377,Z4052,Z377,Z377⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3424⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u121 Z1268 121),(R u101 Z2307 101),Z3680⟩,⟨Z702,Z1547,(R (R Z2456 u44 44) u64 64),Z3905⟩⟩,⟨⟨⟨Z139,Z3995,Z139,Z139⟩,Z896,Z1814,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1104 85),Z2046,Z3506⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,Z1358,Z2344,Z3759⟩,⟨Z724,Z1582,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3923⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,Z944,(R u101 Z1892 101),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z476,(R Z4088 u114 114),Z476,Z476⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z3570⟩,⟨(R Z587 u44 44),(R u85 Z1481 85),Z2375,Z3823⟩,⟨Z775,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z782,(R u128 Z1647 128),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z180,Z4021,Z180,Z180⟩,Z957,(R u101 Z1901 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1180,(R (R Z2139 u41 41) u44 44),Z3579⟩,⟨Z592,Z1496,Z2381,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,Z805,Z1728,(R u63 Z2823 63)⟩,⟨⟨Z331,Z4039,Z331,Z331⟩,Z1001,(R u37 Z1969 37),Z3357⟩,⟨⟨Z507,Z4117,Z507,Z507⟩,Z1216,Z2211,Z3652⟩,⟨Z656,Z1533,Z2413,Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z827,Z1787,(R u121 Z2941 121)⟩,⟨⟨Z400,(R Z4057 u114 114),Z400,Z400⟩,(R u85 Z1066 85),Z2017,Z3434⟩,⟨⟨Z539,Z4137,Z539,Z539⟩,Z1288,(R u101 Z2317 101),Z3719⟩,⟨Z711,(R u63 Z1557 63),(R (R Z2461 u44 44) u64 64),(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z155,Z4000,Z155,Z155⟩,Z906,(R (R Z1843 u44 44) u52 52),(R u128 Z3187 128)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1129,Z2057,Z3514⟩,⟨Z559,(R (R Z1366 u28 28) u59 59),Z2359,Z3764⟩,⟨Z760,Z1596,(R u116 Z2623 116),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3951,(R u65 Z23 65),(R u65 Z23 65)⟩,Z786,(R u37 (R u1 Z1666 1) 37),Z2766⟩,⟨⟨Z185,Z4025,Z185,Z185⟩,Z969,(R u37 Z1910 37),Z3319⟩,⟨⟨Z495,Z4103,Z495,Z495⟩,Z1191,(R (R Z2164 u108 108) u122 122),Z3614⟩,⟨(R (R Z614 u92 92) u108 108),Z1504,Z2387,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,Z1753,(R Z2853 u127 127)⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,(R (R Z1015 u28 28) u52 52),Z1983,Z3384⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,Z1222,(R (R Z2220 u108 108) u123 123),Z3660⟩,⟨(R Z670 u69 69),Z1539,Z2426,Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R u65 Z862 65) 85),Z1799,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,(R u85 (R Z1075 u69 69) 85),Z2025,Z3458⟩,⟨⟨Z544,(R Z4143 u114 114),Z544,Z544⟩,Z1320,Z2332,Z3733⟩,⟨Z715,Z1561,(R u128 Z2477 128),Z3914⟩⟩,⟨⟨⟨Z159,Z4004,Z159,Z159⟩,Z926,(R u116 Z1854 116),(R Z3209 u122 122)⟩,⟨⟨Z463,Z4081,Z463,Z463⟩,(R u21 Z1141 21),Z2062,Z3524⟩,⟨Z564,(R (R Z1392 u92 92) u123 123),Z2366,Z3787⟩,⟨Z765,(R Z1604 u127 127),(R u124 (R u116 Z2678 116) 124),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R u101 (R u65 Z1703 65) 101),(R Z2801 u114 114)⟩,⟨⟨(R Z272 u5 5),Z4029,(R Z272 u5 5),(R Z272 u5 5)⟩,Z980,(R u101 Z1935 101),Z3325⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,Z1199,(R (R Z2169 u108 108) u122 122),Z3618⟩,⟨Z621,Z1514,Z2391,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3973 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z814,Z1765,Z2869⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1036 u92 92),(R u101 Z1988 101),Z3399⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,Z1233,(R u37 Z2285 37),Z3666⟩,⟨Z690,Z1544,(R Z2433 u127 127),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,Z883,Z1810,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u1 Z411 1),Z4067,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),Z2031,Z3500⟩,⟨⟨Z548,Z4149,Z548,Z548⟩,(R Z1339 u122 122),Z2341,Z3747⟩,⟨Z720,(R u63 Z1571 63),(R (R Z2564 u49 49) u52 52),Z3920⟩⟩,⟨⟨⟨Z163,Z4009,Z163,Z163⟩,Z936,(R u101 Z1889 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z473,Z4085,Z473,Z473⟩,(R u85 Z1156 85),(R u121 Z2100 121),Z3564⟩,⟨Z570,(R (R Z1470 u25 25) u61 61),Z2372,Z3816⟩,⟨Z771,(R (R Z1629 u28 28) u64 64),(R u124 (R u116 Z2691 116) 124),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z795,Z1724,Z2812⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z985,Z1957,Z3335⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,Z1203,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3644⟩,⟨Z645,Z1525,(R u63 Z2399 63),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3977,(R u1 Z91 1),(R u1 Z91 1)⟩,Z820,Z1774,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z378,Z4053,Z378,Z378⟩,(R u85 Z1060 85),(R u101 Z1999 101),Z3427⟩,⟨⟨Z532,(R Z4133 u114 114),Z532,Z532⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3689⟩,⟨Z705,Z1550,(R Z2457 u44 44),Z3906⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,Z897,Z1817,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z440 65),(R Z4071 u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1105 85),Z2050,Z3508⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,(R (R Z1362 u25 25) u28 28),Z2345,Z3760⟩,⟨Z747,Z1584,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3924⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,Z945,(R u101 Z1894 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,(R u85 Z1166 85),Z2112,Z3572⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1482 85),Z2376,Z3824⟩,⟨Z776,Z1634,(R u37 (R u21 Z2716 21) 37),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,Z783,(R u128 Z1648 128),Z2753⟩,⟨⟨Z181,Z4022,Z181,Z181⟩,Z962,(R u101 (R Z1904 u69 69) 101),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,Z1182,Z2148,Z3591⟩,⟨Z596,Z1500,Z2382,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,Z806,Z1732,(R u63 Z2824 63)⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1970 37),Z3359⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1218,Z2214,Z3654⟩,⟨(R Z665 u69 69),Z1536,Z2415,Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,Z830,Z1788,(R u121 Z2942 121)⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,(R u85 Z1068 85),Z2019,Z3436⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,Z1305,Z2325,Z3721⟩,⟨Z712,Z1558,(R u128 Z2464 128),Z3911⟩⟩,⟨⟨⟨Z156,(R Z4001 u114 114),Z156,Z156⟩,Z908,(R (R Z1844 u44 44) u52 52),(R u128 Z3188 128)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R u21 Z1130 21),Z2058,Z3515⟩,⟨Z560,(R (R Z1389 u92 92) u123 123),Z2361,Z3776⟩,⟨Z761,(R Z1601 u127 127),(R u116 Z2624 116),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,(R u37 (R u1 Z1672 1) 37),Z2773⟩,⟨⟨Z187,(R Z4026 u114 114),Z187,Z187⟩,Z970,(R u37 Z1913 37),Z3321⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,Z1193,(R (R Z2166 u108 108) u122 122),Z3615⟩,⟨(R (R Z615 u92 92) u108 108),Z1511,(R u63 Z2388 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,Z810,Z1756,(R Z2856 u127 127)⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,(R u116 Z1025 116),(R u101 Z1985 101),Z3388⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,Z1225,(R (R Z2221 u108 108) u123 123),Z3661⟩,⟨Z671,Z1540,(R Z2429 u127 127),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z868 65) 85),Z1800,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1076,Z2028,Z3460⟩,⟨⟨Z545,(R Z4144 u114 114),Z545,Z545⟩,(R (R Z1336 u92 92) u122 122),Z2333,Z3735⟩,⟨Z717,(R u63 Z1562 63),(R Z2483 u108 108),Z3916⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,(R Z931 u114 114),(R u116 Z1860 116),(R u63 Z3231 63)⟩,⟨⟨Z470,Z4082,Z470,Z470⟩,(R u21 Z1142 21),Z2063,Z3525⟩,⟨Z565,(R Z1393 u123 123),Z2367,Z3789⟩,⟨Z767,Z1606,(R u124 (R u116 Z2681 116) 124),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,(R u101 (R u65 Z1704 65) 101),(R Z2802 u114 114)⟩,⟨⟨Z284,Z4030,Z284,Z284⟩,Z981,(R u101 Z1936 101),Z3327⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,Z1200,Z2170,Z3619⟩,⟨Z622,Z1515,(R u63 Z2392 63),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,Z815,Z1770,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1995 101),Z3412⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,Z1234,(R (R Z2299 u41 41) u61 61),Z3668⟩,⟨Z692,Z1545,Z2435,Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,Z894,Z1811,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1085 21),Z2034,Z3501⟩,⟨⟨Z550,Z4150,Z550,Z550⟩,(R (R Z1340 u92 92) u122 122),Z2342,Z3756⟩,⟨Z722,(R u63 Z1572 63),Z2594,Z3921⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,Z941,(R u101 Z1890 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z474,Z4086,Z474,Z474⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3568⟩,⟨Z576,(R u85 Z1475 85),Z2373,Z3817⟩,⟨Z772,(R Z1630 u64 64),(R u124 (R u116 Z2693 116) 124),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3962,(R u1 Z38 1),(R u1 Z38 1)⟩,Z796,Z1725,Z2813⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,Z986,Z1958,Z3337⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,Z1205,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3645⟩,⟨Z647,Z1527,(R u63 Z2401 63),Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,Z821,Z1775,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z391,Z4054,Z391,Z391⟩,(R u85 Z1062 85),Z2009,Z3430⟩,⟨⟨Z533,Z4134,Z533,Z533⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3708⟩,⟨Z706,Z1553,(R (R Z2458 u44 44) u64 64),Z3907⟩⟩,⟨⟨⟨Z149,Z3997,Z149,Z149⟩,Z898,Z1818,(R Z3155 u127 127)⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1107 85),Z2052,Z3509⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2348,Z3761⟩,⟨Z749,Z1585,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3925⟩⟩,⟨⟨⟨Z176,Z4018,Z176,Z176⟩,Z953,(R u101 Z1895 101),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,(R u85 Z1167 85),Z2117,Z3575⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1484 85),Z2377,Z3825⟩,⟨Z777,(R u128 Z1636 128),(R u101 (R u85 Z2736 85) 101),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
