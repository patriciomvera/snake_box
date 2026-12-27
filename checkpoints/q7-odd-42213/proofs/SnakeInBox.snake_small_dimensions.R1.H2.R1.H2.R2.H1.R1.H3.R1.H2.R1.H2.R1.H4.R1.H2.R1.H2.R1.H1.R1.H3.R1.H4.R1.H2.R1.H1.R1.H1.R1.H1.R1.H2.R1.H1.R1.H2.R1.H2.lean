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
private def s2693897 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12684992677) (lf 123710025195679) (lf 138548666662936)) (node (lf 1187857) (lf 106115557187741) (lf 7584211023) (lf 11274993704)) (node (lf 1261025489527685128) (lf 56630687948871) (lf 3547567) (lf 13422477384)) (node (lf 106113677910161) (lf 132506252353743) (lf 3514795) (lf 106113677910161))) (node (node (lf 13221568645) (lf 35737416572945) (lf 141302345375905) (lf 138548935098396)) (node (lf 15944596496389) (lf 1564735) (lf 9445818464107210014896) (lf 12080431156)) (node (lf 102815008776339) (lf 936859236700815496) (lf 3375401) (lf 819286)) (node (lf 1368227) (lf 120960574849172) (lf 3252619) (lf 1368227))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 1612349146650951718) (lf 11274616867)) (node (lf 86321931657349) (lf 11806208975238779502624) (lf 140754468831452) (lf 16107044918)) (node (lf 1302559) (lf 14832771277) (lf 3473719) (lf 876646)) (node (lf 56628540137479) (lf 68725987057749) (lf 9664118800) (lf 56628540137479))) (node (node (lf 110512261111941) (lf 170427993604118) (lf 131957033337000) (lf 819235)) (node (lf 47830433718279) (lf 565315) (lf 141304224555201) (lf 14228676692)) (node (lf 35736342732825) (lf 14966972615) (lf 3260747) (lf 35736342732825)) (node (lf 1044928033423917192) (lf 139103053717709) (lf 10939990040) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 1843297) (lf 10469425180)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 132507191861423) (lf 15771959336)) (node (lf 720660063086346376) (lf 113263053914246) (lf 3178773) (lf 13422649416)) (node (lf 106113677893785) (lf 132506252353741) (lf 3424615) (lf 106113677893785))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 9445746397716005126304) (lf 10603642910)) (node (lf 46730922074117) (lf 35738356211743) (lf 9445818463007429755056) (lf 138550545711156)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 3506473) (lf 16107044950)) (node (lf 55528894308389) (lf 188022797295638) (lf 3383707) (lf 55528894308389))) (node (node (lf 40134926016521) (lf 1482805) (lf 57731273498665) (lf 1335350)) (node (lf 117108257235077) (lf 1441187619047604256) (lf 1153060608667254972) (lf 116561118134336)) (node (lf 8191210140627843072142) (lf 15906611405) (lf 3408193) (lf 16107044971)) (node (lf 1384489) (lf 105181121517887267174711324) (lf 109960827043856) (lf 1384489))) (node (node (lf 110512261243017) (lf 12819325083) (lf 1958123) (lf 1925155)) (node (lf 47832446984199) (lf 1613893) (lf 1157563658807279808) (lf 15033983072)) (node (lf 53330676293661) (lf 62127843434569) (lf 3391829) (lf 53330676293661)) (node (lf 1433773) (lf 9298167940976811278492) (lf 105563317338136) (lf 1433773)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 12986944728738600452128) (lf 109961632350236)) (node (lf 10134659219) (lf 106115557073053) (lf 13577312605488510992464) (lf 105565196386356)) (node (lf 87971199090824) (lf 12101532526851584983048) (lf 3408153) (lf 14227783764)) (node (lf 106113677861009) (lf 132505178546321) (lf 3309933) (lf 106113677861009))) (node (node (lf 11208302727) (lf 132504104607919) (lf 13134568226422339960868) (lf 116558836432926)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 827477) (lf 13422362678)) (node (lf 88521223397525) (lf 1695939) (lf 3326251) (lf 15033262176)) (node (lf 774711505958748292) (lf 14967087323) (lf 3539327) (lf 774711505958748292))) (node (node (lf 110510650499207) (lf 12617949348) (lf 62129454227529) (lf 13422362659)) (node (lf 117110136348821) (lf 141300197728433) (lf 25636356158) (lf 12885737536)) (node (lf 35736342749213) (lf 7449747535) (lf 3522881) (lf 138554572243056)) (node (lf 10920940892388331929608) (lf 139103053766869) (lf 9664495632) (lf 10920940892388331929608))) (node (node (lf 918828892453732493) (lf 35738222026781) (lf 110016824881924623630434348) (lf 16912449571)) (node (lf 86871553228934) (lf 117111747322053) (lf 3252619) (lf 1597542)) (node (lf 53330676293649) (lf 62128917192781) (lf 3490135) (lf 53330676293649)) (node (lf 1925295) (lf 53332690001999) (lf 116558433779736) (lf 1925295)))) (node (node (node (lf 2483200005) (lf 35737416622121) (lf 141302345490641) (lf 10469802012)) (node (lf 1220629) (lf 139100905971885) (lf 13577312604388730732592) (lf 116560312827956)) (node (lf 87421711769747) (lf 110514274869385) (lf 3522841) (lf 15772319828)) (node (lf 8265006124671624773776) (lf 121510330671253) (lf 3441009) (lf 8265006124671624773776))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 1612349146718330950) (lf 10604036126)) (node (lf 117108257235091) (lf 106115691307167) (lf 2097384) (lf 819254)) (node (lf 121508719763613) (lf 1925339) (lf 3506485) (lf 835684)) (node (lf 30239321546759) (lf 1810525) (lf 9663963152) (lf 30239321546759))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 16175145161) (lf 704547)) (node (lf 47830433718291) (lf 1153027620231151776) (lf 17249050849) (lf 138551351017536)) (node (lf 35736342749201) (lf 100949364644900102929432590) (lf 3424585) (lf 35736342749201)) (node (lf 97318121808009) (lf 139103322218709) (lf 138548129792016) (lf 97318121808009))) (node (node (lf 87420906365063) (lf 35738221912093) (lf 1080994218401956012) (lf 105564391079976)) (node (lf 10330320810210796666888) (lf 1630279) (lf 3350935) (lf 16107724912)) (node (lf 123705863954589) (lf 62128917192721) (lf 3375457) (lf 123705863954589)) (node (lf 7315365933) (lf 6510338079) (lf 10201382936) (lf 7315365933))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 123710025097375) (lf 86871887822876)) (node (lf 26939175854089) (lf 139101174472891) (lf 7584210991) (lf 123156577386536)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 3383707) (lf 123158724870216)) (node (lf 123705863954577) (lf 123709085573265) (lf 3539297) (lf 123705863954577))) (node (node (lf 11074183301) (lf 62126769446953) (lf 1153045214564942032) (lf 10603487262)) (node (lf 29139004497941) (lf 35738356244535) (lf 8892402629997261095088) (lf 12080472116)) (node (lf 981871590655615122) (lf 1044945627757707400) (lf 3408169) (lf 835670)) (node (lf 1351717) (lf 120960574849172) (lf 3449251) (lf 1351717))) (node (node (lf 40133852209157) (lf 7084346957107568115856) (lf 1908841) (lf 12080021539)) (node (lf 99516339658901) (lf 1441187619047702576) (lf 140754468831420) (lf 16912449590)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 3506487) (lf 1925222)) (node (lf 88858040197222780681601030) (lf 53332555767837) (lf 105562780467216) (lf 88858040197222780681601030))) (node (node (lf 92919001391241) (lf 1396149973036613654) (lf 893035) (lf 1335396)) (node (lf 47832447000599) (lf 581699) (lf 17248952545) (lf 704579)) (node (lf 53328528777241) (lf 13893165199) (lf 3293515) (lf 53328528777241)) (node (lf 1044931881915957384) (lf 121510330736797) (lf 92369177608216) (lf 1044931881915957384)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 1585320401457348688) (lf 105563585773596)) (node (lf 7674566190327676371080) (lf 106115557138605) (lf 131407344681134) (lf 131952670539816)) (node (lf 87971199107220) (lf 1646665) (lf 3277077) (lf 15772221512)) (node (lf 123705863938201) (lf 123709085556881) (lf 3457383) (lf 123705863938201))) (node (node (lf 2617434119) (lf 97318524493969) (lf 1153045214564843680) (lf 105563719991326)) (node (lf 46732801155093) (lf 4362592311) (lf 1024101) (lf 12885426230)) (node (lf 1286173) (lf 1695949) (lf 3522857) (lf 16912449622)) (node (lf 55528088969221) (lf 188022327394326) (lf 3441023) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 33538661720085) (lf 62129454243913) (lf 12885426211)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 7449862207) (lf 12885606464)) (node (lf 1318945) (lf 14832738445) (lf 3440961) (lf 16108052592)) (node (lf 26940786647049) (lf 123709890978005) (lf 116557896908816) (lf 26940786647049))) (node (node (lf 7379454313395251101828) (lf 104466222637210) (lf 1941613) (lf 1925283)) (node (lf 84023517546408279781031942) (lf 55530505183301) (lf 3162371) (lf 819267)) (node (lf 35736342700049) (lf 62128917192783) (lf 3359063) (lf 35736342700049)) (node (lf 1532077) (lf 1826911) (lf 10201096216) (lf 1532077)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 1585320401457250336) (lf 116558702215196)) (node (lf 10403094675) (lf 139101174472877) (lf 13577312605488510992432) (lf 12080144436)) (node (lf 1269787) (lf 12101532530700077023240) (lf 3424537) (lf 123159530176596)) (node (lf 123705863905425) (lf 132506252353681) (lf 3342701) (lf 123705863905425))) (node (node (lf 11208417415) (lf 106114751766697) (lf 61029942616135) (lf 10603905054)) (node (lf 83418980840616371454885892) (lf 4228309039) (lf 827445) (lf 14227767350)) (node (lf 121506840682651) (lf 1794255) (lf 3375413) (lf 15772418144)) (node (lf 810742502000967812) (lf 14832853147) (lf 83572547584016) (lf 810742502000967812))) (node (node (lf 92919001325703) (lf 12617949332) (lf 62129454227497) (lf 13423108168)) (node (lf 117110136283269) (lf 141300197728417) (lf 210014103650366) (lf 12885778496)) (node (lf 53328528793629) (lf 6375989319) (lf 3547567) (lf 53328528793629)) (node (lf 10920940892388331913224) (lf 121510733455517) (lf 9664512016) (lf 10920940892388331913224))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 110016824868412175078228012) (lf 16912769148)) (node (lf 1253401) (lf 117111478853765) (lf 3260675) (lf 1925187)) (node (lf 88521357631641) (lf 62128917192777) (lf 3539287) (lf 88521357631641)) (node (lf 1532067) (lf 6510338135) (lf 10201251864) (lf 1532067)))) (node (node (node (lf 4630683653) (lf 62126769446959) (lf 141302345490593) (lf 10469818396)) (node (lf 15944596496403) (lf 139100905971869) (lf 132507057856721) (lf 12080300084)) (node (lf 102815008792731) (lf 128107132035269) (lf 3490079) (lf 131955623329876)) (node (lf 303139) (lf 14765695172) (lf 3457393) (lf 303139))) (node (node (lf 1122313) (lf 132504104607917) (lf 1612349146718330918) (lf 15771877406)) (node (lf 99516339626131) (lf 105565935583406) (lf 2072701) (lf 835638)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 3522869) (lf 1925220)) (node (lf 56628540153895) (lf 53332555817045) (lf 10939924496) (lf 56628540153895))) (node (node (lf 110510650499205) (lf 1396149973036613654) (lf 16175145129) (lf 1335382)) (node (lf 30238650343447) (lf 1153027620231053472) (lf 17249050817) (lf 13422362691)) (node (lf 53328528793617) (lf 14027448519) (lf 3457353) (lf 53328528793617)) (node (lf 128104447385737) (lf 123709890928797) (lf 85772107743256) (lf 128104447385737))) (node (node (lf 96217938927759) (lf 68723839311901) (lf 1135037413930401964) (lf 11274838056)) (node (lf 10330320810210796666888) (lf 47834058006599) (lf 3449251) (lf 16912449603)) (node (lf 88521357598865) (lf 123709085573321) (lf 3440993) (lf 88521357598865)) (node (lf 11879686309) (lf 6376087639) (lf 10201423896) (lf 11879686309))))) (node (node (node (node (lf 1204357) (lf 15906349229) (lf 123160269373646) (lf 10940022812)) (node (lf 82209907429036952849072136) (lf 103916399665309) (lf 7449927759) (lf 11275108392)) (node (lf 88520954929289) (lf 98530627489893313900199942) (lf 3293455) (lf 13422592072)) (node (lf 123708011454623) (lf 123709085556937) (lf 3539301) (lf 123708011454623))) (node (node (lf 13221666949) (lf 62125695639569) (lf 1013431976714698912) (lf 92369580261406)) (node (lf 46731190542357) (lf 4362592315) (lf 9445818464107209818288) (lf 15772057652)) (node (lf 981886983952629915) (lf 1044949476249747592) (lf 3424553) (lf 876630)) (node (lf 29140078370853) (lf 52232641372183) (lf 3416479) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 8855301943827497320616) (lf 62129454243941) (lf 12080930868)) (node (lf 117108525703317) (lf 1441187619047702560) (lf 140754468700348) (lf 12885450816)) (node (lf 86441664369572614550765582) (lf 14832738501) (lf 3522871) (lf 16107044966)) (node (lf 96218610196615) (lf 53332555702301) (lf 9664225296) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 1396149973036613654) (lf 909419) (lf 835619)) (node (lf 47832446984211) (lf 1614019) (lf 17248952513) (lf 1597526)) (node (lf 35736342732817) (lf 1712209) (lf 3342667) (lf 35736342732817)) (node (lf 1044931881915941000) (lf 139103053717661) (lf 98966247473176) (lf 1044931881915941000)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 12986944728738600452128) (lf 10469531676)) (node (lf 7674638256168252850312) (lf 106115557138589) (lf 1974385) (lf 138549740404776)) (node (lf 84122707067016) (lf 12101532530700077023300) (lf 3277079) (lf 131954818023496)) (node (lf 106113677893777) (lf 132506252353737) (lf 3506535) (lf 106113677893777))) (node (node (lf 4765048839) (lf 132503030849705) (lf 1153045214430625952) (lf 10603749406)) (node (lf 29139004465157) (lf 4362592303) (lf 1024085) (lf 548918)) (node (lf 51129505521685) (lf 1679555) (lf 3244331) (lf 15033204832)) (node (lf 99517413531813) (lf 1540282755446259734) (lf 3473791) (lf 99517413531813))) (node (node (lf 84122371432583) (lf 1387141674136010772) (lf 62129454243881) (lf 12886237248)) (node (lf 99516339626117) (lf 141300197744817) (lf 25636487262) (lf 123158187999296)) (node (lf 18144022470681) (lf 1695823) (lf 3473729) (lf 16912449643)) (node (lf 10920940892388331929636) (lf 139103322218715) (lf 9664380944) (lf 10920940892388331929636))) (node (node (lf 95118293082253) (lf 1548349) (lf 68727060930661) (lf 16107044899)) (node (lf 87421443301523) (lf 55531042054213) (lf 3187075) (lf 1597540)) (node (lf 53328528744465) (lf 53331750395977) (lf 3424599) (lf 53328528744465)) (node (lf 1925293) (lf 53332690034775) (lf 13087473688) (lf 1925293)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 1585320401323032608) (lf 10469687324)) (node (lf 10403111059) (lf 139101174472861) (lf 111225344864161882050265136) (lf 13087703092)) (node (lf 32437673631771) (lf 12101532530700077006856) (lf 3473689) (lf 14227898452)) (node (lf 123708011454617) (lf 1744981) (lf 3285391) (lf 123708011454617))) (node (node (lf 13355901063) (lf 97318390276241) (lf 57731273252903) (lf 123155906297886)) (node (lf 86321931657363) (lf 4228309023) (lf 696373) (lf 704566)) (node (lf 121506572230805) (lf 1925327) (lf 3391797) (lf 131956428636256)) (node (lf 1368103) (lf 14967070875) (lf 85771570872336) (lf 1368103))) (node (node (lf 110511187370119) (lf 12148048020) (lf 57731139051561) (lf 14227767331)) (node (lf 1237015) (lf 869299194305052832) (lf 210014103650366) (lf 15772155968)) (node (lf 35736342749209) (lf 5302181903) (lf 3227975) (lf 35736342749209)) (node (lf 92919941079177) (lf 139103053766813) (lf 15771762704) (lf 92919941079177))) (node (node (lf 1171471) (lf 35738221977629) (lf 139104396091597) (lf 98967321215016)) (node (lf 13745439023113) (lf 918844288368394372) (lf 3293443) (lf 1925315)) (node (lf 88521357631633) (lf 53331750363153) (lf 3277149) (lf 88521357631633)) (node (lf 1925307) (lf 53332690001951) (lf 123155503644696) (lf 1925307)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 141302345474257) (lf 15771861020)) (node (lf 29138736029715) (lf 139100905906333) (lf 132507057856689) (lf 123157382692916)) (node (lf 120407194837147) (lf 128106595131529) (lf 3522847) (lf 138552693194836)) (node (lf 319523) (lf 14765695124) (lf 3482023) (lf 319523))) (node (node (lf 22541666164743) (lf 106114751733905) (lf 1612345848116068390) (lf 131951999451166)) (node (lf 117108525670547) (lf 105015844126878) (lf 141304224522429) (lf 876598)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 3359031) (lf 16107044964)) (node (lf 56627600613383) (lf 53332555816989) (lf 92368640737296) (lf 56627600613383))) (node (node (lf 92919001325701) (lf 170428463505446) (lf 132506789159081) (lf 15033172003)) (node (lf 47830836387863) (lf 1153027620096835744) (lf 141304224686305) (lf 13423370312)) (node (lf 53330676293663) (lf 14966989007) (lf 3490121) (lf 53330676293663)) (node (lf 792726454291169416) (lf 139103322218701) (lf 86871619387416) (lf 792726454291169416))) (node (node (lf 113810124972175) (lf 33538661785629) (lf 1957999) (lf 109962437656616)) (node (lf 1261025489527685140) (lf 56630687899719) (lf 3482023) (lf 16913031292)) (node (lf 106113677910169) (lf 132505178595529) (lf 3473761) (lf 106113677910169)) (node (lf 11879686285) (lf 6376054863) (lf 15771828248) (lf 11879686285))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 122610177917086) (lf 98966515908636)) (node (lf 97317584773257) (lf 139100906021045) (lf 7449927727) (lf 11275124776)) (node (lf 720660063086346376) (lf 113812943986823) (lf 3522833) (lf 13422608456)) (node (lf 88521223381137) (lf 132505178579145) (lf 3359079) (lf 88521223381137))) (node (node (lf 13221798021) (lf 62126769446929) (lf 1153045214564941984) (lf 98966650126366)) (node (lf 29138736029701) (lf 35738356211759) (lf 9445818464106941382832) (lf 131953475846196)) (node (lf 981886983818403986) (lf 1044949476249731208) (lf 3457321) (lf 1925206)) (node (lf 29139809902597) (lf 188022797295686) (lf 3359103) (lf 29139809902597))) (node (node (lf 40133852274697) (lf 8855301943827497320592) (lf 57731273498697) (lf 442403)) (node (lf 99516071190661) (lf 11806208975238779502624) (lf 139104060407996) (lf 109964048269376)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 3375425) (lf 16912449638)) (node (lf 95668720124038) (lf 68725987057693) (lf 13087408144) (lf 95668720124038))) (node (node (lf 110512261177481) (lf 12685107355) (lf 1941739) (lf 1335398)) (node (lf 47832447049751) (lf 1630403) (lf 17248821441) (lf 15033172035)) (node (lf 53328528777233) (lf 53331750412361) (lf 3359055) (lf 53328528777233)) (node (lf 10994736881380318609442) (lf 8265136760400524181660) (lf 10200989720) (lf 10994736881380318609442)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 1585320401457348640) (lf 13087506460)) (node (lf 1543675923) (lf 139101174472885) (lf 62129856716849) (lf 12080037940)) (node (lf 87971199107208) (lf 12101424440460528091144) (lf 3375385) (lf 138551887888456)) (node (lf 123708011454621) (lf 123709085524113) (lf 3539303) (lf 123708011454621))) (node (node (lf 10134560903) (lf 106114751783057) (lf 59930162274341) (lf 109961766567966)) (node (lf 46732801187861) (lf 4362592287) (lf 1024053) (lf 1597494)) (node (lf 51131384569877) (lf 1794253) (lf 3309867) (lf 15033221216)) (node (lf 99517145063557) (lf 1540282755446259734) (lf 3506559) (lf 99517145063557))) (node (node (lf 92918464454791) (lf 103915996881045) (lf 57731273269289) (lf 1335363)) (node (lf 117108525670533) (lf 106115557105825) (lf 25636487230) (lf 12885721152)) (node (lf 18144022470673) (lf 5436465223) (lf 3506497) (lf 16913358972)) (node (lf 10920940888539839889416) (lf 123709890977949) (lf 123154966773776) (lf 10920940888539839889416))) (node (node (lf 918828891648401540) (lf 35738222026805) (lf 62129722662989) (lf 16107462768)) (node (lf 87421443301511) (lf 55530236715013) (lf 3227907) (lf 835651)) (node (lf 53330676293657) (lf 62127843418185) (lf 3473751) (lf 53330676293657)) (node (lf 1532079) (lf 6510338139) (lf 109961363914776) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 141302345490653) (lf 123155772080156)) (node (lf 84672462880915) (lf 103915996946589) (lf 13577312605488242360368) (lf 109963242962996)) (node (lf 50029859676187) (lf 128106595147973) (lf 3490073) (lf 14227914836)) (node (lf 123708011454609) (lf 1531274456545656852) (lf 3375473) (lf 123708011454609))) (node (node (lf 13356032135) (lf 132503030833321) (lf 61029808136231) (lf 10604019742)) (node (lf 99516071190675) (lf 106115691405471) (lf 2105577) (lf 15033172022)) (node (lf 121508719730843) (lf 1794243) (lf 3473717) (lf 138553498501216)) (node (lf 56628003282983) (lf 122060556427418) (lf 86871082516496) (lf 56628003282983))) (node (node (lf 110512261111943) (lf 103366241058964) (lf 62129453998121) (lf 14228414548)) (node (lf 30238247673875) (lf 1153027620231151792) (lf 17249050865) (lf 131954281152576)) (node (lf 53328528793625) (lf 7449862223) (lf 3375433) (lf 53328528793625)) (node (lf 128104447402149) (lf 123709890928845) (lf 131951059927056) (lf 128104447402149))) (node (node (lf 9961593105864873598982) (lf 68723839311925) (lf 139104396091565) (lf 11274731560)) (node (lf 18143619768329) (lf 954875284410613892) (lf 3326211) (lf 16107044931)) (node (lf 106113677910173) (lf 62127843385361) (lf 3318163) (lf 106113677910173)) (node (lf 1053944579064430754) (lf 6510338127) (lf 10201366552) (lf 1053944579064430754)))) (node (node (node (lf 11074084997) (lf 62126769446957) (lf 141302345474209) (lf 131951865233436)) (node (lf 46730922074131) (lf 9298023808194401632412) (lf 141303419117745) (lf 12080414772)) (node (lf 102814874558611) (lf 1044949476249747652) (lf 3309863) (lf 15033172054)) (node (lf 1351843) (lf 14295793812) (lf 3539313) (lf 1351843))) (node (node (lf 40133852209159) (lf 132504104607913) (lf 13208364209916567142438) (lf 138549069316126)) (node (lf 117110136283283) (lf 1581121) (lf 139104127525053) (lf 1925174)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 3424567) (lf 16912449636)) (node (lf 56628540203047) (lf 53332555767885) (lf 98965710602256) (lf 56628540203047))) (node (node (lf 110511187370117) (lf 170428463505430) (lf 15638012073) (lf 15033720928)) (node (lf 30238247673863) (lf 1597507) (lf 141304224686273) (lf 14227767363)) (node (lf 18143888220177) (lf 16040730831) (lf 3244363) (lf 18143888220177)) (node (lf 8560081976655523119240) (lf 139103322218653) (lf 10200834072) (lf 8560081976655523119240))) (node (node (lf 113810124955783) (lf 106115557187765) (lf 7584211047) (lf 116559507521576)) (node (lf 1261021641035644936) (lf 47833655336967) (lf 3514795) (lf 116561655005256)) (node (lf 123705863954585) (lf 114912858284177) (lf 3490145) (lf 123705863954585)) (node (lf 15906250925) (lf 6376054815) (lf 131951596797976) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4e0a882a90589 0x15ea3aac2fd074d 0x103c3abc5130b46 0x3340d782568eb3) (w 0x1d7615a84d08eb7 0x143c281856b0759 0xfd41d6475f8202 0x1d8e14682528ec3)) (q (w 0x155c3b2c5a90ad5 0x113c18883ad0ecf 0x162c21e476985fa 0xeb427ec56f09fa) (w 0x1dae17e844f0376 0x143c3b6c5a90a79 0x3f43b8c25f0edf 0x1dd61fc875c8ee7))) (q (q (w 0x133a3bbc0e301f9 0x9417a477988fe 0x143a3bdc39b073a 0x1dfe1d4877d8eca) (w 0x15b427d85ab09a1 0x100c200833a8f03 0x1e16073825e8f07 0x523c3c5a90b4d)) (q (w 0xeaa3c4c0ed01de 0x1e041d4478b81ce 0x1e3e07383ff0f1b 0x34c3c8c2f3073d) (w 0x1d8606e87608f27 0x1e5628185a709a5 0x1e5e26d84d90d99 0x1e5c39b84e70db1)))) (q (q (q (w 0x1e6e0bf810e8f33 0xade15b82b903ed 0xe7215cc17d021d 0x117c25c479d8196) (w 0x1aa43d0c4d90f3f 0x1e8e34b869d0cea 0xb043d2c7950a8d 0x1ea62d485788f4f)) (q (w 0x1eb620987ab8b4e 0x1ebe28185a709a1 0x15e420947b18a8e 0x162c2ce856e8f67) (w 0x13ec2d584d48f6b 0x16942b444fb8b12 0x1ea63d4856a8ad3 0x1e542bc47b7874e))) (q (q (w 0x15fe2c0857e8f2b 0x1eee20987b98a9e 0xb2a3dec2f10735 0xaac26847bf8f76) (w 0x1f0e2d485468f83 0x169c28185470591 0x1f1e3b685468f8b 0x184a3e4c4590971)) (q (w 0x7da3e5c6070196 0xaac16447cd8466 0x1f4611f82dc8f9f 0x1a5a3e9c53d04b9) (w 0x165a3eac6ff0196 0x1f662c387d78b52 0x1f6e34780cb0d65 0x1aa23eec0cb0219))))) (q (q (q (q (w 0x1c6a3efc71d0196 0x158a3f0c6a70196 0x79c194852f0aee 0x1f9605f82528fc7) (w 0x95a1aac355074d 0xa3c26247e7835a 0x79c27c85308fd3 0x1fae14d84c48a63)) (q (w 0x1d723f6c3f30825 0x1a623aec4110f56 0x1f2e3e580c3018a 0xe723f7c47f09a5) (w 0xcfc19247f187ca 0x169429a47f38646 0x1f0e3e185a68feb 0x13423fbc7c509a5))) (q (q (w 0x5cc31a47c58f8a 0x6840f047f98316 0x7fc0fb47fb833e 0x1ffe2d485868ffb) (w 0x169a297c52f03cd 0x1f5e26785a78fae 0x10e2400c3df0fd5 0x200e23f85030b0e)) (q (w 0x15e4281856b0751 0x442403c413100b 0x18ca404c1890186 0x202e32d86e50f12) (w 0x1b8432b87890c61 0x62414a82dc8f13 0x203e3e382c4901b 0x1c12408c4b30e09)))) (q (q (q (w 0xaac16248138956 0x205e0b38410902b 0x17da12dc7c704b5 0x140c3e947c78956) (w 0x2066155825c8fa7 0x203e155880f04b9 0x148e29a85a50a45 0x152a40dc0c10221)) (q (w 0x15ca40ec5250b46 0x207e2a283af0a02 0xe9a410c169101d 0x140c2b5882387e6) (w 0x209e25985f6904b 0x150c27f8571074d 0x13fe15583f304ba 0x16ac2b6c5a30ad9))) (q (q (w 0xe9a415c3a71053 0x15622b5c5030ad6 0x15ee2bd85598b46 0x20be209882d8626) (w 0x14fe2d585a30a7d 0x16ca418c4d104ba 0xa640fb48338092 0x14962d18524906b)) (q (w 0x17da143c2871069 0x1f4c2ab48358962 0xa2414e81f68fa7 0xa763d584d08513) (w 0x15c227bc4f909ed 0x15c62a184f98b02 0x17c241bc2ab1061 0x1ee41624839896a)))))) (q (q (q (q (q (w 0x1edc207483b881e 0x20f63d4840e8f6f 0x38c1d6857104c1 0x15762c0855c907f) (w 0x74418985298a52 0x2106111845706e6 0xada28cc5010a31 0x5dc16e82db0522)) (q (w 0x21161bc84129087 0x13be27884ef0001 0x402278c7590205 0xfe43194759808a) (w 0x354131484787e6 0x14ae280852a9093 0xc4a2a2c5010a89 0x14ea425c37308ae))) (q (q (w 0x14b40f345018a02 0x14b622a873c83cf 0x7da29dc55f0651 0xa140fb455f84fe) (w 0x16742cd4285852e 0x1cfa2bec57d052f 0x1144186459b8962 0x4741db42ed85da)) (q (w 0x14d42d28510909b 0x169625886ce8a6b 0x1cf2427c4b10e09 0x80412948518962) (w 0x12c425a869e90a7 0x156e2ce855a90ab 0x172242bc1030a2a 0x212a42cc37306f2)))) (q (q (q (w 0x98a425c04b10ae 0x58c305485781b6 0x1dbc080485b82de 0x15a4288485d84c6) (w 0x13b427580008a23 0x13b615a885689d7 0x1454293c59d0a4d 0x1ddc3be83aa8ad3)) (q (w 0x103a430c0e310bf 0x58c20748638786 0x2096412857890cb 0x402433c27b0589) (w 0x38c130486981be 0x144e2d1851290d7 0xb2407e886d8a96 0x21c61f987b690df))) (q (q (w 0xf0c30448738786 0x21de06e862890eb 0x40243cc0430205 0x104a43dc8230efa) (w 0x12cc35c487d891e 0x1b3a440c68f10ff 0x12ac34248838966 0x221e0258100910b)) (q (w 0x1c52444c3f3081d 0x29c081488b8956 0x140c29e8260911b 0x1ea63d484128a07) (w 0x12cc39f488f875a 0xabc1fc84d09123 0x22561f986809127 0x21c244bc119012d))))) (q (q (q (q (w 0x1c5244cc3c302d2 0x16a4290489b8966 0x129a29ec53d113b 0xad43c7489f89ae) (w 0x228625a87108f1f 0x228e032817b021d 0xeaa452c0690221 0x157a2b8c2650ae2)) (q (w 0x96c164455f8516 0x2940b0886084b7 0x22a60b988a4914f 0x22ae1ff82af09a1) (w 0x124a456c0e70ae1 0x8bc2af47d78fae 0x1822457c2db05b2 0x7fc26148b1814a))) (q (q (w 0x22ce04c80fa83ff 0x1f8a45ac47f0999 0x125a08ac115022e 0x168c2d541178b4e) (w 0x135641484d4916f 0x22e602580450b91 0x22ee147874f0abd 0xa06140829103ed)) (q (w 0xa460f581b104a1 0x121624284870fc5 0x162424985a30b31 0x43a2ccc46d0876) (w 0x11fc2cc40318062 0x44400f82548b33 0x150413248bd818e 0x22fe23f843884cb)))) (q (q (q (w 0x992460c47f0925 0x10ea132c2b501ce 0xad41ff88c389f6 0xf741c2842c918b) (w 0x1c2c22c874a918f 0x22de45b85889193 0x189a465c4fb0871 0x1e0e34a86a50f06)) (q (w 0xb6416e823b056d 0x162e2ce858a919b 0x161a2cec3810855 0x740854587913a) (w 0x30c12b489d821e 0xadc10782da919f 0xada468c28b0abe 0x234e16c82dd0472))) (q (q (w 0xadc117807b0429 0x234c145855f11a2 0x235641483a891a3 0x235e39482fd0e19) (w 0x246cc0cb073d 0x11fc46244f789ee 0x7be0f7829e918b 0x9523d3c47f0f4d)) (q (w 0xc078485390a6 0x13e41d740f1800a 0xf7423c48db8b5e 0x94426184c50406) (w 0xffc15787a691bb 0x88c11085d68f4f 0x15462a9855091bf 0xb1a470c5b1058e))))))) (q (q (q (q (q (q (w 0xbf421e48e3855e 0x239e0d8825491cb 0x23a60c282b705b5 0xe722c4c5a30b11) (w 0xfac21345a387b2 0xa4c14181f691d7 0x23be010839e91db 0x23c62e182250dad)) (q (w 0x238615788e11155 0x186a28ec5530a39 0x1e72479c74704f6 0x119c26048f587b2) (w 0x18fc07386c291ef 0xa2c11d82dc91f3 0x23f6147825291f7 0x122a47fc3ff09a1))) (q (q (w 0xb9c184448b88d2 0xbde17282f68613 0x71a17ac2e505e9 0x119c23c41a18342) (w 0x11e6233847a838f 0x6ca0d8c19f0361 0x138c3e441b3833e 0x2406061876288f7)) (q (w 0x11c2239c46308e5 0x6740e1447188c6 0xc1617183048387 0x7fa481c44711c9) (w 0x7cc14841ff8532 0xa460c088d283e7 0x1dea14cc4450b31 0xff41aa4599866e)))) (q (q (q (w 0x1216232848486ab 0x23bdc18111a1 0x13cc00044f589ea 0x13ce2b083288003) (w 0xca22b0c5630651 0x159c1ac43298aca 0x160428b43598b52 0x146e2c0851a8a2f)) (q (w 0x1552283c5530a0d 0x165400045538b42 0x13ce2ca84f28003 0x13d2282c5770a09) (w 0x15dc2b044f58aee 0x158637a80148aab 0x52198c3310029 0xb7c00a42e585ca))) (q (q (w 0xb9e173801485bf 0x52196c32d0029 0x1bb400a4337866e 0x159636e80148ac7) (w 0x522b3c6e10029 0x1be400a45778dfa 0x165637280148b03 0x522d0c6af0029)) (q (w 0x17b400a45a98de2 0x1abe37480148bdb 0x5234ac6950029 0x183c00a45c78b8e) (w 0x4e009833a802b 0xcea004c0090675 0x19ac2b0400f801e 0xb7e32782de8677))))) (q (q (q (q (w 0x15922b0c6630ac5 0x195c2b345638ca6 0x159e33985768acb 0x16522bbc66f0b01) (w 0x19242d045818cb6 0x168633385a88b2b 0x1aba2d4c5e10bd9 0x191434a45ed8cbe)) (q (w 0x16ee2dd85c68c1f 0x166200ac6050029 0x7c0d84599865e 0x1e1200fc25510a6) (w 0x151412f45c78552 0x1312324c5b10c0b 0x6ca333c1c7040a 0x1e12335c1e103f6))) (q (q (w 0xbf4350466f856a 0x11fc35046958d2e 0x6bc12a46af8d4e 0x199e33384c08dbb) (w 0x1042370c39b068e 0x8c12846e58772 0x7dc0f9c1f30dd3 0xb7416c81ff0422)) (q (w 0xdcc18a46ed91fa 0xe5e28883968de3 0x9441a48203038d 0x1bb2288c4c3098a) (w 0x7cc12946ed851e 0x8e411781f683e7 0x8e606b84ee845f 0x10ea37ac2b50c61)))) (q (q (q (w 0x1bf623f86f98376 0xca2468c3ef09a1 0x134a469c36b06e2 0x284081448f891e) (w 0x40412c81d0920b 0x125c2658412920f 0x242611182ca8997 0x242e23184650925)) (q (w 0x7360ce819b0399 0x241e2958519120d 0x132e2c1859f0995 0xac07580010a19) (w 0x10401e84f681d7 0x24363d5840e8a1b 0x125c23784810651 0x35c12f446f8932))) (q (q (w 0x6ac0dc84f701af 0x35c28681d303a2 0x14361f7840e8373 0x234c23743bb8776) (w 0x142a237c1b911a2 0x3441ce40018002 0x14361de850c8a17 0x74404d80a101d5)) (q (w 0x14ac28c81030202 0x234601382f481d7 0x134a487c1bb0879 0x1b12488c2b507f2) (w 0xc1c19049138556 0x151429581b8922b 0x1ef61f087bc8373 0x13d248bc0d30739)))))) (q (q (q (q (q (w 0x10bc24c49198136 0x12c1b9831503a6 0x12661b88414885f 0x97a06fc0df0471) (w 0x50a11cc0db056a 0x824267491b8a3a 0x40594207840e 0xd4c1ab84388003)) (q (w 0x40404784f68167 0x72e0e581ab0206 0xf22104c3670a75 0x13bc2ba809f0136) (w 0x133204fc53b09e6 0xd44266435388ca 0x21abc3f70826 0x9c1724001811e))) (q (q (w 0x247623b81b0811f 0x1582434c03d10d1 0x247e0048013001e 0x24860d5804103a5) (w 0x404081802b0001 0x74a000c1cd03a2 0x22ea015c1030ad2 0x23a2b4c28f0ce6)) (q (w 0x2484000408f833e 0xe7c1a283e88003 0x24861b283249177 0x248e10c821d0a5d) (w 0x4c004800f0b01 0x15ec18a49258e4e 0xb2440e81d08af7 0x2fc42988e6924f)))) (q (q (q (w 0x154416248e78f26 0x20b641684149253 0x1f023d8c7b10589 0x21b4081492b8f0e) (w 0x13ee27d86f890db 0x151c496c76d04bd 0x742498c2c9125f 0x156c18a45878b0e)) (q (w 0xbbc18849338a2a 0x24d623e84cc8623 0x1dbe080876f09d9 0x1dba206c3650819) (w 0x14fc3ba476f81b6 0x12c437f44ed89da 0xe7c1a282f4926f 0x1405f8939873a))) (q (q (w 0x243648684d09277 0xb2249ec4ad0e7d 0x1694364493f90da 0x250e155825e9283) (w 0x251e28789458eda 0x15524a4c5450b1d 0x73a4a5c3f707de 0x14ac0dc88690396)) (q (w 0xfbc29d41b98a32 0x37c41881cb87ee 0xaac42e82ef05d6 0xdb43e9831485df) (w 0xc5617782ab08aa 0x10c423881f9101d 0x37c0dc81ab0b0a 0x252c0e583290b22))))) (q (q (q (q (w 0x11541fb83ef062a 0x20c417782ab10ba 0x207416041ab8556 0x12ac38741b983a2) (w 0xb063dc840e83f3 0x11240dd85870879 0x150c28b80f885df 0xc5622b852c81f3)) (q (w 0x10ba1f7c4b10e35 0x15342928559052e 0x241c16443f78a96 0x88c20985830aa2) (w 0x22bc109855e885f 0x84e0c082910ef6 0x7da218c3c7081d 0x94211dc23b0462))) (q (q (w 0x12c449e4471833e 0x6360c682dc8a5b 0x104a0fcc1f90e09 0x1c522acc1030eae) (w 0x15ec2054585927a 0x34406980148af7 0x16462588618802b 0x1dee2bc82a10f5d)) (q (w 0x1c2c31782130b91 0x84c2e547af8ca6 0x1ee632b87190c62 0x1f4e39d82130ba1) (w 0x15da407c4b10d71 0x15de3a58013001e 0xb9a40ec5450471 0x15f420842e7817e)))) (q (q (q (w 0x12ac258871c90bb 0x1fcc17b8322920f 0x5605f8014927b 0xc924a6c4ab0e9d) (w 0xc7a4a7c0510722 0x24c24a8c3250042 0xaac3e249318556 0x254e3b682628f8b)) (q (w 0x249a4aac0bf073d 0xfbc39e49278376 0x1ba6374825287df 0x255e2c785451031) (w 0x1f124acc1bb0dfa 0x252413147c58446 0x241e26d890692b7 0x1eae20787ab0999))) (q (q (w 0xa16068828504a5 0x1c8a4aec4ab0e41 0x1b8c32c81ab0376 0x1c84025848d0e4a) (w 0x1c044ae86b502de 0x3ac00041ab8d96 0x132c25885190a56 0xfdc16482ab055e)) (q (w 0x6ac39483730446 0x924380804b08aa 0x5bc39086e30cb2 0x12ac39540018d96) (w 0x1e404440eb8e42 0x6ae25887108113 0x12e21fbc5890a95 0x3ae07584cb89ae)))))))) (q (q (q (q (q (q (q (w 0x1e1c292829708dd 0x151c2a5854d0eda 0x114c11182ab0592 0x1b8c32c80eb0e52) (w 0x1b2c0b787210e4a 0xfdc16440eb8d6a 0x1c8c11182ab0dfa 0x3ac22184590e52)) (q (w 0x1b2c0b780010d6a 0x3ae06d86328003 0x130c374891d04a1 0x2574395828f07ef) (w 0x11be00081c909ca 0x149626d828f0a21 0x4237895d0e56 0x11be1a382f48003))) (q (q (w 0xc12059c0b30825 0xd3c21c402d805a 0x1b6a059c0b306a2 0xc1617182e1061a) (w 0xd3e22c84e50971 0xd460b683750825 0x10aa2a6c16910c5 0x1f5a431c40306f6)) (q (w 0x31c08847d788da 0xf641d1491d80be 0x2586402840e92bf 0x238a4b1c0590221) (w 0x3bc08748e3844e 0x259e026817b12cb 0x25a615783f90fdd 0x6c21fbc3f70a21)))) (q (q (q (w 0xbc088496b804e 0x214c0d8402f8216 0x11fc26a496d84aa 0x41a4b7c75509ab) (w 0xea2060c0c100b2 0xd541ac497181c6 0xd563b2848105f6 0xeb41acc7b50871)) (q (w 0x25ae429896a8903 0xc4a4b9c7650755 0x20a445a49758aae 0x25e645b84ce92ef) (w 0xeaa4bdc19d04b9 0x11c2e2497d81c6 0xd941c9830f12ff 0x402187c2e105c6))) (q (q (w 0x12cc375497f92fe 0x1bec25686de9303 0x261625a86de9307 0xe724c3c4e7084d) (w 0x3f24c4c39b004a 0xad40a14397872e 0x1dd41fc85b10a3a 0x206e02e881a9317)) (q (w 0x3f24c6c4b50d25 0x12ac375498f8146 0x244e4c389129323 0x264e1ff8781075d) (w 0x26241ce809305bd 0xaac3c049958766 0x136c362899787e6 0x19ea4ccc2e312fa))))) (q (q (q (q (w 0x1bdc22d86ef121e 0xb8c221830d06e6 0x266e2c5855b05c2 0x236a4cec4af0d25) (w 0xb8c07388ab07fe 0x236e0bf84269157 0x17aa4cfc2e312f9 0x1b9c26c899f11b6)) (q (w 0x236a4d0c2e31046 0xfcc2a648db89b2 0x58405287768a9b 0x153437388db0bd6) (w 0x15cc3b285190af2 0xed408e860d1342 0x136421348db8766 0x50c0a5815d0dce))) (q (q (w 0xffc1d785730a3a 0x1bec46d862d01ce 0xed408982e3095a 0x15ca46dc2ab0766) (w 0x265436f46058c0a 0x136c3f448db91b6 0x12b437d898d1343 0x236c36289950dbe)) (q (w 0x236e1d986ad0dc6 0x39c1fa815312c1 0x268e1c68422932b 0x269606782f30745) (w 0x9d44d3c1691029 0x20562a888149353 0x1e2a1c6c38d0db5 0xfcc3c0478b85c6)))) (q (q (q (w 0x15ca4d5c2e31046 0x5fc091491b9236 0xb8c4c949ad8316 0x246c1d7499381ce) (w 0x26be1ff891b85c6 0xb7a4d8c2e30755 0xe044d9c0130012 0x26de0be810a936b)) (q (w 0x18324dcc0690219 0xb8c48749bb8232 0x26fe14a84c4937b 0x131a4dac3891369) (w 0xc3c1c644c787ca 0x11fc4bc8438861f 0x27060718604871b 0x1b8a4ddc9bb0c59))) (q (q (w 0x26224d5c2ab1356 0x1b9a4e1c2df07b2 0x1a4a4d5c9c31356 0x49c13384b50dd2) (w 0x263414d86e89387 0x12c4375498d9386 0xb2424784129387 0x13e42a885790b5e)) (q (w 0x208c1f985730eca 0x1b7c4c682de891f 0x1ab446d86c51356 0x26ae26c8800931b) (w 0x13124e2c3e51309 0x271414a89c789b6 0xb7c14a86e90d26 0x8fc0e3498d931a)))))) (q (q (q (q (q (w 0x1df407e49c585ae 0x272e43086e29393 0x1ba44c0c9810d25 0xb7c4c6812704ce) (w 0xc7403542df91b6 0x4344e2839f010e 0x21e16b82d90972 0x1b8c05189c90ec1)) (q (w 0x54c17182530d26 0x1b9c04385eb01b6 0x21e1a484db07b2 0x1a4a1cbc2e1072d) (w 0x5341cb46e984a6 0xb621cbc0a501b6 0xf9c1cb85eb032a 0x18b430680870dbe))) (q (q (w 0x7ac1348121023e 0x136c04a8093000a 0x1ff2002c3490772 0x193c16c82dd0422) (w 0x5f409240878de6 0x272a08fc0870312 0x52c099860d0146 0xb8c12980870d26)) (q (w 0x130c002811f0bd6 0x1604984db098a 0x21e36f84b50dd1 0x26ea08fc2e310e1) (w 0x47c0ae812182d2 0xf6404341338772 0x21e04981330dce 0x1bdc4c98121091d)))) (q (q (q (w 0x131426c84d70dce 0x1b8c15582e3010e 0xeba002c0050d8a 0x168c4c240879392) (w 0x26dc09241218dce 0x47a092c267052a 0xee408f41338786 0x1b9c09986df073a)) (q (w 0x24c085814b02fe 0x46608c860d012a 0x1b1408c88ab0c59 0x25404981250dc6) (w 0x229c3064095800a 0xb8c25a86930536 0x58413688148233 0xb8c306897d0ae6))) (q (q (w 0x47c09b839c823f 0x24c37181190dbe 0xb8c0b1885e8233 0x1b8c051812101c6) (w 0xa54147860d0d26 0x2542f581190d8a 0x1ab416f8093000a 0xd141cf400591b6)) (q (w 0x22ec1ce4095873a 0x47e4c886fa8233 0x47a090c2531339 0x113c4de4005800a) (w 0x4ce49782c4824b 0x262a108c2210591 0x1bcc4da42df82b6 0xf9e27384b8872f))))) (q (q (q (q (w 0xe32247c8b70871 0x123c45a438d85c6 0x26ba247c2e308fe 0xd644d8460d856a) (w 0x1b8c37780e308fe 0x38c1d7435985c6 0x1bda3b0c2e30dd3 0x11341c647fd8896)) (q (w 0x11fc15588ca902b 0x135c26d86f70d8a 0x229e155838c90bf 0x1b1242fc2e310bd) (w 0x52c0c7891b0552 0x136408f48bb81ce 0x236e0bc84269197 0x1bdc362844b114d))) (q (q (w 0x1302453c4e309ce 0x4c4091491b87b2 0x108c216895f0806 0x11d424d82f5001e) (w 0xc00585991236 0xd642f5413187b2 0x4c437b85a30196 0x111c4e186df0972)) (q (w 0x229c18586f30dd6 0x4c637789810dce 0xed41ae8389001d 0x52223ac427085a) (w 0x52600589ad01de 0x25fa2d1c0470201 0xc3248dc14b0306 0xd941c087fd8ffa)))) (q (q (q (w 0x14642ad891b0856 0xb8c4be85730ade 0x17ac071840305c2 0x100c03f82690292) (w 0xf6c0078123024e 0xecc25686df07ae 0x1b9c453800b0de6 0x11d41b287fc80ff)) (q (w 0x14642ad891b085a 0x38c4be85730ade 0x49e17086f305c6 0xfac37b844b091d) (w 0x17ac0bf842708ea 0x101a093c6f3024e 0x109c21683b506ba 0x9a645586c48293))) (q (q (w 0x48a23ac62d032a 0x44c1f583b51176 0xc3c3fe448f8c5a 0x156c247842306ca) (w 0x11d42f5897d0ade 0x1bec03f81270292 0xb8417188a70262 0x1b8c37786e70016)) (q (w 0x5240a5860c80ff 0x18b407386e70226 0x48437d41278dc6 0x48c13383df026a) (w 0x2c09383b30252 0x139c134400b8dce 0x1b9c371862d0016 0xe3422286ea8017))))))) (q (q (q (q (q (q (w 0x1bdc36282ab0243 0x1bda091c4e309ce 0x1e7c33d881508f6 0xa6437541278556) (w 0x171437b81bb044a 0x1e7c109847b0cf6 0x49c36284af0d26 0x2372093c6f30c9e)) (q (w 0x2052094c28f08f6 0x48c25c41318556 0x4d635686ef0dce 0x3c1da83b3130d) (w 0x5260c28863118e 0x117c37b81310cf5 0x524362813508b2 0x2c37981270df6))) (q (q (w 0x1b9c03f86db0246 0x1635680050dde 0x208a005c1bb09fd 0x1b8c002807f85c6) (w 0x19ec4de858d09f2 0x1ab425c844308be 0x13e441141238dde 0x49e17181250b1a)) (q (w 0x171437b8241094d 0xd941ba837308fa 0xb84171830d0872 0x4d422386ea826b) (w 0x15bc2ad858b1336 0x1b6c093867b00fe 0x1bbc35686e30246 0xfcc3e04123800a)))) (q (q (q (w 0x20a427286c5024f 0x22d209ac2e31046 0x208c414814987e6 0x9a617181350dee) (w 0x5f410b87f70d89 0x43c31681e30296 0x35407381b504b2 0x15b42c483af0882)) (q (w 0xb8c23f81490b56 0x9a4091414987e6 0x1ab437186ef000a 0x48e02981e2800b) (w 0x2112134c5451285 0x3143f8429982da 0xc3e0b082c485c3 0x18b21c6c00f072d))) (q (q (w 0x25f43c585eb02fe 0x3c4d9439785c6 0xe04379838c8767 0xeba1dac341071b) (w 0x100c371862d01ce 0xeca220c3eb05c6 0x110421543b38de6 0xeca1dac3b50766)) (q (w 0x19ba220c4030802 0x10b223ac0e7103e 0xcfc1cd448f867e 0x129e4658422867f) (w 0x156e1eb83dd1305 0x5fc20344a7894e 0xcbc195842d0c1b 0x193e2ad84a71196))))) (q (q (q (q (w 0xaac37189c10ec1 0x101e0c284068cdf 0x101c36283eb0cdd 0x1bcc2ad842c8de7) (w 0x193c2f5832f0656 0x139c33786c48ab7 0x193c2f583eb0ab6 0x1b6c09286ee8ab7)) (q (w 0x156c253464f88b2 0x22fc37744a78d5a 0x156e3ff82e30886 0x22fa337c0e31285) (w 0x156c25c46f3888a 0x1d8609886c48ab7 0x18b40c284410855 0x4c40dd86c504ca))) (q (q (w 0x89c1bb84968263 0x6542e286c50883 0x100c316478b8326 0xec41d783b301ce) (w 0x1e2c215842d07d6 0x1e7c36d83590bd6 0x13e437181310cf6 0x11fc21c858d0b16)) (q (w 0x165c25386ad05c6 0x1bbc25c84430ab6 0x100423a862c8263 0xed21acc3eb05c6) (w 0xe5c215842d0802 0x13e437182650c5a 0x4940dd858d0b16 0x11ec22d86db0cf6)))) (q (q (q (w 0x4c437b86ef0972 0x1bda098c4a70d5a 0x232c09841218242 0x4943ec84948263) (w 0x171422b822508fe 0xdec1c186f70db6 0xedc23583b3071a 0xd9400286ad0982)) (q (w 0x1242c3439789b2 0x171422b8225024a 0xdec1c186f70db6 0xe5c1e683b3071a) (w 0x264437d86ef0376 0xeca092c1310d5a 0xd74371835986b2 0x49609886ad024a))) (q (q (w 0xc121cbc8030aad 0x112c21c858d0aba 0x1bbc23f82e30616 0xec43cf86da8763) (w 0x49433d813106ca 0xf341e58982824b 0x49437b838d076e 0x482002c131000a)) (q (w 0x138c20e84211226 0x1bbc09886ad000a 0x141ae8358800b 0x1609886ad0dc6) (w 0xe1436d83650761 0x4c400283890dee 0xfdc1478760800b 0x1bac08f84b30d26)))))) (q (q (q (q (q (w 0x1ab422f867b0dde 0xb8c1cb83048243 0x48436d83730886 0x12e437780050dce) (w 0x48426d811e8243 0x19ec0348148823f 0x217c4b7844d0db6 0x1b1415583f30dde)) (q (w 0x47c27489990bd6 0x48400286e7091a 0x217c37741258d5a 0xfcc27481250886) (w 0x48424680050dce 0x133a08fc11f0d5a 0x1eb426941218556 0x47e08f86e2824b))) (q (q (w 0x4c60868069003d 0xebc2f580d50196 0x1b7c2d5856d133e 0x1a4c1f984ad0f82) (w 0x1437382e3095e 0x1f220a4c6ad0dc6 0x47c37b830589ae 0x1b120a4c1490df6)) (q (w 0x47c37b8149069e 0x1b8c1f987548293 0x1bbc327858d09f2 0x139425c845b0cf6) (w 0x1bdc00286e70d5a 0x5260a486db023e 0x1b9c17184ff0dc5 0x6ec0a486c5000a)))) (q (q (q (w 0x116c33d86ad0dde 0x1b8a0a4c11f0dee 0x1437386ad026a 0x52425c811f0dee) (w 0x47e0b482c4800b 0xe6a09ac3f5081d 0x32c12a414987b2 0x84012810c86b3)) (q (w 0xe36034810e86bb 0x159202dc05b0641 0x1c6400780090026 0x2dc0638564872f) (w 0xec611487cc875f 0xe66012839905ed 0x10e421e820b0385 0x25e05f80968387))) (q (q (w 0x82e1bd8385001d 0x15da1d9c0e304bd 0x263a1dac74b0012 0x740ee441d829a) (w 0x2e41cf401d8046 0xdd40ad84128843 0x206429e81cc892b 0x14f61f983a8894f)) (q (w 0x38c130854309f2 0x19b411184a68ab7 0x129e0ce844308b2 0x25f22adc55b0cb1) (w 0x13e41d4456589f2 0x1e1407385778a86 0x240c3da83ac8b0f 0x12c432a45c585fa))))) (q (q (q (q (w 0x19c425586608bd7 0x114110893e8c5b 0x19c60ce88e48c9f 0x133233dc0d30db9) (w 0x67440c46ad87e6 0x194422c866c8d8b 0x67421d867108fe 0x17ac33046dd8886)) (q (w 0x71c26145eb91ea 0x136425c46df87ba 0x1bde22184b88dd7 0x129c32546fb89b2) (w 0x1bac26c86690252 0x21ac32c41298c8e 0x12c0e785210eda 0x66c0ce81290ca2))) (q (q (w 0x1bec2f585df0c8e 0xbf42b2858c8253 0x198433286591206 0x4a4320845f0ca2) (w 0x6742f585df0dd6 0xfcc2e241298c8e 0x156a253c19d0cca 0x4a432e8647033a)) (q (w 0x195401d87dc8ab7 0x16342ae82ed0626 0x240c17e837301aa 0x1984332866d094e) (w 0x110c22f845b0ca2 0x1964094865d033a 0x129e25c855b0bbe 0x15042c586dd0cc9)))) (q (q (q (w 0x12e40ce80e304c2 0x20c0a2455b8c8e 0x188c2dc80e707ea 0xa840a5817d0322) (w 0x191c14782d705ba 0x20e10b81290cba 0x116433286710ca1 0x20c32582230cda)) (q (w 0x162c28d81cf039a 0x6742a085430a4e 0x110c25386410336 0x20e2ad85df0972) (w 0xa3c0cdc17d05b1 0xa8431186c50c96 0x20c130897b01ce 0x156c2ef8647033a))) (q (q (w 0x73626d80838cb2 0x11fc26983f30cb1 0x135c33681290cba 0x15142d886650106) (w 0x191c155819d1032 0x133a041c1cd0c96 0x20c31641298a7e 0x6761f988368107)) (q (w 0x4d20e6c0cb1149 0xefc24c413582ae 0xefe1f9840a839f 0x20c32184b30cc1) (w 0xf2619e83c88107 0x122a24cc05d0221 0xd7e25084a906be 0xe62250c8b71169))))))))) (q (q (q (q (q (q (q (q (w 0x32c1d74345868a 0xcfe1a0833e8733 0x1bf21a0c3d10b31 0x4447343af889a) (w 0x12a633187d2894f 0x13ea28dc16b0c9d 0xff41aa44fb8892 0xff622486f886ab)) (q (w 0xd522adc3f312dd 0x5bc217435586d2 0xc8c012893c885f 0x20c05089188acb) (w 0x16e61f287ea8b33 0x177e45c88330bdd 0x1faa2f5c1bb04c1 0x16e44a043d587aa))) (q (q (w 0xd94189462389ae 0x16341f5855d0846 0x6ec07189030ed6 0xf64355804b05fa) (w 0x1d7c07186aa8627 0xc4c366885b07e6 0xbf436784430c46 0x1b4426b89410d96)) (q (w 0x19e422c86c70096 0xd62189c5e908b6 0x188e06588d912d6 0x12e422d89410626) (w 0x1df44be431389ae 0x190617e80ff0c5b 0x190e17e80d90755 0x2342323c77f01f9)))) (q (q (q (w 0x192e06588d9012a 0x3fa327c2fd0871 0x1cec48f40ff81c6 0x195606c83a88ca3) (w 0xb9a1d5c2fd0755 0x142405842e781a6 0x258a058c08309d6 0x12ac39b44eb818e)) (q (w 0x196625587388a13 0xe8232ec4ab0e75 0xcb419b82e507d2 0x17b21d0c19f0196) (w 0x192a330c0ef01da 0xb3c16981dd0f3e 0x199606582528c97 0x75c0ed864b0221))) (q (q (w 0xe820ebc6650196 0xa34147867b0246 0xb3c0ec81108247 0x48c034893a859f) (w 0x48e06582cf03c6 0x75408882d30971 0x199406581d70246 0x180a091c0cb04aa)) (q (w 0x16d20eac5b702ce 0x56e0ea815302b6 0x7561bc83750e19 0x38c07280e90161) (w 0x75e3d688b48163 0x98a08bc11709a5 0x16a167c2b501ce 0xfec266405b85e6))))) (q (q (q (q (w 0x104c19e840e8743 0x4560418114899b 0x13da242c0830909 0x20c27744f78106) (w 0x13d604184f489df 0x14c2297c0830a5d 0x20c0f345318106 0x192e04187e283cf)) (q (w 0x27a334c0831245 0x20c06f409f8106 0x1c7426b871a8107 0x19b6266832881bf) (w 0xf261e484f30ae9 0x13ce22f806903c9 0x15d638783750bb1 0x224c338c9290b61))) (q (q (w 0x230a362c15d055e 0x125a36ec47f088a 0xfcc26946f986e6 0x1bf607186468df7) (w 0x4c004800f0bd9 0xa8c33445ed8e66 0x10c23b0c2c50596 0x374323443182d2)) (q (w 0x119c261415582aa 0x1df625887188ed7 0x24608780910221 0x215a12ec1bb04b9) (w 0x11fc3eb478b8376 0x1ed6256874e8f5b 0x7c43a785690ed5 0x107628b841c8ad3)))) (q (q (q (w 0x15a435284b30e75 0x15a632e874f09b6 0x7423b5c0e30a05 0x131c30e47cd808a) (w 0x3941d444c78e9e 0xc6019803081cb 0xce0b780e31261 0x1f4e1f989970759)) (q (w 0x9b413a8277098d 0xd418444c788ce 0x9bc13985308faf 0x1f763b287548fb3) (w 0x1d3c3d6c4450f59 0x1ccc27184d90e96 0x1cec25c87270066 0x1b5410b86bf0556))) (q (q (w 0xa7a3f1c5690e86 0x44412984bd0272 0xd64065879d03b2 0x12e42b481f503da) (w 0x1ccc23f86fa83b3 0x1d3c26b84d90e96 0xb0c2a38787095e 0xaac0ec86a5098e)) (q (w 0x1b5410b87270d7e 0x76625c85690e86 0x76438c84b10e75 0xc920ecc7e30bfa) (w 0xbf42fe870b00ca 0x1c9c27f803305f2 0x12e4271849f0e66 0x1d0c2b486d5042e)))))) (q (q (q (q (q (w 0x7c40f682450486 0x1a242b487430376 0x79a0ecc1d90d7e 0x206c19d4487890e) (w 0x43a24fc09112ce 0x17f42a281931092 0x240c01d804b0b1e 0x1afc0dd82ab05de)) (q (w 0x90c34486d5042e 0x123446482fd0e76 0x7c42b481ed048a 0x1afa121c74303b2) (w 0x90c39984ff8016 0x91424688c905fa 0x1a240ec81f103da 0x1c9c2b486d50e86))) (q (q (w 0x90e1ec877c83db 0x11b43a784d911ee 0x165c37c84930e66 0x110c10b864f0ffe) (w 0x11fc39d845f0e16 0x7640f6845b0e96 0xb2a0ecc7270e86 0x12bc35241ed8496)) (q (w 0x32c4808118848b 0x12e426d87b48233 0x1c6408c82448497 0x136c3a783390496) (w 0x4662fe84b909ce 0x16ac2b689710d7d 0x4641f9847f0d5a 0x1ccc272874b0e86)))) (q (q (q (w 0x46639384b909ce 0x9b426386650d49 0x16c40b48551058a 0xaac17084d30c3a) (w 0x11fc08c86d50d7e 0xfcc26b874b0e86 0x12e426c87330e4e 0x1cec3b382ec848b)) (q (w 0x1c2c1b982fd0eaa 0x15419d424b8e32 0x42c087889d0126 0x187431d8173028e) (w 0xea42a680d501ce 0x16ac2d7856d0afe 0x1afc15d82ab09a6 0x7d40f887190496))) (q (q (w 0x1d0c23f81190daa 0xcd420284d70e96 0x1ccc39383f30672 0x24e12284b909b2) (w 0x51e1f9837303ad 0x38c155864909a5 0x11fc35f81f187e6 0x17f426b874b0e86)) (q (w 0x1ccc08c86d50126 0x24e39384b909b2 0x24e049865d0e9d 0x147a08cc7650755) (w 0x20c20e1c1c309ea 0x7c41f987d3086e 0x1eca0fac0e30556 0x68c126424586e6))))) (q (q (q (q (w 0x92e17e86f28347 0x1ab42d5856d0ea9 0xdcc1df42bb87e6 0xbb4121873285db) (w 0xee4327858d0afe 0x119c260872708fe 0x1c2c39d87430886 0x24c22d874b08be)) (q (w 0x127a121c73b129a 0x175431d861d00c6 0x5c40ae81690bfa 0x1c9a19ac14b02de) (w 0x15a436a8335028e 0x1d2c12184d90e66 0x1d0c22f870b08b6 0x1cec4a680930d12))) (q (q (w 0x15a427f86d48487 0x232439382fd0486 0x1afa19ac0930e86 0x1754024822105de) (w 0xbf419a87330726 0x90c2b486d50e4e 0x24c39d87431192 0x119c3a58469094a)) (q (w 0x135c4a641d983b2 0x7663a5873b03b2 0xb2a160c2c10595 0x19243e042ef90da) (w 0x22d219ac2ab01c6 0x9b416143399056 0x163c3a785110aa2 0x12cc1d787ad0d4a)))) (q (q (q (w 0x12dc3a186bf0556 0x764111848d0126 0x1cec12185690daa 0x7662c4864e8127) (w 0x249a121c2fd0671 0x1f0c16143398556 0xfcc37442c38ef2 0xbf41fd83a68677)) (q (w 0xefe2bf87ec8727 0x13da202c38f0849 0x22d2212c0d901c2 0x1d944b844678f0e) (w 0x11b61e3886488d3 0x14ba186c2eb0619 0xe8a249c2ad054a 0x5c410840218042))) (q (q (w 0x131e3b2853c893f 0x159a074c0e909ed 0x138416e44ff80aa 0x640e9451f851e) (w 0x65428f4019802e 0x694139824c8a7b 0xe603c80388ad3 0x1e638183df0c21)) (q (w 0x180a03bc20d00ed 0x9f4126420d82fe 0x4b4162427d834a 0x24c0fb412d825e) (w 0x7de04982b6825f 0xa2215bc0931085 0x24c2af42898126 0xa0604982808abf))))))) (q (q (q (q (q (q (w 0xa422eac0931199 0x24c47442918126 0x187604988ec8bfb 0x22ba143c093050d) (w 0x24c004463b8126 0x197604986ec8013 0x3a117c093045d 0x24c009400f8126)) (q (w 0xa1604982848027 0x8ea109c0930425 0x24c1d8423b8126 0x24e049820a8763) (w 0x183a105c0ed0acd 0xa9c29746898012 0x11c6238865c8d4b 0x1976009800f0d11))) (q (q (w 0xb52344c0d50215 0xb6a356c1f70762 0x1b7c26246bf8762 0xa3c28f87d103fe) (w 0x9bc139852e8dab 0x62e0c588a48dbf 0x10aa374c16b0b69 0x2ac2fb438f871e)) (q (w 0x83430b40ab8d3e 0x5ec2da420d8ff2 0x61c2db46ed82e6 0x442376c6ed0c06) (w 0x46c097470b80c6 0xa2409f813d00da 0x4fe0c28628825f 0x179a144c3790b81)))) (q (q (q (w 0x46c35647199162 0x1ba09ec13d0237 0x4ec16a834b047a 0x1be08d81f7027a) (w 0x1b5208dc13f0d6d 0x3bc083413b89c2 0x8cc0fb410780a6 0x4fe0cd82dd027b)) (q (w 0xa4c14183b10bf9 0x71402981dc8337 0x1e6a0eec3b1038b 0x100c32e42d580d2) (w 0x30c0c5434b8802 0x17f60ed81108317 0x193a2bec57d092d 0x1ba356c56f0b16))) (q (q (w 0x1be146875b0fce 0x129227ec4fd12f9 0xfcc4b044a58912 0xfcc4cb83a88dab) (w 0x25d2399c0e30e4f 0x233a1aac35505f6 0x65409d473b8536 0x14c077879a8e87)) (q (w 0x116c27184b88e97 0x17402985668e9f 0xbde17b83268eb7 0x83c2b280370341) (w 0x117c27981e104aa 0xd6c17b44f380d2 0x108a17bc93d0656 0xcbc1a1842d0c1a))))) (q (q (q (q (w 0x159633384c10656 0xb1c2cfc5510b3d 0x8ac2e881650882 0xaac23f81c5042e) (w 0x1b3c13682870e72 0x1d3c3a185110e7a 0x1cec30c866309b2 0x21c40b486ce838b)) (q (w 0x1ce417e8251051e 0x15840e2872d0786 0x186412a80b7018e 0x1cec25887050d72) (w 0x8ae41282ec838b 0x25cc2e885970881 0x43408880d50326 0x12e439e81db08fe))) (q (q (w 0x76e17e84d90e9e 0x18640ed88990e59 0x94c147829b0d9e 0x14420edc73905fa) (w 0x84a143c4d90e9e 0x1cf436785d109ae 0x8ac0b481670c6e 0xfcc1e187b7132a)) (q (w 0x93c30c82870e5a 0x1ce417e81db0186 0x67c25887050d72 0x18620e2c52d038a) (w 0x52c258872d10e6 0xd4098810f0186 0x24f417b82f90612 0x12e427984d9035e)))) (q (q (q (w 0x14b40e2845f00d2 0x12b43874035872a 0x76e23f82ba838b 0x19ba115c45b0995) (w 0x1d3c39e424f8a8a 0x162c327873908fe 0x38c39c83ab0ade 0x1cf40ed8738850f)) (q (w 0x17dc143872d0456 0x14b425887050d72 0x16b43bc4287806a 0xb1e155858b0577) (w 0xbb63cf84d90a59 0xd441a4287850e 0x15be25687368883 0x94a306c4b10e59))) (q (q (w 0x1ccc04c87190536 0x1bf440747198c1a 0x1c6430683f302de 0x18dc26d84a88e33) (w 0x4d4258816d0d9e 0xea43b2857912c2 0xee44d085a4826b 0xfcc40780e3026a)) (q (w 0x110429687190c1a 0x183a01ac035050e 0x19ac0f1413581da 0x11062cf82c8850f) (w 0xd42cfc4b10d3d 0x19ae10d82c8806b 0x236a38cc9330201 0x3c41ae473b87be)))))) (q (q (q (q (q (w 0x181630283aa86bb 0x1d9e1e683dd0cb9 0x82a3bec4b50069 0xd6c184420b81de) (w 0x16aa191c323064e 0x22a430441d983b2 0x25e421d435b8d62 0x1ab635687548f5b)) (q (w 0x784107c20f0341 0x85c24b47b583ca 0x25cc4ba47c386ca 0x89c17747d185fa) (w 0x10b2177c16b008e 0x1e7c38243898712 0x5c41ba87a88fc7 0xde424b47558eaa))) (q (q (w 0x5c411382c88f53 0x1f603e808c8fcf 0xde40b887bb0fcd 0xa8e15186a48fdb) (w 0xa4c14181f70d7d 0x1fba09fc17d027e 0xffc0aa46a5855e 0x1afe0b8884482ab)) (q (w 0x1fe61bc82270afa 0xfcc07388d51221 0xb7409e82d88ffb 0x167a09ec1850336) (w 0xa3c2cf419b87ee 0x66e25a877d0336 0x147c16c81ff03ed 0x147e14783f683ff)))) (q (q (q (w 0x16920cdc19b0b49 0x1d620cdc19b09b6 0x53432345a582da 0x11c23acc0dd07fe) (w 0xa3c26d81950e86 0x136c37b819a88e3 0x19e411586d68def 0x66c3678449088a)) (q (w 0x1a420cdc6f70da2 0x1e3c35b46f78626 0x1fec1d881e28e87 0x200e17c893c8ff7) (w 0x158a40ac5b11169 0x206e0098009001e 0x46e07180dd0235 0x185a29ac5350499))) (q (q (w 0xbf4005481f82c2 0x108a414c69d104b 0x20ce1bd882b8806 0x97441bc53f0fdd) (w 0x1bf60b786fc9087 0xd2a01ec03d0201 0x218c3b38427118e 0x1d9e0b7884a8697)) (q (w 0x169e1a985a71215 0x1bc210dc21b0dbd 0x6600b80190a52 0xd52294c1710f7d) (w 0x344129435586d2 0x1f240e343698536 0x262417a84c5040a 0xf64260839b068e))))) (q (q (q (q (w 0x111c327434789b2 0x1be0bb806e8de3 0x1d6209ec4e10279 0x12c07f4759814a) (w 0xa6c061825281ff 0xf0c3f586108f7f 0xaa445647eb8772 0x21262588738908b)) (q (w 0x38c425c7270c19 0x1cec1f5878c90af 0x1cee0cd82ab0c72 0x1ddc1d4814b11d5) (w 0x98c2a1851709f2 0xaac1ef873b0376 0xf7e0cd815501c6 0x5841f5838f0b69))) (q (q (w 0x1ddc1d4814b02d6 0x98c2a1851709f2 0x13641ef88490376 0x38c0cd82ab10ae) (w 0xe0c40d438f901e 0x17241f584290686 0x5e4264851b0f1a 0x184403c829b07aa)) (q (w 0x13640aa862f0556 0x66c07187270e06 0xd0e3b8877680f3 0x38c1c7807902c2) (w 0x1e60cd880f0556 0x212430681bb0339 0x218a1c7c19b033b 0x19443c7863702fe)))) (q (q (q (w 0x15941e683dd0962 0x6721c7c835071e 0x6760cd838f09b2 0x1fb406a88a30ba5) (w 0x1d1431c83f30e4e 0xe3e155872f0bf2 0x1e440783050339 0x8840dc407990aa)) (q (w 0x1e4427419d82ca 0x6e6258868480f3 0x1dc407f407980f2 0x66c40782ab01c6) (w 0x1cb444c861881ff 0x212417e84b107ab 0xf7e0ed85fe87bb 0x10a62fa88250bf1))) (q (q (w 0xf72264c8250e59 0x203c0cd84290f7e 0x209442443dd81fe 0x259c0ce85d08853) (w 0x22f401d80b70ac2 0x3540bf879b0216 0xbf442285710c6e 0x12c439c86190376)) (q (w 0xfdc25c826d0886 0x66c15588351002 0x3fc40783dd09b2 0x1e642a80790372) (w 0x208a07fc4430ef9 0x67617c85ab0ada 0x254a1eec4b50d1d 0x1ddc430850f086a)))))))) (q (q (q (q (q (q (q (w 0xd4350834b0296 0x1a7434b862709b2 0x38c3938155096a 0xe320aac19b0556) (w 0x153435f80d50dda 0x16bc2b6857f0752 0x1abc26987fd0b56 0x1e8c11583f30d4e)) (q (w 0x55425a85e50d2e 0x66c25d83dd0556 0xd20aac0790392 0x1aec35c86c1088a) (w 0x5543588249060a 0x12c43f1434b80f2 0x38c425819a87bb 0x13641ee44358f42))) (q (q (w 0x38c39384350e06 0x135c1ee44358336 0x6743f743dd90a2 0x13cc0d78849127a) (w 0xfcc1ca883500d2 0x67642780ff07ba 0x1cd401a84450e59 0x8ac25c84d90e5e)) (q (w 0xd2c1558435033a 0x66c07f81550492 0x112c360415580f2 0x1df40cec22b0d76) (w 0x17e422585fe8697 0x1efc1ea43dd8456 0x1bf41ee873905fa 0x1cb41f9877d033a)))) (q (q (q (w 0x2154375819b0962 0x1e603c815501fe 0x14fc0aac3ff0d49 0xd0a0cec2ab0f0a) (w 0x252421e434381c6 0xf760b080fc87ab 0x10d608883450641 0x10f60b4816f0bb5)) (q (w 0x2a400280b1101d 0x1c9c40740a9814a 0x6ec41040a98152 0x6ec4ad83ae8163) (w 0x66c12480a88a37 0x1e442a860d106a 0x159642388068153 0x52c0c3887512c1))) (q (q (w 0x194086811101aa 0x113423f87f90b82 0xfcc33b86bb0d82 0xce421987f68ae3) (w 0xec032814b11be 0xe3c086810b0016 0x3cc393878f01aa 0x42a1c7c2ab07e6)) (q (w 0x35431285bd02f6 0x1a2c393878f0fda 0xfcc2b882ab071e 0xe3e0cd83050132) (w 0x42c01d814b0671 0x35428d4571821a 0xaac111844d0ae2 0x1a0c35b872f0e6a))))) (q (q (q (q (w 0x2640cd8305071e 0x213a1c7c0a900f2 0x6e40cd880f0852 0x3c20dcc38f0c1a) (w 0x44408681b102fe 0xe3e00f825510a6 0x26ac41a80a50b21 0x6e403c8099071e)) (q (w 0x2bc30440a590aa 0xaac42141b98d1e 0x10a624187f6871f 0xf560dd83d51031) (w 0x2ae03c84b10155 0x120e3c787270419 0x1b040c382890ac9 0x120c35b81b906b6))) (q (q (w 0x135c185819b015e 0x354452814b0f3e 0x2640528069021a 0xea2057c0ab00f2) (w 0x6e61f982ab09aa 0x1a7435086a70d1e 0x135c08680d5015e 0x1e404c879f00d2)) (q (w 0x2ae0cd80a50156 0x1a5c35084470d3d 0x29405584b5006a 0x136407f84b88157) (w 0x17e2055c0a50156 0x1f5c49e40af8e66 0x43427981af05ee 0x10cc269428980d2)))) (q (q (q (w 0x5a42bc88710f0e 0x1efc3f586110a9a 0xfcc0cd84d70e0e 0x1c34222870686b7) (w 0x1c1435882ab06b6 0x3fc1448703006a 0x2640528249072a 0x2a40cd80ab00f2)) (q (w 0x2a6052834b00f3 0x156c39e84470069 0x2a415582491092 0x2ac0cd80790996) (w 0x114401a40a9814a 0x132c05487350e5a 0x1e405280ab0492 0x3fc37580a501fe))) (q (q (w 0x3bc09a4079814a 0x2a64088696814b 0x2ae38a84b30d31 0x14ba07fc4b30e59) (w 0x191a09ac4930852 0x9cc09a419b81b2 0x1a1210dc21b04de 0x12cc39e426f8966)) (q (w 0xd2e2be84128513 0x1a9a1adc4b30cc5 0x160c44444298512 0x131c28744338a32) (w 0x87c249445181fa 0x9c413c852e8907 0xb1424182ca89a7 0x15541b7830c8907)))))) (q (q (q (q (q (w 0xe2186c3a507f6 0x38c4a2436f809e 0xfee1f98468874b 0xe9a234c4b30c31) (w 0xbfc3af43a785c6 0x38401e44d5807e 0x135607084d4807b 0x74a279c3e51099)) (q (w 0x9c409a41ed83da 0x4d6241822304f2 0xb2c16282a50cd1 0x146e07188768907) (w 0x7b62a8852b03d9 0x822097c175025d 0x5d626684130a1a 0x6622b801b0031))) (q (q (w 0x161a00dc3c50c95 0x148c1264209856a 0x3fc34e424d83a6 0x2ae03c80ab068e) (w 0x38c0b180a30c8d 0x148e3ee857888af 0x40c295c7dd0a1d 0x15361f982088a5f)) (q (w 0x39c1d9841d0a85 0x107607185a48767 0xaf22adc76d0b8d 0x17720f5c1e903d6) (w 0xe6a15ec0e701c6 0x1596260898908de 0x18e22b8c2fd08e9 0x15c4382454d8a9a)))) (q (q (q (w 0x211c2a684b30c6e 0x8ea2a6c7c910fe 0xd6c0fb457186b6 0xa4c141857105b6) (w 0x130c24e82dc8ae3 0x12e42a6817d0ae2 0xece15a83b2893b 0x11422a6c4b30e71)) (q (w 0x12cc30c80a302c6 0x26fa2b8c82701c6 0x21fc2b8857d87ca 0x14d4081449d893a) (w 0xc4a29ac2750146 0x8ec25243138a3e 0x240a252c2830c3a 0x57c2d145718376))) (q (q (w 0x67c14782508b0f 0x11d61ff847484a3 0x13f22c8c1bb09f9 0x108a2d2c1bb05fa) (w 0xdec2114407880e 0x171e1c284228b7b 0x6a60b081a90a69 0x1c1a1c0c3811055)) (q (w 0x14d618a870d089a 0x1a2c33e844b0d0d 0x113c2d246258a6a 0x19a6118861c8ca3) (w 0x1a9630d81630bf1 0x105235fc4d30ec1 0xb2220ac36d078a 0x1afc15382c98432))))) (q (q (q (q (w 0xb2615682c88d7f 0xa3c32284a50cb9 0x19763bd840e894b 0x1ac237ec1630eed) (w 0x14342aa473b81c6 0xa8a09ac4cd026a 0x87e16582c5043e 0x3961d380e501d1)) (q (w 0x2232074c0411209 0x1e1c1ab42a38082 0x9e410e82ca86af 0x133602c8562874f) (w 0x234a2b1c3c5013d 0x1d86209840f077a 0x19aa1d0c47f0741 0x155410f84d3054e))) (q (q (w 0xa9e071898e843f 0x276053809d09ed 0x1ba03ec37f00f9 0x119c2bc406f81a2) (w 0x19ae05f839c814f 0x1a8434f85710d2d 0x17da3b8c6750d1e 0x178c2f385f90ae2)) (q (w 0x11fc32747778bde 0xc3618684d28c9f 0x19123bdc59909a5 0x10c188425184a2) (w 0xbf432181c28623 0x25cc12c843e8387 0x21e427a42598ffe 0x90c36b443f8b32)))) (q (q (q (w 0x1e5c1f984cb0c87 0x1b1c25c84db0da2 0x1b1a265c4b909b6 0x190e1f986d10c86) (w 0x1e1626b879709b6 0x13262a684b30991 0x1a1c44a82430d15 0x20a4350478d8d06)) (q (w 0xe3a3cdc78d0992 0x1c0c33e870d07e6 0x12e426b879b0e0e 0x220a265c8810996) (w 0x132c23084d7093a 0xd94252479b81fe 0x5f42ea840b097e 0x159431383b907c2))) (q (q (w 0x162c1f9857f04ca 0x1a443b881bb0b1a 0x1a8434e86450cea 0x118426b83410f36) (w 0x127434742658996 0x99426b86ab0d6e 0x9ba132c4cb08c2 0x1a5400543418992)) (q (w 0xd04350869d0cea 0x99644080a904ca 0x19f433c849d0f19 0x17fa1a0c7850d06) (w 0x17a41f98243093a 0x153422785a50bea 0x1e1413283410152 0x1a5c32886748683))))))) (q (q (q (q (q (q (w 0xd04205c6a10bca 0x76c360434184ca 0xd043cd868e88c3 0x9bc41280ae8683) (w 0x1a0c32885f4893b 0xd04054849d0e5e 0x2a6132840b04ca 0x15e43b287ff0385)) (q (w 0x20bc209803f0086 0x2a443f41c385fa 0xd0626b83de84cb 0x109419483bd0f6d) (w 0x1a3a205c52f0142 0x2a61a380a904ca 0x179a132c6230bc5 0x188c18985f50016))) (q (q (w 0x2e05482fd04ca 0x1a0c33b80e30fa5 0x1822132c31305fa 0x164400286bd0816) (w 0x20bc1b683670ebe 0x5bc17e844f07e6 0x1adc05485b90096 0x99417e844f0b22)) (q (w 0x2e05483130016 0xdcc0b483bf0b19 0x17d42ed85e90eee 0x147c31185b90bfe) (w 0xfb42b142658152 0x20bc416801907e2 0x21041b98767037a 0x1b04304816f0446)))) (q (q (q (w 0x164435586b70d7a 0x14132878d0096 0x16e400586250a3e 0x2e17e80a90976) (w 0x12f41ce401989ae 0x17d2132c0cb04a6 0x164423043418682 0xc3408043bf85fa)) (q (w 0x15740b082c90596 0x163430b85510a32 0x90c1aa83690b1e 0x1cb439a82230496) (w 0x12c1df86e70e62 0x18943c682650682 0x2a400587850032 0x1aec31180ae8017))) (q (q (w 0x87a00cc72f0626 0xfb428b82eb0a9e 0x10bc080871907e2 0xdcc36886bb01c6) (w 0x12c00c87450a3e 0x188c352861b0bf2 0x1d0437780a90b72 0x1a1c39c84550e5e)) (q (w 0xcc35d40198016 0x1d1413282230bf2 0x1a1c00c878509ae 0x2e054800b0e5e) (w 0x1ac200cc2a50c95 0x147c36380af83ea 0x1c0c05486230bde 0x4d210fc00b0e0e))))) (q (q (q (q (w 0x119c30885470af2 0x5bc1a5836b06d2 0x11fc13282230bde 0x1e1426b870d07e6) (w 0x1b6c33e8449043e 0x1c1c38187050e12 0x2e1a380a90016 0x19d2054c4f70ec1)) (q (w 0x138c3a8413584de 0x5c4209421f8e6e 0x99613f823a8497 0x199a137c4b10e41) (w 0x126c25c42eb865e 0x8140e383cd0982 0x108c19784c50982 0xe942a34205879a))) (q (q (w 0x1a6403c869a861b 0xcbe1a388a08627 0xd062e580470dfd 0x195a1aac4b30e41) (w 0xe5a1d2c65b00f2 0x3f21cbc92500f2 0x13f200bc101002e 0x4ca0e0c1c10606)) (q (w 0x3b42dd43bf8556 0xf36032805f0b6e 0x18bc2e480ed0999 0x444085802f079a) (w 0x102e14981f6879b 0x4de09b8267053d 0x1aca133c4b30ac1 0x11ca14fc6b500f2)))) (q (q (q (w 0x1b12211c5310b26 0x9dc362442584ea 0x163427c83aa84ef 0xf7408c850e8757) (w 0xd1c1d241198146 0x11862558560874b 0x11ce00680070022 0x9541cc84b10cc5)) (q (w 0x183a24dc19f001a 0x1c006849b04ce 0xdcc447449b8022 0x126c2f0449d85fa) (w 0x67e0cf83588937 0x19ca252c09505e9 0xaac15d44c98956 0x110622086f88577))) (q (q (w 0xb621d802d0871 0x3400380110b01 0x16840fa85948873 0x3400880070872) (w 0x10e4128864c8873 0xd6e239867306b6 0xae0b782230055 0x1e7a1adc35b0935)) (q (w 0xe94264443989ce 0x3400380110ac2 0x109a003c35b0cbe 0x154c016400d8796) (w 0x151440a40118a76 0xd6e32484d0805b 0x1bf2239c3db0735 0x17b40b185950866)))))) (q (q (q (q (q (w 0x26400a83b90b52 0xe7c1cd88d90292 0xb942308567072e 0xcb41988337124a) (w 0x56133860f000e 0x16020a4c0c9073d 0x1602172c059009a 0xe7a196c05300ba)) (q (w 0x236219bc09511a2 0x80c1af4397894a 0x1272101c1e903f6 0xd9c447435f87ea) (w 0xf5c1c4443387e2 0x8e01184988713 0xe720a4c2f30291 0xd1c448446187b6))) (q (q (w 0x129620f879e893b 0x236433d82f5114a 0x1f7c3548095073a 0x13261ca8347093a) (w 0x132424e86230d51 0xccc1f4449d868e 0x1d5c443432b8656 0x1f2c1ce43338826)) (q (w 0xfa61ca83b9078e 0xb3a264c4ab0d3d 0x127418944cb8a7e 0x25e41fe44cd8d52) (w 0x133626484cc87fb 0x6ca268c4ab0939 0x6640f181e1046a 0xbcc36e80a5036a)))) (q (q (q (w 0x1a441cf82e10556 0x229422f84db0d1e 0x1a84266879f00d2 0x4540a140a58d52) (w 0x6dc1b8836b022b 0x1b7408b82790a3a 0x55415787a70b62 0x61c0bd86070c4e)) (q (w 0x1a4c03281110296 0x11fc1f984450d46 0xaac34741438446 0x50c2df8379022e) (w 0x11fc1f9844501aa 0xce434741438446 0x42c086814b0076 0x136c34882230286))) (q (q (w 0x50e22284cd0d3a 0x10d4313817d0d21 0xc6c18e82b50556 0x1a3c1cf84fb062e) (w 0xfcc0a1839d0972 0x50e23f84cd0d3a 0x50c33a80a51371 0x133434e86a907e6)) (q (w 0x2941218696814b 0x296266869d07e6 0x1a820a1c2ab0db9 0xaac1fe40a5814a) (w 0x2cc008415588fe 0x24ac2a34011839e 0x6ec0168260839f 0xc5e25083ae846b))))) (q (q (q (q (w 0x1a3c34d86a707e6 0x1a7433a84db0f92 0x1a6435086a9068e 0x1a3a19cc6970b3e) (w 0x1a443508675071e 0xd1c34e83f30672 0x1a6c2cf86990d52 0x1a5c35483050d4e)) (q (w 0xffc104868e8673 0x199a104c6270d36 0xf643de87831346 0x167c34c86a909b2) (w 0x82610481410d2e 0x10d619c822b0d51 0x2940da80c9050d 0x1794034869f0286))) (q (q (w 0x1e7c26d869103e2 0xfcc21a86a70d5e 0x1a6c35082090d3a 0x1a6419c845f0d1e) (w 0x29635486970b3e 0x1a840ed822b0d4d 0xc2c00586a9014a 0x1a6c3548313014a)) (q (w 0x1aa41a38312814b 0x29626480a50d3a 0x12e2104c2250f99 0x8c4140422588b6) (w 0xfc27742878baa 0xfe43ae403f8086 0xce61bc88168627 0x10d61fc81570825)))) (q (q (q (w 0x23ba008c3bb0021 0x32401043bb8192 0xfe415a890c8043 0x5b42d144c982a6) (w 0x72e0e58174899b 0x5227bc2ab093d 0x17ca05dc0bb019a 0x23c2066c5f100f2)) (q (w 0x12bc39544fb91be 0x14fe25687508a5f 0x154e05c80c90661 0xbc61788387064d) (w 0x7fa193c78f0c61 0x7fe0c2828f09c2 0xe1e074803d09dd 0x171a083c17d020d))) (q (q (w 0x137c2be455d87ae 0x108e23184228ac3 0xe5a231c44b0c9d 0xbec21943978196) (w 0x158e22587d08867 0xc9219ec33d0791 0x2400a43c980d2 0x7a60f481ee8013)) (q (w 0x7be39080790e29 0x10b22b2c4af0e8d 0xf6c239831b8636 0xe6a239c4e7031e) (w 0x31c24c431b8636 0x95e06382568933 0xd437f867b072d 0x1a5c25c84430e02)))))))))) (q (q (q (q (w 0x16360dd88c4806b 0x1bfa0fcc4d903f1 0x1e40e24591895a 0x1c0401a86230dfe) (w 0x48201ac69703f2 0x7160b082ab0ce2 0x84205ec0bd0739 0x12ac35c416582ca)) (q (w 0x16e42a686a083f3 0x1c8c03c871709b2 0x36200800c8423 0x1c3c3a3844b0ef9) (w 0x127416a87510e3a 0xb56395868d0e9e 0xb5430080e30d85 0xb5639588f90e56))) (q (q (w 0x87c3be84450e7d 0x1a34204879f0e8e 0x1c3c223873e8b27 0x1c742c987470efa) (w 0x1bc22c9c72b0d1a 0x1cac1d5c73f0756 0x18122cac74708fe 0x16c4090459f8556)) (q (w 0x1b643618121849e 0x11fc2ca870f0872 0x1d3c30087510e8e 0x1cac3468593093a) (w 0x11fc1d5424f85aa 0x1c3c3a3874f0ea2 0x354395868d0f3e 0x166c38e424f849e)))) (q (q (q (w 0x18021d5c49d05ab 0x1b0c23f83ab0242 0x93c3cc821f0e8e 0x1f3a090c4090e56) (w 0x25620b5c16b044e 0x1944395421f889a 0x93e09083ab0c02 0x1d422c9c5eb0241)) (q (w 0x1c3c090847b075e 0x164c2a0858b049e 0x484071872a8243 0x4863a383ab0c02) (w 0x1b0a127c44d1181 0xf3c1db41218242 0x154427b411d823a 0x14642c183568757))) (q (q (w 0xfcc11a43b78a1e 0x17c27f423581c6 0x1d1c0ed870e879f 0xe4412084a289ef) (w 0xcac105848b0332 0x1e7409888a508f2 0x6b40d78397012a 0x116c129835903d2)) (q (w 0x1e7a04ac1210246 0x51c387448b89d2 0x5a404a87510916 0x1cdc09186d90e8e) (w 0x18842cd871d0242 0x12b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,815204864639705113),(2,67),(3,163),(4,981897982155833478),(5,1139527817136242775),(6,9445746396066267529375),(7,119860593524871),(8,32705024220259803067879527145807903401555215794208),(9,119860593524883),(10,9798992004),(11,1261025489527685125),(12,2150158270771006118245676999884844),(13,17614238568165740544017971682778382365),(14,792726454291046533),(15,99517077815433),(16,990909026278645893),(17,761199057473577093),(21,2292169806059659504054935750869000),(22,170981642264670),(23,87971199090823),(24,91819959591047),(25,3579060199205053530137),(26,1013419877589385268),(28,59847953106111429574983815),(30,10330568516987066195975),(31,14647043593583743614985),(45,7859249834636969386117),(55,64382421152935907599573149),(59,9961593115210722435078),(60,16979255381),(62,62569327548896197049720968),(63,188022998622275),(65,14647012062339038109700),(67,28412966809682178847457300),(68,53198639737299335484866695),(71,108312969494662),(72,87971199082632),(73,1013429776953188487),(74,623976489928871363097584959575),(75,959366236768223379),(78,15089733919008555704326),(79,168797668150216573936684183442075429158916),(82,1474612),(83,194071386447966),(84,479136350120297425260026517543042636890116),(85,139100301295703),(87,60450091446907640346058777),(88,31133418816193965720936477),(89,108211847831768195266109472),(93,99516339626118),(94,120960574529683),(96,5903665252851260727429),(102,139102449238040),(107,1396149973036507155),(111,1157541660789178452),(114,123625283051928447866822660),(116,10330361346456203501573),(117,711616023815725079),(120,10604437637),(124,11474018942780788867080),(127,15033172021),(131,7121204408210355814535),(138,26125523834744543262775689672621798926481331822614),(139,34156213156235533949059120),(140,255041944922882352690147565590),(141,7121168344774290382871),(142,1013431976647188637),(143,11806353092076257116189),(144,16913277052),(145,8265100717857529208985),(146,4058720597062372016160),(147,1720428389808480311),(148,20871757886),(150,11806335077677747380245),(151,626464157218677831915835392145),(152,905323041172668564),(153,2398355985748178763798),(154,12080971816),(155,9298154414233064145051),(157,9335065917328211648672),(158,9335065917327406284959),(159,77380587377125211902304409),(161,34155954888307702126534694),(164,117111478493317),(170,4169428086949677555753),(173,711654512695975969),(178,11806208975237504278545),(181,11806425149669824995345),(186,8032705744873831707113114852130845),(197,8301940156211544694937),(198,9445602263833278390417),(205,3468379716618840866835),(206,4169428079253096161311),(207,117110136397977),(208,11678310534),(209,1387199398966370324),(212,30527775260712291088408584),(213,14227906646),(216,94569275629700),(217,98967590576260),(220,34155954870289455326355478),(224,3837386685925652897799),(225,1159778962777560040827400522064850776775458841),(226,4058576463180920496153),(227,131957301805228),(229,8032705744873831626048321559461917),(230,7859218298442515480729),(231,176477925023799),(234,1080973868241920017),(235,4169428084752600662048),(236,14130701413602044862537),(237,508963389251969097),(238,477901076671890490673880834183),(243,1783483730447679532),(244,1135012671898640540),(245,12819210398),(246,8782540869556344792471200375939080),(247,16980279396),(248,4058720593213074628633),(249,103366643851432),(250,3800466176181140906009),(251,869299742987010207),(252,1024054),(255,9335065917328211591327),(257,1153054011328667813),(258,1153060607929073883),(259,25635987503),(260,89464680084040121072164881),(261,9297875169613139968124),(262,725163659088871452),(263,11879637126),(264,139103321694310),(265,9445602259984048185489),(269,1000289707808124493122297569312),(271,508963387104223273),(274,17181843625),(277,16980517033),(279,869296994543485073),(282,34155954870289454655152153),(284,170427993546777),(285,1085473625552068770),(289,508963389050642505),(290,15200626076827186176032),(293,12986944728737795022865),(294,257509664014224383754369138696),(295,13577312604388663361577),(296,139101174259764),(299,846776246755074181),(300,1022571721747150195295640870967),(301,19647332212727234408218646),(302,1396172513494884393),(306,8892199942172083364002),(307,80273342496821),(308,238048629940246),(311,704597),(315,563003284097769503),(318,11363433064927097757716),(320,869298643609600157),(322,959366238110498973),(323,633898145015986920813239722141),(324,16107044917),(328,9445602263832338882705),(331,3481969),(332,12987016787982039588881),(334,23690199102),(335,16980279350),(337,10330415394599735599109),(339,84628017354219986402648089),(347,9445602257235269116061),(348,869282149525799048),(349,1909588371324805175),(350,711652309847171095),(352,29319919527907518755242016),(353,4169428067158266970160),(355,1616854395545722935),(356,1441187618040913952),(359,1396163716931960863),(362,16913170556),(367,3578916065323333632017),(368,139102516387993),(370,689131017068421206),(371,7859209291242790887558),(373,1153060608935690459),(374,123708548390997),(375,34154847921514998585786385),(376,8892375595753301155976),(378,112163609419908),(379,8560244127135177965700),(386,16980517065),(388,13826056326),(390,1445703313504264217),(391,11806208975238779346969),(392,99135754586070623149301765),(393,3579082725449527459871),(394,131948442361897),(395,508963389050380329),(397,77379849651505492565500064),(401,1044945627622998150),(403,954849988260298807),(404,15053020595190753755202),(405,1135030266232430748),(406,761192459464155222),(407,139103321112629),(408,932334193106534532),(409,240188780329932554224498057238),(410,423386198091161625),(411,117111411482772),(412,106389641527148872808505361),(413,12618009843414642122777),(414,2515281262251981731508037960089628),(415,14295900365),(416,7822320286348798533641),(417,3210012722241076404244),(418,14832672917),(419,16980386005),(421,279807698175895012607363776544),(423,16174883009),(424,12986944728737324933137),(425,25636462686),(426,704565),(427,1860180166660710432),(428,117110136406169),(429,51681207705622),(430,108312499789957),(431,279805582297411222430007156758),(436,139102516584605),(439,59848063818106017361830023),(448,9445818456959310487711),(451,8052809885368284702762095335383058),(452,9445818456958840709280),(454,905316444572688534),(455,4169428083101386858537),(457,1540287703517159497),(459,959376683940651140),(460,815235655193903188),(464,1720437186975457367),(466,16980385955),(467,11806208965891655467037),(469,15975317252734145863697),(471,1612350795918270505),(472,869296994543542434),(473,3209981195944106106905),(474,1080983771162443888),(475,154487893909536),(477,117108257136773),(479,292766964819165206),(484,8560226109437932544153),(486,5903647235698736742416),(487,9298064320797154025596),(490,3837386676580475396137),(494,10330469431197724491796),(495,72541157451000251958239256),(499,15571099841),(500,7859002094869243732020),(503,16107864176),(507,1153060605445709992),(509,1860039978256883737),(510,4058747622507218919465),(514,8302034753246343725201),(515,633893310309017315153433600161),(517,9334921801041160978591),(518,12987449133546267705376),(522,12986944719391476154397),(526,84628386433217748785111057),(528,117111142949011),(529,37480722248663321169739820),(530,436884901539864605),(532,16107602032),(535,18777455051249496808386898365258080264),(536,12987070831177568362525),(537,3579060206902842753046),(538,1585320400517324825),(540,123708548587689),(542,702645111263600673),(543,8215069157966257656968425051930630),(544,2292184663456931848695686485114912),(552,3579060181061098192916),(555,29319919505384022590332953),(560,123709353599124),(561,1612350795918532681),(563,227056735281246),(564,10469416988),(566,12987070831177568067609),(567,130305551278212),(568,1139534413736353945),(569,8597196165376288235677),(570,47833453879327),(572,138554371571884),(573,16175079625),(576,33249297426092078395867158),(577,122113314174702019414401056),(578,33551491928950896100589612),(579,14610321264217631965228),(583,9445746396615486775456),(585,1819512527936544812),(586,12986944728737324982289),(588,815244452025278597),(589,1335320),(590,123709353566332),(591,11806353092076256960529),(592,197369921331294),(594,1013431425683497121),(595,959377233696587923),(596,9445602259983846375440),(611,227055661408278),(612,436899745081057309),(613,1724926489730007071),(614,10330613570575056158737),(616,123709353566309),(617,14905446628856040898589),(618,3468379739159299039239),(629,815239503753126021),(630,436879402975092761),(631,1787965337157812228),(632,29319919527889374464344072),(633,9335052420825128099997),(634,1823994134176776196),(635,9298059801252393132119),(636,3514711),(637,1080969473349263401),(638,31435871731111196889497625),(640,3547445),(641,227052842434582),(642,3318031),(643,3547409),(644,138553498312800),(645,120960574726301),(646,1585320401255530525),(648,1153060608935428277),(649,3449113),(651,3514649),(652,3547417),(653,86867257270295),(654,3547423),(655,1153060605781254312),(657,1589827299619561545),(658,139104328622261),(659,3481897),(660,29319919473864323226796049),(661,1265568126448885833),(662,2064469),(663,16912138293),(664,1842030525603495980),(666,131954817966121),(669,14610298737421724516418),(670,9335065917328211706009),(671,138554572144725),(674,3547447),(678,835637),(680,3547457),(681,7859245309593845407878),(682,14942340130748496445506),(684,29319919473846178935898120),(685,1860034479222349855),(686,9445746397715535339721),(687,869298644079460514),(688,1139543211171651741),(689,34155954825249611298553864),(690,16912269365),(691,1134987379439861884),(692,11363487112520941248532),(693,227055460081734),(694,3449175),(695,138553498271829),(696,108202661339699891323461673),(698,9298059812248247607377),(699,170980367065110),(701,257520848090887012944982867976),(702,1153060607123529885),(703,3514721),(704,80273342496854),(706,16913170532),(707,10330505459994743455761),(708,3449191),(709,3481959),(710,34155991790799199838478367),(712,116561655341128),(716,14942159953224739758086),(717,16912449621),(718,9445818456959444705440),(719,3800421132488285806614),(723,508965588745044016),(732,1153060607123431581),(734,9445746397716005118153),(738,31133566520765789206003734),(746,77380144655277888233537695),(751,900803498021822473),(766,8596943937406124630164),(774,15033172053),(782,1139516821281816738),(785,117110136438937),(790,1265559328744988697),(797,77378373754332164943773841),(800,255041944922837301300241268744),(801,8855337980865685413952),(803,3468379716618840883220),(808,3800421132487614603289),(810,1540282755445891091),(812,1024102),(814,860240861450698784),(816,8264857501485405077600),(818,117110606307481),(819,1153060608935690444),(820,9335137974922786513058),(821,120960574726291),(822,8276094660117651752209828521984032),(823,1396163717603188761),(824,1724914395572043808),(829,117110136447109),(836,87971199090711),(850,702645111599407137),(854,4058752127208505663561),(863,1000352269719158940293994381341),(874,436899747228549142),(878,4169428086951623770150),(879,14905446628856040955950),(880,9445872508402317099221),(882,12987503176741796053024),(884,5756032705080064180249),(885,16980443361),(886,725163654659670032),(889,1612350795918647366),(890,954849988058800183),(891,1139543209761308724),(893,1720435537305329726),(901,761196308224704657),(915,436896996973273110),(921,436896996973273113),(925,900767759061950487),(929,123151745474591),(933,1013402835562471559),(935,16175079593),(937,11806208974138932191261),(938,31133418946813199529811985),(939,2892057),(940,391859898906026009),(941,9297920205609078169724),(943,28412966809682178847457288),(944,8276094662233603991441753449431069),(945,106115020071060),(946,3383639),(948,255044061059611549399232200712),(949,1860034478551121945),(950,3383607),(951,2029313002488157380616),(953,2287643980713353723924),(954,210013230915615),(956,210014305050686),(957,2150098845719558013830939430526982),(959,154487692648470),(960,23019110462),(963,3383679),(964,7822108621017824526366),(965,93695551328666361425813529),(967,5838921759),(968,117111478452357),(969,117111478722693),(970,194071185047614),(971,141304223498304),(972,141295566454848),(974,120960574726297),(975,17181515945),(976,139103322054825),(978,176478999003198),(979,279805581928377254618262143007),(980,111225344864159682556985361),(981,495449291633688608),(982,495453140528119846),(983,77378632022259989718745104),(984,423374103261970464),(985,1855536379099480096),(986,1044928033289470086),(988,77379074744117759553290256),(989,1445708813008764960),(990,139102516781257),(992,210013029670967),(993,13577744987886713684072),(994,4169387534761150717984),(995,10201571352),(996,17181843657),(997,689132662241525788),(999,1441187618577842208),(1002,7379386762146062336052),(1003,13826056343),(1004,15089914069593136472110),(1005,689132662241542196),(1006,1860043277261791305),(1008,8855126288044705611828),(1009,140748830572616),(1010,117110606307475),(1011,11806425167262682431505),(1012,1153060607593291957),(1015,1720437186975481918),(1016,139102516387988),(1017,1044947826982305928),(1018,3416373),(1019,4058707070319363227680),(1020,34156213156237184156049425),(1021,8560158547195238596744),(1023,3383655),(1025,8560244123832280973383),(1026,194070111248406),(1028,869294244422164616),(1029,689133764974657566),(1030,9445872482559699689625),(1032,13422362677),(1033,13422796872),(1036,170428664832038),(1038,238047958655001),(1039,8264843959344669401113),(1042,31133418915280305019871273),(1043,10200981528),(1047,257520848090832965900962103304),(1048,51681207705638),(1049,9445746396615621025951),(1051,1400681613432176702),(1052,116558433525784),(1053,29319919527907518889558048),(1054,1544788004811014176),(1055,3468379737511575207961),(1057,4169428083101185531945),(1059,10603995231),(1065,12148121748),(1068,900799097895395409),(1069,864776896871931929),(1070,13614134027244725207072),(1073,9445746389468392456351),(1075,11806479192865823260701),(1076,10330424401798990340103),(1079,19647332181193240051105812),(1085,29319661174393150728486920),(1086,106389641590200916993515552),(1087,442421),(1089,12885426229),(1090,11275313192),(1091,10330505466592283009046),(1093,14228103252),(1095,29319919505397767626555414),(1096,16912449589),(1099,716158662482231443),(1101,14227767349),(1102,87971199107205),(1103,9335137999664684073136),(1106,905316444572688532),(1113,10330847735215691055112),(1114,210014305050718),(1118,99516540985477),(1129,123314603042287727034376258),(1131,1080973869248733255),(1136,3210026235789811384351),(1137,96718234826097955610812433),(1145,1134992874849968189),(1149,9445818439364506919072),(1150,139101174407316),(1151,210012559884319),(1155,141301472829541),(1156,11806425149670160670752),(1158,436900847075967008),(1159,13208337187766832390185),(1160,1720435537305067551),(1162,7674777890300112208007),(1163,120960574726277),(1166,905323041642455173),(1168,1044945627757215825),(1174,227053312335894),(1178,25637544030),(1179,116561655144520),(1180,117111411343492),(1181,117111411613843),(1182,8560244123836441755780),(1184,14228652096),(1186,227053513662486),(1187,154485746229270),(1189,14942340134597927993410),(1191,8892375589155761168519),(1192,1044949476249747589),(1194,117111143178387),(1195,197366699712550),(1196,4169432591648816554025),(1198,1024086),(1202,720663361822457991),(1203,87421443252359),(1204,14093821435703349223455),(1206,99517077815428),(1208,1540282755446136857),(1211,188573828309086),(1214,1540278906014588953),(1232,139102986444981),(1234,990909029500035205),(1235,11806353092076122857501),(1236,11806353092075787296797),(1243,869282149525799060),(1244,905316444102901908),(1251,139102986444988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693897,get4 s2693897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2542cd86230e39 0x24740178566828f 0x1342b3448b894e 0x9b4129404d80b2) (w 0x98c3b685470ea6 0x6ec3a340598552 0x82c31f80d500b2 0x4ac39580950d1a)) (q (w 0xf2c3ce40598d86 0x1506090873689ff 0x2294088893b0eb5 0x1da43a345938196) (w 0x255431f83f505d2 0x1c3c2b3820b0e56 0x122c06a803b0776 0x32c085802f0222))) (q (q (w 0x122e2c9868d0a82 0x4344dc84a7079d 0x1f9402643cf8196 0x127c16285d904da) (w 0x156c395404d8a82 0x52c154804d0a8e 0x434346863f0916 0x51c395404d8196)) (q (w 0x32c2458189028f 0x156c02686d88ab7 0x24ec3ad810c809b 0x134361455b8196) (w 0x96a026c3cf0ab6 0x61c0dd85d90442 0x3c402c86210e8e 0x52c06586d90552)))) (q (q (q (w 0x122c02680d50c7e 0x51a02cc68d0d86 0x41406580591012 0x1e72026c48b009a) (w 0x25406582530272 0x122c065804d0e56 0x2142828076809b 0x1544283849f0d7e)) (q (w 0x223c20982ff0b06 0xfcc02484330442 0x18843a6870f0aea 0x15043c885d90db2) (w 0x3540bd81410296 0x25434686c30416 0x5f40b980cb0e56 0x1d1a02cc48b009a))) (q (q (w 0x15041e7870f104a 0x1a340be86d900b2 0x1340b980cb012a 0xb5439586c30916) (w 0x166423840e809b 0x1eb203bc04b09e1 0xeac2d840858376 0x153c2bf8356812b)) (q (w 0x25409341058a8e 0xaac0dd8830812b 0xd9c17d882e8273 0x82e1b38412828f) (w 0xb6a110c4ad0e21 0x96e27282d904ca 0x4ec0f9c1f30475 0x8ee0ca828f0a7a))))) (q (q (q (q (w 0x7ce11f828f03e5 0x892132c26f0e21 0x157c052422589ca 0xbee14780a48553) (w 0xc92042c2ab0109 0x6d417c81e30f86 0x162c14b843b0de6 0x1a04034845f0576)) (q (w 0x111423f82ab07fa 0xf5c247839a8577 0x55c1fa833285ff 0xd5e1e1871c8667) (w 0x14b21b3c16f0265 0xa1c15b439b80f2 0x2943118936850f 0x12e4382845b0966))) (q (q (w 0xa221d5c70d09ca 0x1544b243c3869e 0xf0e1e183aa879f 0xf3c1fec0ed0029) (w 0x122e255873c8867 0x2942928751069e 0xeae1d5834f0786 0x1e2a1e1c39b0e35)) (q (w 0x116c1ff867d0aee 0x18bc06d84b90e02 0xa842f786b10e0e 0x139447d825b03ee) (w 0xa3c0f982dc891f 0x123e1a7848e851f 0x123e247834f0ca5 0x127e05285250a7d)))) (q (q (q (w 0x11b430f80d10ec5 0x13c60dd876b0af2 0x1d943b584370675 0xf1c23687ab0af2) (w 0x1a2c037861f02c6 0x1c3c7863d09e2 0x1d443a2872907e6 0x53407c406f8a4a)) (q (w 0xc8431e803b059e 0xed4215836110c6 0xd141e580990126 0xc6c4b6861f002a) (w 0x6ec239879305fe 0x1a2c25384b901c6 0x1cd421c84e70e52 0x127c38d874500de))) (q (q (w 0x123c38685ff0d82 0xa24049c3ab014a 0x33e067879081f3 0x107207cc34f01f1) (w 0x53607185030a1e 0x24e04980f91021 0x3e638980790add 0x8e6287876d0471)) (q (w 0x224217fc34f1021 0xd3c2f7431b895e 0x6140a6870286c3 0x177a0a6c62f0f5e) (w 0x13b43b78703032e 0x19f40dd814b029a 0xd8425c86b108b6 0x2941a784e50e0e)))))) (q (q (q (q (q (w 0x5361d5809305fe 0x5360a6834f0e01 0x1cd4037c06f0785 0x1bc2ff42ff8872) (w 0x145c459896c80df 0x1e2c38d85430f26 0x1d1415a8759008a 0x65c30f863d0bae)) (q (w 0x1bc39a818f030a 0x52c07182ff0d16 0x5342ff870d0126 0x1b040a687290756) (w 0x1160a68429029a 0x11e2037c4010239 0x12bc05240938692 0x5360268600823b))) (q (q (w 0x6161e083c70c25 0x63e16486df0905 0x1c7a17fc11d0241 0x12bc2a0434980f2) (w 0xed63ca840e86c3 0x18c21e0c4ad0e29 0x20f41d643c3895a 0x269405e8014875b)) (q (w 0x100632a8386817b 0x1b3a20ec0c508c1 0x12ac30c44298956 0x184c03c86148857) (w 0x1a14258867e886f 0x1a14255868c88c3 0x600080a488e7 0x222a199c0dd0665)))) (q (q (q (w 0x18343894479895a 0x123e02385588907 0xf721d4c3ed0751 0xff408543dd81c6) (w 0x127e113852887db 0x1b621a4c3490e25 0x94c05244ed895a 0x259c27583ec89e3)) (q (w 0x2c38a43ed82f6 0xa7443e44eb80f2 0x3ae07180ea853b 0x1b52282c27b0389) (w 0x1414365450782de 0x7f403945058c2a 0x22039c08d0116 0x38c2834009801e))) (q (q (w 0x260098008801f 0x1b2a009c4ab0241 0x175a045c6c900f2 0x4b407e41d583aa) (w 0xf84004412d8a1e 0x20742d841fd87a2 0xe161c280088a0f 0xa1a11cc23901f9)) (q (w 0x482143c17709ca 0xbdc3eb452983f2 0x24743ce83c9071a 0x14121c6c45f00d2) (w 0x15b423f87c712e2 0xe3432c87c10b56 0x106420b841b0852 0x10e41f582ff0f3e))))) (q (q (q (q (w 0xbfe29481211026 0xc3c20c838d0bfd 0x2943cf84170836 0x9ec2d88551095e) (w 0x1b5c30f82ab0f82 0x204c21c852905fe 0xd217fc12107d6 0x48201ac0a50316)) (q (w 0x1c820c5c4390852 0xd425585f7066a 0x4840c584af07d6 0x484409852905fe) (w 0x1bfc03c8700806b 0xbfe01a818b868e 0x19ba19ac7bd0ccd 0xbfa1c6c2ab106e))) (q (q (w 0xd601a84d90f3e 0xd217fc4e30f3d 0x164409040358e9e 0x204c09043c98316) (w 0x7321e4c3c9068e 0x12bc052879d083e 0xf2425585f70fc6 0x7343758540839b)) (q (w 0x7361e4845f0812 0x1bac20bc4790241 0x7361e4845f039a 0x952102c4d90409) (w 0xbb41e440bf817e 0x1e84009871485db 0x78a176c3c905da 0x80403981a1048e)))) (q (q (q (w 0x94c05f831903d2 0x19ec1738331073e 0x12ec21c845f023a 0xc1c1bd83db000e) (w 0xf2c00483630792 0xf2425282ed07ae 0x2fe0b086e880e7 0x3540fc8429077e)) (q (w 0x214c1368137012e 0xcc425780a50fca 0x25440338057068a 0x12ec22f8325063e) (w 0x241bd8073000e 0x10e41ed83d70796 0x1ce1e482ed039a 0x151c3c387790915))) (q (q (w 0x25e32c82ab058a 0x2fe0a58405017d 0x2fc04b827b0855 0x25e21c842903f2) (w 0x1cc04b850b0239 0xd41e482ed039a 0x22039c3c905fe 0xf64102855d0b7a)) (q (w 0xbb4039854109b2 0xd61e480350812 0x16144a089070f3d 0x1ce4a0879f09b6) (w 0x29204bc28d0149 0x199405240bf8c46 0x4de1e882ea823b 0x1eaa0d0c5071221))))))) (q (q (q (q (q (q (w 0x4d20e6c3f302c6 0x221434684db0a3e 0xb6c33482d8826b 0x34606880a483d3) (w 0x4d433c81f50d0d 0x8161f8820a826b 0x292061c0c30149 0x6b405242478f3a)) (q (w 0x94e12a80a4835b 0x29212ac27f0149 0x32c052427f8516 0x2de05b80a48197) (w 0x292063c0c70149 0x6bc05240d381a6 0x6ce12481b2835f 0x292145c29b0149))) (q (q (w 0x22f4052428d90a6 0xb9e31d80a48537 0x292175c5110149 0x24ec052401f803e) (w 0xbfe25380a485db 0x29218cc7930149 0x1ee40524285850a 0x84e10980a4863f)) (q (w 0x292198c4a90149 0x2474052436387ee 0xf2e3f480a48793 0x2921e8c8fd0149) (w 0x4c405243998732 0xd661ac80a48263 0x292091c1230149 0x14f405243d78b72)))) (q (q (q (w 0x4ee09d80a487ef 0x292202c9a10149 0x11c4052436986d2 0x106e28f80a48833) (w 0x292055c2490155 0xe5c052419f833e 0xe5e33580a48493 0x29220fc9550149)) (q (w 0x7fc052442b8fca 0x2ee05d80a483ff 0x29221cc4ff0149 0x13405244718932) (w 0x95e12b80a4809b 0x2920a6c14d0149 0x8ec052428f851e 0x96e12d80a48477))) (q (q (w 0x2920f9c1f30149 0xfb4052448b8a4a 0x126648b80a487db 0x1c42052c50b0149) (w 0xf8c0044327864e 0x12ec29743d387a6 0xf8c197872a87c7 0x7160e28614865f)) (q (w 0xf8e31880790c65 0x129638b80790e45 0x10021bdc37b0709 0x151c2a587650a26) (w 0x47c1d38492870b 0x5a42aa853b070a 0xe161e283bd07e6 0xf427785990335))))) (q (q (q (q (w 0x3a4152849303ce 0xedc08f83a70592 0xfcc0b48385020a 0x26e04d819a807b) (w 0x13aa074c0450dad 0x1c4423d86ff0ae2 0x1b22082c74f0cfe 0x226c11d810512ae)) (q (w 0x195c3a7867f0376 0x1c6c073835e820b 0x1bfc0a5822b0c62 0x1acc3cf82dd027e) (w 0xbec32b84db0e2e 0x1aca11dc3f70e26 0x22d438b435f8f1e 0x10cc1cc810a870b))) (q (q (w 0xfde0be83c9079e 0x1b72200c0790b35 0xb921fcc3f9056a 0xb96085810f016a) (w 0x90a219c4af0801 0x9d409944a787fe 0x7a420585d48953 0x134438841e989be)) (q (w 0x94a205c72104de 0x1e7c19bc0cb066e 0x13be257822109a3 0x24408880c90b01) (w 0x13fe031817b12ce 0x5c611381710881 0x9a40c380d505c9 0x25a421285b10c2a)))) (q (q (q (w 0x5c42e684ff0c66 0x11fc155840b0e3e 0x1cac11587290896 0x3c449c41718e46) (w 0xbb4196810d09fe 0x12f412b42278196 0x50440581af0932 0x44408682270332)) (q (w 0x32c26882ed065a 0x102c185817106d2 0x1cac13787110d96 0xaec390417192ba) (w 0x8ac39481710e02 0x1b2c391895d0e56 0x13020ccc6b502e3 0x185423581530dca))) (q (q (w 0xa5c2bf880d0922 0x45c2d685af042e 0x112c23f83730fde 0x211c3cf87010e46) (w 0x18cc15a840b0e3e 0x196c0cc84db027e 0x8ac39441178d6a 0x13bc3954117822e)) (q (w 0x2e41104227822e 0xae4110c10b065a 0x95e08b872b0332 0x3bc19680230f69) (w 0x50412b80ed1016 0x2272011c227096e 0x88408740f181e2 0x1c0424a85cc8443)))))) (q (q (q (q (q (w 0x16bc2bf806900c6 0x211c35a86330eea 0x95e205871f0046 0x9ac2e6811305bd) (w 0x1fec16682d1047a 0x2442c0803103c6 0x3c411080d504ae 0x89c25b80230c66)) (q (w 0x102c38f81170e56 0x1ca2011c6b50332 0xf1c189822506f2 0xc408b872a8063) (w 0x5f430a85cd0c66 0x8c0a581890322 0x102c38f81990d6a 0xc605f82648047))) (q (q (w 0x47c16483a70031 0x8c018401982d2 0x7c088402386aa 0x6e1de801a803f) (w 0x11fc1f9885d092d 0x2461bf89148063 0x3ae28d80eb0d69 0x242089c4890945)) (q (w 0xc042b5405180a2 0x14c43b0409187e2 0x47e1ba824a822f 0x6260b086710ef1) (w 0x1a020ccc3470d05 0x178c33b8199026a 0x4d425980be826b 0x4d623084730d0a)))) (q (q (q (w 0xd20ccc0790815 0x7ac16b42218616 0xcbc03c889a83d7 0xc2c27080350836) (w 0xf6427083ca806b 0x101c2164225806a 0xf64270813706f6 0xad44218738844f)) (q (w 0x20cc1f584b30c6e 0xd3c07482270b7a 0xf6418584e1057e 0x88409a8225006a) (w 0x8861a38838806b 0xd1c11081991135 0x4f43c783e28443 0x1c843288135027b))) (q (q (w 0xd1c01a818b074a 0x12d438b418b8442 0x62e25983470316 0x332110c4b303dd) (w 0x1bfc38b81050ca2 0x4d4005822580f2 0x4f2113c035065e 0xcbc1138007068e)) (q (w 0xf440658326827b 0x62c0cc825103fe 0x7fe1bb85628333 0xd040ff874f0e35) (w 0x4d409d81970b96 0x1c4438b80e30ca2 0x1bfc0cc85f10316 0x7ba01ac347006a))))) (q (q (q (q (w 0xd601a83950962 0xbaa09dc3470355 0xc3a0c5c4d90e9e 0xd1c06641978556) (w 0x9b418681968333 0x6ae1a38436832f 0xa2c0d581970331 0xd1c364418b8316)) (q (w 0x62e01a80790316 0x62c09dc13b0e41 0x5c601a81710317 0x5fc14d87890215) (w 0xd1c1f1874b0732 0x5c403c818b0f1e 0x62e071808682e3 0x5c41aa84090155))) (q (q (w 0x99432884a48157 0x2ac09a8347019a 0x22c0aa871a819b 0x2c11284eb0e2e) (w 0xd4066840b00f2 0x1e605581350616 0x1bca055c0e30b3d 0x19400540cd8942)) (q (w 0x36c11c406580c6 0x13d40c740db82ae 0xd5c31041578546 0x87c3944171830a) (w 0xd54000418f8e46 0x8c2f9813b0e3e 0x10c04181ca8003 0x15fc08180fd082a)))) (q (q (q (w 0x8ac09a40438a2e 0x106a000c00101fb 0xb6a09dc4db06aa 0x1ad20cbc22f0302) (w 0x4d409d86cb031e 0x714365413b8002 0xbac13682fb0516 0x1ca423f80230be6)) (q (w 0x63e35a87230002 0x97a0ccc2ab0d69 0x1c8c394847f0252 0x1b2c00086b50332) (w 0x42094c18f09b6 0x10ac30a87110086 0x741b780150176 0x85c2e681b505f2))) (q (q (w 0x1f3c0b5843b0de6 0x16bc2a885890afe 0x1b8c39285b10b56 0x111404c816f08fe) (w 0x1ca423f84cf0e52 0x8c2f981990e46 0x354075872109e2 0x8c2f986b50252)) (q (w 0x136c365813b0002 0x460c784d90e3e 0x17cc39182ab0311 0x9b414586150046) (w 0x63c26d86cb0022 0xd5435a80010e52 0x460f281348003 0xbec00ec4ad0099)))))))) (q (q (q (q (q (q (q (w 0x4a642c81d48177 0x18f209dc4df051d 0xf1c360861f0992 0x18d20c4c7350c3e) (w 0x5c448641998e86 0x66401141c5908e 0x7e0ca801e8333 0x6541f385fd04a5)) (q (w 0x67c32b401f803e 0x185c0a785ce832b 0xe120a7c15b0c6a 0xfcc19c85790f0e) (w 0x67e30985cb030a 0x67c0eac123017d 0xbec02680970046 0x7940ea871283cb))) (q (q (w 0xbec026801f095a 0x11342c641e589e2 0x1c5c359831f044b 0x20409a8023017e) (w 0xc7c0a981c4844f 0x89c091822f8c26 0xb9c15084ad0332 0x79404081910426)) (q (w 0xbec0268097000e 0x1c2a0f2c01f09e2 0x2fc11742278322 0xb9c0cc82a1044e) (w 0xbec04b81950426 0x644040801f09e2 0x64405d84f08323 0x6461cd80228177)))) (q (q (q (w 0xec411880bf0e35 0x65415481f705b6 0x95413f817d0322 0x1aca05fc1e509e2) (w 0x3e425681c50dea 0x2ec05f814f03aa 0xbec02680970046 0x66205dc01f09e2)) (q (w 0x163435840bf803e 0x123429a83cd0e0e 0x3e41b9857a81f3 0x14d403582e90102) (w 0xec1dc82ff083e 0x444078839d002a 0xb4c0918135005e 0x123401180bf108e))) (q (q (w 0x20627880bb003e 0x184c35984c90c61 0x25c04084ad030a 0x2fc27882fb009a) (w 0x20427281888103 0x13c417d804d012e 0x1aa040c0bb003e 0xfb401781110776)) (q (w 0x13c4169839507ee 0x1c6a017c0bb0102 0x8c1f684ad033e 0xbec02680bb09ca) (w 0x13c4040802f012e 0x26dc23883fc80d7 0x41c27880bb05a6 0xba035c06b0102))))) (q (q (q (q (w 0x13425687130246 0x7c278806b05f6 0x32c20c8416803f 0x12b43ed402f803e) (w 0x5f41e7406b844a 0x32c03583c28103 0x8c245804d0102 0x31c05b8015091a)) (q (w 0xc2c1d58135003e 0x32c15f8072809b 0xd8a026c04d003e 0x126c17d81f30476) (w 0x7c065802301e6 0x197412d406b89ca 0x18c418f817d02ce 0x139403581710992))) (q (q (w 0x30c0ed83f30fc2 0x1f543e580f30936 0x8c0178713009a 0xe6c00f80cb0d66) (w 0x14c09a402f8046 0x6440178716809b 0x12d400fc01f0196 0x14e259801e805f)) (q (w 0x1b84260406b8e7e 0x2ee1ae82f480e7 0x12fc0e3823303d5 0x18740d981dc817f) (w 0x2fc26182930506 0x2ec1cf80c90aa6 0x4fc03981fd07c2 0x3cc24d801f0456)))) (q (q (q (w 0x8c005806b09b6 0x14c35c400b80d6 0xd94053841080a7 0x144423832102b6) (w 0x5402a8081060e 0xeac0a482e10842 0x4dc3de80090616 0x2c1a780730772)) (q (w 0xb2028c06b09b6 0x3540be8261108e 0xd1418e810d0222 0xc2c1d584b900a2) (w 0x14c0dd834f00e6 0x136c005879f026a 0x127400f80ff00d6 0x7a005c01f0a9a))) (q (q (w 0x2e017800b1136 0x2e00584af003d 0x14c200fc1e10269 0xb1416582a5043a) (w 0x180a017c2c90fb2 0x17d2028c16902ba 0x72029c43d103e 0x30200ec7130692)) (q (w 0xb8414f406b830e 0x20622e813480e7 0xd9a053c4470d59 0xfc40a340bb8556) (w 0x3060ac88e2817f 0x4d2061c379093d 0x8cc09a40c788b6 0x3e611b813481e3)))))) (q (q (q (q (q (w 0x4d2083c1ad0269 0x8f409a41238452 0x4fe11f8134826f 0x4d20a3c45f0269) (w 0x8b409a41498482 0x18e0318134829f 0x4d2033c0670269 0x17409a406980d2)) (q (w 0x13e027813480bb 0x4d202bc0570269 0x18409a4159835e 0x56e0f1813480c3) (w 0x6c209ac1df0269 0x31c25c41718392 0x17e400586d082fb 0x1a40408324830b))) (q (q (w 0x64607783fc8313 0x12e20cac21702b5 0xaac254419989d2 0x1b341638462833f) (w 0x1cbc38186b70016 0x1cd407e8508835b 0x7a0d6c72d035a 0x420d7c011041e)) (q (w 0x9c0d740f981f2 0x51c03480030646 0x12cc1ac4003835a 0x51c034872d127a) (w 0x1a400f81af006e 0x6cc00e4027828e 0xc2401b815b03f6 0x51c034893d05ee)))) (q (q (q (w 0x12f4284401d804e 0x74259811d048e 0xc0a384b90e5a 0x1db412e4003835a) (w 0x5ec2e781650a8e 0x18d4155810f041a 0x9407f8252803b 0x3bc0768323011e)) (q (w 0x1e3c31a801d0cc2 0x2c366872f0d6e 0x55439a401d8006 0xc00586cd08b2) (w 0x7435b872f0e5a 0x12cc05b8130803b 0x1e3c31a86610e5a 0x15402f86b7002a))) (q (q (w 0x113c1ea401d803a 0x1c0c35b872f05fa 0x2c3668003003a 0x7602780888007) (w 0x9602081a70499 0x9e11184930585 0x15240e980f702ad 0x14e43fa85270a2e)) (q (w 0x9c0d285690a6e 0x88c226802509ea 0x1b2401a86b2804b 0x1d1c32886c2804f) (w 0xde1c48008806b 0x13e00684030011 0x136026805d04cd 0x3e202ac0030e3d))))) (q (q (q (q (w 0x19c008405f820e 0x1542fa4089826e 0x444076804c80ab 0x3260648014811f) (w 0x3b6040806905e1 0x14430581530c55 0x1ce03986c281df 0x2ca07bc00703d1)) (q (w 0x269a059c5830b1e 0x17e207cc275039e 0x55a083c61b018a 0x1cba08ec5510a32) (w 0xe2c00441538422 0x5b424741578706 0x13940be415b86ea 0x6960a384b882cb))) (q (q (w 0x20e01f80830201 0xada0d6c00703ed 0x1c14041af800e 0x71600382908363) (w 0xa120e3c0070c39 0x1c09741c9800e 0x4ee003813a825f 0x65a0e7c007050d)) (q (w 0x6b416c4007800e 0x42c05a804c832f 0x12cc211404d821e 0x5dc0788196816b) (w 0x81c0e840f1835e 0x13ec3d4410f836e 0x6a430d41978b86 0x186a0d4c73902a6)))) (q (q (q (w 0x1eca0e8c639084a 0xd42048c09106d6 0x5d20e9c4cd0eae 0x14ac081803f0a46) (w 0x364051816f07e6 0x27403b41038232 0x1de1b6833d0652 0x1dc1c9811d0ae5)) (q (w 0x13543af882f01b2 0x2fc17e840107e6 0x1de0b7804b089e 0x160c04e83a90cd9) (w 0x14641db83030eca 0x366080875f0a1e 0x6c2080c2030365 0x3c60d780f10246))) (q (q (w 0xb6416d8123038d 0xbf4227882e823b 0x5a43dd89a88247 0x6c61f980f8835f) (w 0x3220e3c2ab0f61 0xdd409140b98172 0x81419440498092 0x15e401784150a1a)) (q (w 0x4ba017c1690a8e 0x2e408840c987ca 0x11c0ff40b992ce 0x38c35d411b8236) (w 0xa9c35d412f830a 0x18420eec18503ab 0x77e30f861b03b6 0x1cd4381811b0e5d))))))) (q (q (q (q (q (q (w 0xa9c360411b80aa 0x1cec2f741e18bfe 0x7840f1c1db098e 0x160c2bc851903ba) (w 0x17220eec3f30826 0x175c2e985cf03b6 0x28c06d41e18b9a 0x36e0c286bb0c72)) (q (w 0x79636083b30c79 0x11fc35881a10c5d 0x17ba0f2c1e503b6 0x36c0f285ff03b6) (w 0xecc31a40db83be 0x36c02a86170d6e 0x40c35d40db8002 0x1407c86bd0d62))) (q (q (w 0x6c42f340f987e6 0x462081c64301f2 0x40c0ef41e581c6 0x2ae05586b68207) (w 0x15438186cd0e5e 0x4a2081c0010206 0x52c06d81dd0302 0x40c15f800103be)) (q (w 0x60408d81e081b7 0x1cd412183ff0c6a 0x40c000872f0e06 0x13dc3a840db81b6) (w 0xd84081c52f095e 0x30c0f040db81b6 0xfcc0ed81d102f6 0x77c005864304ea)))) (q (q (q (w 0x30e06d80230006 0x18f40bd875503c1 0x10941f980c30e8a 0xc0ef800b0c86) (w 0x1ac2061c0db0046 0x18bc0bd8129035e 0xfcc32184250186 0x8c00181df0016)) (q (w 0x14640ea40c381b6 0xdcc2fc84130b06 0x36e00083f303b6 0x235c051818b0d81) (w 0xfcc06d87450bfe 0xf7c35240db8002 0x40ef80db02c6 0x1ac428782a681b7))) (q (q (w 0x1c342f7816303c6 0x40ef80db0e0e 0x1adc31682a681b7 0x1cbc381805505fa) (w 0xa4c0d6411b8002 0x1ada08ec11d038a 0x173c08e81298ca2 0x5840af86cd0f2e)) (q (w 0x90c1ff86350236 0x1cd4381872f0c2e 0x30c00080db00aa 0x30c1b081030187) (w 0xdcc0d786ba8187 0x36e01183f303b6 0x190c06d81b10d81 0x8c0ef80230016))))) (q (q (q (q (w 0x1ac40d8802281b7 0x77c005864301b6 0x30c01180030046 0x2e603180b88187) (w 0x220a06dc45710fd 0x40e0a384b909b6 0x11fc15587a51351 0x1b4a081c54d0206)) (q (w 0x45a08dc5fb0016 0x15e415982b104fa 0x45e23388430a66 0x98405680e50ec1) (w 0xb44bb81170af2 0x6ec002811b08ce 0x1534081802d843e 0x3960a38198815b))) (q (q (w 0x1d1c300802d0016 0x36c43f83f3015a 0xb6061835507e6 0x3a43608275038d) (w 0x30c18583f3005a 0x2e42e1402d86aa 0x136c2f4808b01de 0x2c36c408b8296)) (q (w 0x22c25c40ad8c02 0x2c355408b828e 0x2b404583170bce 0x59c0c280e907e6) (w 0xc2c016816302d2 0x1b3a016c3550186 0x1b22045c5f70016 0xb205cc5f10016)))) (q (q (q (w 0x69c015402d895e 0x9410d84f50082 0x1134228819b01c2 0xb4234402587e6) (w 0xd1c013402b81fe 0x15041aa8401005b 0x12bc020c02b0812 0x10241a385408187)) (q (w 0x8e01185f281b7 0x11fc3c382590ef1 0x1b5c00585fe81d3 0x40e071819e81df) (w 0x13a08bc1610d76 0xf64213842d067e 0x3ac2e0829f0306 0x9d408c82ef01c6))) (q (q (w 0x1ac208cc4d90146 0x150408b81190206 0x30c19781610812 0x1b02081c4af0056) (w 0x1d14394870d03ca 0xa7a061c0c30206 0x15041a3810380f2 0x45e01584af0812)) (q (w 0x150420083470dfd 0xac08b84af0812 0x692061c0c30046 0x87c252411789b2) (w 0x150408b8347053e 0x30c020802b0812 0x139c0d240418512 0x10625780408187)))))) (q (q (q (q (q (w 0xac20481ab0a81 0x1caa015c4af0082 0x201421a40018002 0x3c41f9863901ba) (w 0x614368837309b6 0x439787070e8e 0x15043cc857c8083 0x271a06ec00103b6)) (q (w 0x1c3c08cc29507ca 0x1b32020c04101ba 0x402080dd8c86 0x136c19a40418056) (w 0x46e3a386d107ca 0x2f400e806d0365 0x22409b807d07a6 0x5dc14c85d900ce))) (q (q (w 0x684263863f0af2 0x11fc1f980cf01c6 0x1e6426d80ad0d86 0x220c0a3811b034a) (w 0x76000802b0082 0x136c078835f0c61 0xac00e871d0d92 0xaa00ec0010802)) (q (w 0x10644188910232 0x129437f8651053d 0x1b600084010e3a 0x2e42528235053d) (w 0x74020871d0e26 0x1c6a00ec0010802 0x7436b87510232 0x7600084010056)))) (q (q (q (w 0x17e2020c7330d75 0x1cbc3a3804105c2 0x1f60ed88108083 0x10403e80ab0e05) (w 0x1f6000802b003a 0x22044c1f510fd 0x173c19287f306fe 0x151c4be816b05f2)) (q (w 0x150c3b684f309f2 0xe34337863507d6 0x15c04486b7033a 0x51c00083e5017a) (w 0x74020807d1122 0x17ba03ec02b0002 0x2ae03e802b05c2 0x2b61b985230825))) (q (q (w 0x17da05cc2e10bcd 0x6d401c82f90de6 0x16243f388190b66 0x16c42d585510a8a) (w 0x6e42ee86fb01aa 0xb8423f819d0556 0x2ac05e80570172 0x402083e503b6)) (q (w 0x7403e80550056 0x5cc047804c8073 0x394056870e809b 0x13431f815d07ea) (w 0x15401c8601018a 0x4015804100fa 0x2d201cc01d057e 0xa94484824f04e6))))) (q (q (q (q (w 0x151c2cb8371055a 0xfcc263834b0fee 0x11340b7822308fe 0x16c41d040418a9a) (w 0x3d404e81ed11a6 0x11fc1a580e1004a 0x88c22683f302de 0x944bb807e804b)) (q (w 0x113411183f30b4e 0xe4000854d0082 0x209a00ec0ff003a 0x224400e802b05c2) (w 0x74110871c803b 0x7614480010802 0x13640d280790dfd 0x1c6c359821f0d66))) (q (q (w 0x4840a980db004e 0x4200801d0812 0x15c00a401d8056 0x12bc00e402580c2) (w 0x41c0268638803b 0x1772015c12b0bf2 0x1ce2005c62b0016 0x15f430d4039843e)) (q (w 0xfcc26b84570083 0x1d1c25286d10d76 0x15e1aa801d0e5e 0x62a030c0e30c81) (w 0x16dc1f980f70296 0x742e785d90b86 0x68c09a407d86aa 0x20fc2b981b50a02)))) (q (q (q (w 0x47203fc3f30676 0x1b3431a808f8302 0x1f40a4807f0a82 0x11d4030803b008e) (w 0x15c17e801d018e 0x56c2e0403b86aa 0x58c32380eb011e 0x1aac1f9857d0c12)) (q (w 0xec1aa86c30d6e 0x11c0b6887a8077 0x362030c5b50c2e 0x170c1f9804702da) (w 0x1f61aa86cd0da6 0x1f40e7857d0c7d 0x28c00e800500c2 0xd5417e847501c6))) (q (q (w 0x73c047862080c3 0xa8449a821480fb 0x1e0403d81b50b5e 0xcec064883f09f2) (w 0x1b3436c860b07e6 0x5241aa82fd00fa 0xa540c6407b803a 0x1ec31f86030c56)) (q (w 0x7423a80610292 0x28c04c835505fa 0x1ee2be860880c3 0x28c03086c30d56) (w 0x1b6201dc0570076 0x1b2202bc4d709ca 0x4bc3b9407d82ca 0x6b4075407f8d76))))))))) (q (q (q (q (q (q (q (w 0xfcc261808708ee 0xbf41a186c30d6e 0xd5400e805700fe 0x1043a3407f8542) (w 0x18403d86c28083 0x52c03f80a30082 0x9b409f82dd05ae 0x220c00e80570076)) (q (w 0x20bc22386b88077 0x1060b1804706ea 0xee00e803b00f9 0xec023c0451105) (w 0x48201dc01d091a 0x12d4257803b005a 0xee0be801c805b 0x5e40378381006d))) (q (q (w 0x10cc1aa403787b6 0x1b0c399854080c3 0x7401d84d7095e 0x221a016c355005a) (w 0xfcc016812f0efe 0x194443f406f86aa 0x1be0378355005a 0x129436885610d49)) (q (w 0xa7c2b0860880f7 0x3cc03d86510d56 0x12bc01a407b82c6 0x74037807b00fb) (w 0x12340238355005a 0x4f435d406f803a 0x1fe00e872f0da2 0x194435b8347053d)))) (q (q (q (w 0x1fe016835500fe 0x34027859d0011 0x1fc03e40098712 0x360378355005a) (w 0x114363847b0d99 0x74246806f001a 0x1af42578076801b 0x1407c87330d76)) (q (w 0x6a42b2404f8616 0xb4006804f0096 0xd1c359406f86aa 0x1de35b84010a82) (w 0x13c0378651095e 0xb6016800d06aa 0x742b283050e0d 0x13c0448354809f))) (q (q (w 0x1c0a006c00d005a 0x13e26b83470f92 0x13c1a4847b0dfd 0x12bc027c4010a82) (w 0x741aa802d001a 0x11940ec8352801b 0x1cb40048636805b 0x16c4a780148013)) (q (w 0x186a02dc2f90722 0x1c5c01586bb0362 0xae0068023030a 0x15a026c0c50099) (w 0x31c25c801d095e 0x6c43104057803a 0x8c30086c3009a 0x12bc00e84d7001a))))) (q (q (q (q (w 0x42026c0570076 0x18c03581490202 0x37c2bc811f0b96 0x12bc3ee80d50c26) (w 0x1acc1f987270362 0xac02b804d0be2 0x34011848d0282 0x1b0a008c01d018e)) (q (w 0x135c257863f0f1e 0x7400680230076 0x12cc04540118022 0x1f74017402b801a) (w 0x17e441285e6805f 0x4400680230077 0x84237404d8056 0x5cc08484c10746))) (q (q (w 0x35430d810707ca 0x135c35d87270362 0x8c015830b003a 0x862b2804d001a) (w 0x14039802f0c11 0xfcc227802d104a 0x84257800d0046 0x86026802b0022)) (q (w 0xb638b88250d65 0x9dc06287f10e8d 0x342fc863903a2 0x1360068826805f) (w 0x18a421282e10c11 0xbc412804d0636 0xac008802d0042 0x8a008c00d0046)))) (q (q (q (w 0x1cfa010c00d07e6 0x12bc00e84b301fa 0x7424680468047 0x153409c80228057) (w 0x21fc00880210056 0x3406d80548023 0xd82010c011095e 0x1c5c2f886b3020a)) (q (w 0x7400880550042 0x10a006c061001a 0x1a008c00502c6 0x7141418293035a) (w 0x76013871c800f 0x1552010c03f02e9 0x1054286894b0416 0x74389402382d2))) (q (q (w 0x1c0420086fe803b 0x8c2698018804f 0x8e00683368033 0x62015c00d06d1) (w 0x2cc087850d082a 0x1e1c293854f0b06 0x143c28a85170a32 0xfec1224019889e)) (q (w 0xfe0fa8746805f 0x1d943af85790041 0x1d24360833b01c6 0x26c002824305fa) (w 0x1d12010c3f302c6 0x58c01086bb005e 0x1c0a010c3f303be 0x221a017c707015e)))))) (q (q (q (q (q (w 0x19443604043928e 0x1a023c3f30486 0x74c32181e109b6 0xc5418580e3085e) (w 0x18e435d83730096 0x11c3a283730666 0x9ec058404787e6 0x15e37683cc809b)) (q (w 0x6ec41282cf0bde 0x61c344835a80c3 0x34403085f90ba6 0xfcc04a82ab0256) (w 0x3409385b10a8a 0x2094026861080c3 0x186c47989a680d7 0x16c42a8806100d6))) (q (q (w 0xeb2030c4bb024e 0x186a035c163078e 0x37c25c406f82d2 0x1f6200800080e7) (w 0x13c203fc00d04a5 0x340684087801a 0x23e00680b68113 0xbea04cc00d01a5)) (q (w 0x34123409d801a 0x2ae00687e08147 0xbaa056c00d0519 0x3418c40af801a) (w 0x2ce00681c88163 0xf2205ac00d0661 0x3409840b7801a 0x2f600683588173)))) (q (q (q (w 0x1bda062c00d07ad 0x3420240c9801a 0x3460068248819f 0xfa2069c00d072d) (w 0x3421540d9801a 0x37e006814c81b7 0x292070c00d0275 0x3421c40a5801a)) (q (w 0x3c600683ec81d7 0x25a065c00d0195 0x340c74097801a 0x3d6006815881e7) (w 0x23fa006c00d00bd 0x23c085405f8996 0xf3c05b8191002a 0x23e04b8086802b))) (q (q (w 0x25e28185210411 0x1b2436b80c909d9 0x3d41798028816f 0x5cc0bd819100e2) (w 0x3b400a810d001a 0x3606580690102 0x105405080830395 0x1fa008c57f0022)) (q (w 0x42014c09901ea 0x153c3b6851301ae 0x23a008c5470a96 0x12ac00040718112) (w 0x1342f340018e42 0x17a406f85f90bb6 0x17dc0aa85f8809b 0x5ec0cb40818bd2))))) (q (q (q (q (w 0xfe43ff862b0b2e 0x6ec04286cf075e 0x37a041c48d08fe 0x12f405140858956) (w 0x23e0a384b9010e 0x1f7408680690e19 0x103c36a857901aa 0x187c0b480a30772)) (q (w 0x1d1436b85ff0156 0xfcc06f802b01fa 0x1b6204cc00100fa 0x44096403f807e) (w 0x2514017861b0e82 0x1f240fa800f0556 0x38c00284d70192 0x46015885b0002))) (q (q (w 0x443a281f50dad 0x460008099007e 0x26616a80fd0e35 0x37a008c07d0022) (w 0x29a050c6c101fa 0x17040a4889f08fa 0xbf40e1804106ca 0x1ae4304802f088e)) (q (w 0x216c35d87c9000a 0x1b0c01584d70192 0x1b0400083f3018e 0x4435980110142) (w 0xdf4089401180fa 0x24e40a783d30126 0x22405980a5015a 0x3642ed40418052)))) (q (q (q (w 0xcac3eb4093878e 0x32c05180b90312 0x284028840c8143 0x15fc3e380d1001a) (w 0x41f987c10b5e 0x12ec02080930052 0x8a006c429018e 0x12ec00685ff01ca)) (q (w 0x1ccc214400d8022 0x360088001001a 0x11e2014c39b0be1 0x342006c011001a) (w 0x42020c0bd01ea 0xb02006c00d03f2 0xfcc10e8279007a 0x9c4243401182de))) (q (q (w 0x1fda028c83b076a 0x9c424281e70432 0xfcc1e2803d077a 0x5bc1f9805102de) (w 0x8c2f7403d8022 0x1d1409c86c080a3 0xea049c3f3060a 0x37c04980510046)) (q (w 0x131201dc00d0002 0x2ec1dc84d704da 0x3e071800f007e 0x3e00783050d85) (w 0x3c3a281f50d81 0x38c021802e801f 0xf2017c16f0002 0x6421f83870926))))))) (q (q (q (q (q (q (w 0x12c26a809b0022 0x1ac435e86bb0c12 0x3140b783f3000a 0x11c386401989ae) (w 0x3c01786c30032 0x3e00680010076 0x3c36b80c90db1 0x8040588170801f)) (q (w 0x32c05e8019810e 0x243a01dc5e7005f 0x1124044889700b6 0x17e402685b3057a) (w 0x35422c802f0bee 0x17fc0658056805f 0x16242bf8431005e 0x16ac2d7835b0f1e))) (q (q (w 0xec04a87c10556 0x3400083f30616 0x2017c00f0976 0x3401781f900c2) (w 0x1ccc0fc402f801e 0x10a4007802f0002 0x1164039400f801e 0x9a017c07d0e36)) (q (w 0x11e403e802f005a 0x2dc000800d001e 0xee4067400d801e 0x52c3ee8579081e) (w 0xafc0c283f301c2 0x3bc15f808b010a 0x82007c045057e 0xc2c0b287510056)))) (q (q (q (w 0x174a010c00f008a 0x74c26d8639000e 0x8401a86510f1e 0x3c071804507e6) (w 0x8403680988043 0x41cd800f0616 0x1aa010c00d008a 0x12ac39c861905fa)) (q (w 0x38c02283f300e2 0x19440b2402d801e 0x84016871b0e2e 0x3400780450736) (w 0x59436040218002 0x17140de809e805b 0x16407d83110a1a 0x143c2ab85790a36))) (q (q (w 0xdb42e087dd000e 0x182405f81230092 0x1aec015807b05fa 0xfcc00286c30d7a) (w 0x139422a804b057e 0x11401686c10d72 0x3403e86b3001e 0x840fc80210002)) (q (w 0xcc14e81f0800f 0x1c00083f302de 0xe3c047400d8556 0x17dc39c87050196) (w 0x32c047400f8d9e 0x55403787c48043 0xfe400a800a805b 0x1b4406e81bb0106))))) (q (q (q (q (w 0x76c007400b805a 0x102007c3f30e72 0x19c49040158042 0x16cc0a38125005b) (w 0xbe400a85ef00a6 0x1fe42d585890de6 0x76c222847f0fde 0x1c015800107e6)) (q (w 0x542fc402f8556 0x8406e4015805e 0x37c00780150bd2 0x56003848d0002) (w 0x34c1b280250649 0x15e41dc82f90826 0x216c30581cd0902 0x111423f84c7028e))) (q (q (w 0x1b3c36880dd0056 0x54071800d007e 0x1c246800107e6 0x3c229800a802b) (w 0xfcc06f80810056 0x54003848d0002 0x3411a86d08017 0x1c00080150016)) (q (w 0x179c01086b08017 0x3c0ed86ba801f 0x6dc28e8114801f 0x1e9c36e85b104f2) (w 0x18a406a82af12d2 0x170403280f1021a 0xc41a6837106f2 0x5a41ce83b903fa)))) (q (q (q (w 0x1af435d86090446 0xac1f980cb0d56 0x1ae400285e708a6 0x75a007c0df001e) (w 0x1ac40a385c1005a 0x11fc22281db0ff2 0xfcc35c80cd05f2 0xac42d86ab0d76)) (q (w 0x1c005800f0d86 0x6c3d540158002 0xa9430483f30022 0x88c2d387f7055a) (w 0xb8c355802b07e6 0x11fc04886b9019a 0xac42d83f3089a 0x1b0c00a800f0d76))) (q (q (w 0x2e00380010016 0x3e25c814700a1 0xc2c0ed80230bf1 0x8c00c807e8023) (w 0x4400780810196 0x37411a81a48023 0x400887330da2 0x123400584bb09d2)) (q (w 0x2e00581f9000e 0x162407a88030de5 0x1a40da85ab003e 0x3401481430fde) (w 0x1c5436483f30556 0x1c5c0ed8027028e 0x2c000800700fa 0x36005807d0d66)))))) (q (q (q (q (q (w 0x1c5c006838f0d65 0x41f9807d0d92 0x11e2006c00b000e 0x3a005c00d0016) (w 0x37c0c284db03b6 0x58c209400d857e 0xc9403883650c42 0x3340a3806705f2)) (q (w 0x76c39f870f0bb2 0x3e1f9800d0532 0x4604e84db015d 0x12342638579001e) (w 0x1d1a006c00d01c6 0x36246800d0022 0x34007c0110d85 0x2c003848d0002))) (q (q (w 0x21a400b80a8801b 0x26c1fd850f0af2 0x58c00280e307e6 0x123400880de800b) (w 0xac002861a802b 0x3411a87470e82 0x4003800b002a 0x2c003848d001e)) (q (w 0x36255808a800b 0x15e423680710c31 0xafc00683f3098e 0xafc00680e30956) (w 0x2c000800503f2 0x123400882d4800b 0x11e4002800b000e 0x1dec1ee4005800a)))) (q (q (q (w 0x4cc0e0850f037e 0xbf4223892d09fa 0xaac027800781c6 0x1cc437380550e5a) (w 0xc02986170e5e 0x1cdc00084d7018a 0x2e00286b7000a 0x1b34022812902c9)) (q (w 0x1cbc02a87350016 0x652005c0050002 0x51c06d886f004a 0x6d40df826d0ef6) (w 0x1eb40e083bf0e06 0x55407182ab000e 0x11fc39886e700aa 0x185c397872d088a))) (q (q (w 0x2c015800300a6 0x1adc00280010e6e 0x2740574003800a 0x123400186cd0f32) (w 0x12ac00287370016 0x1424180050e5a 0x1cfc1a381ee8007 0x1740c840058006)) (q (w 0xf02003c10b0222 0x138c2fb87c90046 0x219c30c400b8006 0x1db401b814b0a8e) (w 0x17c13186370012 0x138c204817d0376 0x38c15587390006 0x1cf439083c10016))))) (q (q (q (q (w 0x1ae2004c6b9000a 0x11439c81650ca2 0x1400580090d9e 0x3ca002c73d0e42) (w 0xc204854109ba 0x2639480050956 0x1e0bf80cb000d 0x1dc0908079009d)) (q (w 0xc00484ab0812 0xd1c0094009800a 0x9a002c003000a 0xfba005c1210206) (w 0x2564002c009000a 0x2625886b30e2e 0x3e00280390d71 0x64c0ab80630119))) (q (q (w 0x51410b85d100ea 0x54407388e10182 0x186431b827b07fe 0x420e80eb000e) (w 0x1de42d8851d0aa2 0x1ce400183470242 0x17da003c0050556 0x16c42a280070cde)) (q (w 0xaac39c800f0ef2 0x1e00080050d72 0x1a008c3470005 0x102400885410956) (w 0x45c00540078006 0x11e400184090a82 0x114c004400b800e 0x14003800b001e)))) (q (q (q (w 0x15041a3801c800f 0x400184090802 0x22005c00d0013 0x161a007c0070852) (w 0x18dc07480b50a1e 0x1c1430c84a705fa 0x12ac00080e3000a 0x139c03883e70886)) (q (w 0xc004800f0186 0x2432c80070016 0x1c00481f9000e 0x2c23c80088017) (w 0x1c004400b800e 0x24003800c8013 0x1ce41128636800f 0x2d2006c001000a))) (q (w 0x1ce400681bb012e 0x12ac00080e3000a 0xc27383e70886 0x240058007001e) (w 0x1ae42558076800b 0x40018409000a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693897 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1107 85),Z2412,Z3938⟩,⟨Z353,Z1529,(R u63 Z2814 63),(R Z4024 u107 107)⟩,⟨(R (R Z590 u28 28) u44 44),Z1782,Z3339,(R Z4104 u107 107)⟩,⟨Z811,Z2045,Z3763,Z811⟩⟩,⟨⟨(R u65 Z65 65),Z1199,Z2481,Z3959⟩,⟨Z470,Z1553,Z2907,(R Z4043 u115 115)⟩,⟨Z656,(R Z1866 u108 108),Z3508,(R (R Z4125 u107 107) u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2168 u105 105) u122 122),Z3854,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z155,Z1227,(R (R Z2620 u49 49) u59 59),Z3981⟩,⟨Z496,(R Z1627 u28 28),(R (R Z3205 u122 122) u125 125),(R Z4061 u91 91)⟩,⟨Z724,(R u101 Z1933 101),Z3577,(R Z4148 u115 115)⟩,⟨Z956,Z2341,(R Z3902 u91 91),Z956⟩⟩,⟨⟨Z183,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2696 u114 114) u115 115),(R Z4001 u114 114)⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),Z3306,Z4082⟩,⟨Z789,(R u101 Z1995 101),Z3666,Z789⟩,⟨(R Z1039 u92 92),Z2372,Z3921,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1133 21),Z2435,(R Z3945 u91 91)⟩,⟨Z400,Z1536,Z2842,Z4029⟩,⟨(R Z613 u108 108),(R (R Z1817 u107 107) u115 115),Z3412,Z4108⟩,⟨Z815,Z2051,Z3787,Z815⟩⟩,⟨⟨Z87,Z1213,Z2485,(R Z3965 u91 91)⟩,⟨Z474,Z1559,Z2911,Z4048⟩,⟨(R Z670 u69 69),(R u37 (R Z1888 u5 5) 37),Z3514,(R Z4129 u107 107)⟩,⟨Z898,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3881,Z898⟩⟩,⟨⟨Z160,Z1288,Z2651,(R Z3986 u91 91)⟩,⟨Z500,(R (R Z1631 u28 28) u64 64),(R Z3210 u122 122),Z4068⟩,⟨Z775,(R u101 Z1939 101),Z3615,Z4154⟩,⟨Z989,Z2354,Z3906,Z989⟩⟩,⟨⟨Z187,(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨Z532,Z1712,(R Z3314 u127 127),Z4086⟩,⟨Z793,Z2017,Z3708,Z793⟩,⟨(R u85 Z1060 85),Z2379,Z3925,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R Z2459 u64 64),Z3949⟩,⟨(R u65 Z434 65),Z1540,(R Z2880 u64 64),Z4035⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1842 u44 44),Z3433,(R Z4114 u107 107)⟩,⟨Z820,Z2056,Z3816,Z820⟩⟩,⟨⟨(R u65 Z117 65),Z1217,(R Z2564 u49 49),Z3970⟩,⟨Z480,(R u63 Z1566 63),(R u58 (R u57 Z2954 57) 58),(R Z4053 u91 91)⟩,⟨Z698,(R u101 Z1894 101),Z3525,Z4135⟩,⟨(R Z932 u114 114),(R u101 Z2304 101),Z3886,(R Z932 u114 114)⟩⟩,⟨⟨Z174,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2659,Z3993⟩,⟨Z504,Z1647,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4072 u115 115)⟩,⟨Z780,(R u37 Z1961 37),Z3619,Z4163⟩,⟨(R Z1014 u28 28),Z2361,(R Z3910 u114 114),(R Z1014 u28 28)⟩⟩,⟨⟨(R Z297 u69 69),Z1503,Z2777,Z4013⟩,⟨(R (R Z564 u91 91) u107 107),Z1749,Z3322,(R Z4090 u115 115)⟩,⟨Z797,Z2025,Z3722,Z797⟩,⟨(R u85 Z1068 85),Z2387,Z3929,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1187,Z2469,(R Z3953 u114 114)⟩,⟨Z459,Z1544,(R Z2885 u64 64),Z4039⟩,⟨Z645,Z1848,Z3439,Z4119⟩,⟨Z827,Z2161,Z3828,Z827⟩⟩,⟨⟨Z139,Z1222,(R (R Z2615 u49 49) u59 59),(R Z3974 u115 115)⟩,⟨Z489,Z1587,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),(R (R Z4057 u91 91) u114 114)⟩,⟨Z713,(R u101 Z1901 101),Z3569,(R (R Z4141 u114 114) u115 115)⟩,⟨Z944,Z2329,Z3898,Z944⟩⟩,⟨⟨Z178,Z1358,(R u124 Z2690 124),(R Z3997 u107 107)⟩,⟨Z516,(R Z1655 u92 92),(R u124 Z3302 124),Z4077⟩,⟨Z785,Z1983,Z3654,Z785⟩,⟨Z1027,Z2367,Z3916,Z1027⟩⟩,⟨⟨Z331,Z1514,(R Z2802 u114 114),Z4019⟩,⟨(R Z586 u28 28),Z1765,Z3328,Z4096⟩,⟨Z807,Z2031,Z3758,Z807⟩,⟨(R u21 Z1085 21),(R u63 Z2392 63),(R Z3933 u115 115),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2417,Z3940⟩,⟨Z359,Z1530,(R u63 Z2815 63),Z4025⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,Z3341,Z4105⟩,⟨Z812,Z2046,Z3764,Z812⟩⟩,⟨⟨(R u65 Z69 65),Z1200,(R Z2482 u108 108),Z3961⟩,⟨Z471,Z1554,Z2908,Z4044⟩,⟨(R Z666 u69 69),(R Z1868 u108 108),Z3509,(R (R Z4126 u107 107) u115 115)⟩,⟨Z883,(R (R Z2169 u108 108) u122 122),Z3861,Z883⟩⟩,⟨⟨Z156,Z1229,Z2647,Z3983⟩,⟨Z497,(R (R Z1628 u28 28) u64 64),(R (R Z3206 u122 122) u125 125),(R Z4063 u91 91)⟩,⟨Z747,(R u101 Z1934 101),Z3578,(R Z4149 u115 115)⟩,⟨Z957,Z2342,Z3903,Z957⟩⟩,⟨⟨Z184,(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),(R Z4002 u114 114)⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u124 Z3307 124),(R Z4083 u107 107)⟩,⟨Z790,(R u101 Z1997 101),Z3668,Z790⟩,⟨(R Z1040 u92 92),Z2373,Z3922,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R (R Z2456 u44 44) u64 64),Z3946⟩,⟨Z401,Z1537,(R (R Z2858 u115 115) u127 127),Z4030⟩,⟨(R (R Z614 u92 92) u108 108),Z1818,Z3417,Z4109⟩,⟨Z816,Z2052,Z3789,Z816⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R Z2486 u108 108),Z3966⟩,⟨Z475,(R u63 Z1560 63),(R u58 (R u57 Z2951 57) 58),(R Z4050 u91 91)⟩,⟨Z671,(R u101 Z1889 101),Z3515,(R Z4131 u107 107)⟩,⟨Z899,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3883,Z899⟩⟩,⟨⟨Z161,Z1305,Z2653,Z3987⟩,⟨Z501,(R (R Z1632 u28 28) u64 64),(R u63 Z3231 63),(R Z4069 u107 107)⟩,⟨Z777,(R u101 Z1940 101),Z3616,Z4155⟩,⟨Z1001,Z2356,Z3907,Z1001⟩⟩,⟨⟨Z190,(R (R Z1496 u89 89) u125 125),Z2753,Z4008⟩,⟨Z538,Z1724,Z3317,(R Z4087 u114 114)⟩,⟨Z794,Z2019,Z3716,Z794⟩,⟨(R u85 Z1062 85),Z2382,Z3926,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),(R (R Z2460 u44 44) u64 64),Z3950⟩,⟨(R u65 Z437 65),Z1541,(R Z2881 u64 64),Z4036⟩,⟨Z618,(R Z1843 u44 44),Z3434,Z4115⟩,⟨Z821,Z2057,Z3817,Z821⟩⟩,⟨⟨(R u65 Z128 65),Z1219,Z2600,(R Z3971 u107 107)⟩,⟨Z484,(R u63 Z1571 63),(R u58 (R u57 Z2955 57) 58),(R Z4054 u91 91)⟩,⟨Z701,(R u101 Z1895 101),Z3563,Z4136⟩,⟨(R Z934 u114 114),(R u101 Z2311 101),Z3895,(R Z934 u114 114)⟩⟩,⟨⟨Z175,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2660,Z3994⟩,⟨Z505,Z1648,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4073⟩,⟨Z781,(R u37 Z1969 37),Z3620,Z781⟩,⟨(R Z1015 u28 28),Z2362,(R Z3911 u115 115),(R Z1015 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1511,Z2778,Z4014⟩,⟨Z565,Z1753,Z3323,Z4092⟩,⟨Z804,Z2028,Z3724,Z804⟩,⟨(R u85 Z1069 85),(R u63 Z2388 63),(R Z3930 u107 107),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1191,Z2471,(R Z3954 u115 115)⟩,⟨Z460,Z1545,Z2897,(R Z4040 u107 107)⟩,⟨Z647,Z1856,Z3465,Z4120⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3829,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z141,Z1223,(R (R Z2616 u49 49) u59 59),Z3976⟩,⟨Z491,(R (R Z1601 u91 91) u127 127),Z3158,(R (R Z4058 u91 91) u115 115)⟩,⟨Z718,(R u101 (R Z1904 u69 69) 101),Z3570,(R Z4143 u114 114)⟩,⟨Z945,Z2330,Z3899,Z945⟩⟩,⟨⟨Z180,(R (R Z1362 u25 25) u28 28),(R u124 Z2691 124),(R Z3998 u107 107)⟩,⟨Z518,(R Z1657 u92 92),(R u124 Z3303 124),Z4079⟩,⟨Z786,(R u101 Z1985 101),Z3656,Z786⟩,⟨Z1031,Z2368,Z3918,Z1031⟩⟩,⟨⟨Z334,Z1516,(R Z2804 u114 114),Z4020⟩,⟨(R Z587 u44 44),Z1770,Z3333,Z4099⟩,⟨Z808,Z2042,Z3760,Z808⟩,⟨(R u85 Z1103 85),(R u63 Z2394 63),Z3934,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1111 85),(R (R Z2429 u107 107) u127 127),Z3942⟩,⟨Z378,Z1532,(R u63 Z2823 63),(R Z4026 u114 114)⟩,⟨Z596,Z1787,Z3388,(R Z4106 u114 114)⟩,⟨Z813,Z2048,Z3783,Z813⟩⟩,⟨⟨(R u65 Z70 65),Z1201,(R Z2483 u108 108),Z3963⟩,⟨Z472,(R u63 Z1557 63),Z2909,Z4045⟩,⟨(R Z668 u69 69),(R Z1869 u108 108),Z3510,(R Z4127 u107 107)⟩,⟨Z894,Z2188,Z3875,Z894⟩⟩,⟨⟨Z158,Z1230,Z2648,Z3984⟩,⟨Z498,(R (R Z1629 u28 28) u64 64),(R (R Z3207 u122 122) u125 125),Z4065⟩,⟨Z749,(R u101 Z1936 101),Z3579,(R Z4150 u115 115)⟩,⟨Z968,Z2344,Z3904,Z968⟩⟩,⟨⟨Z185,(R (R Z1367 u25 25) u59 59),(R u37 (R u21 Z2716 21) 37),(R Z4003 u115 115)⟩,⟨Z528,(R u101 (R u65 Z1692 65) 101),(R u124 Z3308 124),(R Z4084 u107 107)⟩,⟨Z791,Z2011,Z3670,Z791⟩,⟨(R Z1041 u92 92),Z2374,Z3923,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),(R Z2457 u44 44),Z3947⟩,⟨Z404,Z1538,Z2859,Z4032⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1839 u44 44),Z3427,Z4110⟩,⟨Z817,Z2054,Z3791,Z817⟩⟩,⟨⟨(R u1 Z104 1),Z1215,(R Z2487 u108 108),Z3967⟩,⟨Z476,(R u63 Z1562 63),(R u58 (R u57 Z2952 57) 58),(R Z4051 u91 91)⟩,⟨Z684,(R u101 Z1890 101),Z3521,(R Z4133 u114 114)⟩,⟨Z920,(R (R Z2195 u44 44) u59 59),Z3884,Z920⟩⟩,⟨⟨Z172,(R (R Z1309 u25 25) u28 28),Z2654,Z3988⟩,⟨Z502,Z1641,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4070⟩,⟨Z778,Z1958,Z3617,Z4158⟩,⟨(R Z1011 u28 28),Z2358,(R Z3908 u107 107),(R Z1011 u28 28)⟩⟩,⟨⟨Z287,Z1500,Z2764,Z4009⟩,⟨Z539,Z1726,Z3318,(R Z4088 u114 114)⟩,⟨Z795,Z2022,Z3719,Z795⟩,⟨(R u85 Z1064 85),Z2383,Z3927,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,(R (R Z2461 u44 44) u64 64),(R Z3951 u107 107)⟩,⟨(R u65 Z443 65),Z1542,Z2882,Z4037⟩,⟨Z621,(R Z1844 u44 44),Z3436,(R Z4116 u114 114)⟩,⟨Z822,Z2117,Z3823,Z822⟩⟩,⟨⟨(R u65 Z129 65),Z1220,Z2604,Z3972⟩,⟨Z486,(R u63 Z1572 63),(R u58 (R u57 Z2956 57) 58),(R (R Z4055 u91 91) u107 107)⟩,⟨Z704,(R u101 Z1896 101),Z3564,Z4137⟩,⟨Z936,(R u101 Z2317 101),Z3896,Z936⟩⟩,⟨⟨Z176,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2663,Z3995⟩,⟨Z512,(R Z1653 u92 92),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4074⟩,⟨Z783,(R u37 Z1971 37),Z3645,Z783⟩,⟨Z1018,Z2365,Z3913,Z1018⟩⟩,⟨⟨Z300,Z1512,Z2793,Z4017⟩,⟨Z567,(R Z1761 u114 114),Z3325,Z4094⟩,⟨Z805,Z2029,Z3746,Z805⟩,⟨(R u85 Z1073 85),Z2389,Z3931,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,Z2475,Z3956⟩,⟨Z462,Z1546,Z2898,Z4041⟩,⟨Z648,Z1860,Z3467,Z4122⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3830,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z149,Z1225,(R (R Z2618 u49 49) u59 59),Z3977⟩,⟨Z492,(R (R Z1605 u91 91) u127 127),Z3200,(R Z4059 u91 91)⟩,⟨Z720,(R u37 Z1907 37),Z3572,(R Z4144 u114 114)⟩,⟨Z946,Z2333,Z3900,Z946⟩⟩,⟨⟨Z181,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2692,Z3999⟩,⟨Z519,(R Z1658 u92 92),Z3304,Z4080⟩,⟨Z787,(R u101 Z1986 101),Z3658,Z787⟩,⟨(R Z1036 u92 92),Z2369,Z3919,(R Z1036 u92 92)⟩⟩,⟨⟨Z335,Z1517,Z2806,Z4022⟩,⟨(R (R Z588 u28 28) u44 44),Z1773,Z3335,Z4100⟩,⟨Z809,Z2043,Z3761,Z809⟩,⟨(R u85 Z1105 85),(R u63 Z2399 63),Z3935,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1131 21),(R (R Z2434 u107 107) u127 127),Z3944⟩,⟨Z396,Z1533,(R u63 Z2824 63),(R Z4027 u115 115)⟩,⟨(R Z612 u92 92),Z1798,Z3399,(R Z4107 u115 115)⟩,⟨Z814,Z2049,Z3784,Z814⟩⟩,⟨⟨(R u65 Z71 65),Z1202,(R Z2484 u108 108),Z3964⟩,⟨Z473,Z1558,Z2910,Z4046⟩,⟨(R Z669 u69 69),(R Z1870 u108 108),Z3512,(R Z4128 u107 107)⟩,⟨Z897,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3880,Z897⟩⟩,⟨⟨Z159,Z1232,Z2650,(R Z3985 u91 91)⟩,⟨Z499,(R Z1630 u64 64),(R (R Z3209 u122 122) u125 125),Z4067⟩,⟨Z773,(R u101 Z1937 101),Z3614,(R Z4152 u115 115)⟩,⟨(R (R Z988 u91 91) u115 115),Z2345,Z3905,(R (R Z988 u91 91) u115 115)⟩⟩,⟨⟨Z186,(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),(R Z4004 u115 115)⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),(R u124 Z3309 124),Z4085⟩,⟨Z792,Z2016,Z3680,Z792⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2377,(R Z3924 u91 91),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R (R Z2458 u44 44) u64 64),Z3948⟩,⟨(R u1 Z408 1),Z1539,Z2869,(R Z4034 u91 91)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1840 u44 44),Z3432,Z4112⟩,⟨Z819,Z2055,Z3792,Z819⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2560,Z3969⟩,⟨Z478,(R u63 Z1563 63),(R u58 (R u57 Z2953 57) 58),(R Z4052 u91 91)⟩,⟨Z690,(R u101 Z1891 101),Z3524,(R Z4134 u115 115)⟩,⟨Z923,(R (R Z2196 u41 41) u59 59),Z3885,Z923⟩⟩,⟨⟨Z173,Z1331,Z2657,Z3991⟩,⟨Z503,Z1646,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4071 u114 114)⟩,⟨Z779,(R u37 Z1959 37),Z3618,Z4159⟩,⟨(R Z1013 u28 28),Z2359,Z3909,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),Z1501,Z2765,Z4010⟩,⟨Z543,Z1728,Z3321,(R Z4089 u115 115)⟩,⟨Z796,Z2023,Z3721,Z796⟩,⟨(R u85 Z1066 85),(R u63 Z2385 63),Z3928,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2464,Z3952⟩,⟨(R (R Z455 u89 89) u105 105),Z1543,(R Z2884 u64 64),Z4038⟩,⟨Z622,Z1847,Z3437,(R Z4117 u115 115)⟩,⟨Z823,(R (R Z2139 u41 41) u44 44),Z3826,Z823⟩⟩,⟨⟨(R u65 Z130 65),Z1221,Z2613,(R Z3973 u114 114)⟩,⟨Z488,Z1582,(R u124 (R u123 Z3083 123) 124),(R Z4056 u91 91)⟩,⟨Z707,(R u101 Z1898 101),Z3568,Z4139⟩,⟨Z943,(R (R Z2325 u105 105) u125 125),Z3897,Z943⟩⟩,⟨⟨Z177,(R (R Z1340 u92 92) u122 122),Z2666,Z3996⟩,⟨Z515,(R Z1654 u92 92),(R u124 Z3301 124),Z4075⟩,⟨Z784,(R u37 Z1972 37),Z3652,Z784⟩,⟨Z1019,Z2366,Z3914,Z1019⟩⟩,⟨⟨(R Z326 u5 5),Z1513,Z2794,(R Z4018 u91 91)⟩,⟨Z570,(R Z1763 u114 114),Z3327,Z4095⟩,⟨Z806,Z2030,Z3756,Z806⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u63 Z2390 63),(R Z3932 u114 114),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1197,Z2477,Z3957⟩,⟨Z463,Z1550,Z2905,(R Z4042 u114 114)⟩,⟨Z650,(R Z1865 u108 108),Z3505,(R Z4124 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3832,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z150,Z1226,(R Z2619 u59 59),Z3979⟩,⟨Z495,Z1606,Z3204,(R Z4060 u91 91)⟩,⟨Z723,(R u101 Z1932 101),Z3575,(R Z4146 u114 114)⟩,⟨Z954,Z2340,Z3901,Z954⟩⟩,⟨⟨Z182,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u124 Z2693 124),Z4000⟩,⟨Z520,Z1659,Z3305,Z4081⟩,⟨Z788,(R u101 Z1987 101),Z3665,Z788⟩,⟨Z1038,Z2371,Z3920,Z1038⟩⟩,⟨⟨Z344,Z1527,(R u63 Z2811 63),Z4023⟩,⟨(R (R Z589 u28 28) u44 44),Z1774,Z3337,Z4103⟩,⟨Z810,Z2044,Z3762,Z810⟩,⟨(R u85 Z1106 85),(R u63 Z2401 63),Z3936,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
