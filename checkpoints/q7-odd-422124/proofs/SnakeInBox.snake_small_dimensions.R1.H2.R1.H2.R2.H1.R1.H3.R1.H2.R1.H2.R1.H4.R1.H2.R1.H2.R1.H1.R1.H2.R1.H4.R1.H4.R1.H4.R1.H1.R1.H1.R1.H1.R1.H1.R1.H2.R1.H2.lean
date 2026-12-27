import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1972027 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 127008023109831) (lf 9445872513900345000124) (lf 9518817198302440767492)) (node (lf 1261025489527685140) (lf 14698569875) (lf 3514795) (lf 1261025489527685140)) (node (lf 15637749925) (lf 1876069) (lf 11274977320) (lf 15637749925)) (node (lf 105565197238424) (lf 1974385) (lf 131956831289446) (lf 105565197238424))) (node (node (lf 10134560903) (lf 8560262142083443753096) (lf 8657838145) (lf 10134560903)) (node (lf 1318945) (lf 999917328870719638) (lf 85771570872336) (lf 1318945)) (node (lf 12684992653) (lf 131407143297191) (lf 13087801408) (lf 12684992653)) (node (lf 139101174472877) (lf 974899) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 927837191354310790) (lf 15906611405) (lf 3449251) (lf 927837191354310790)) (node (lf 123708011454621) (lf 139103053766813) (lf 123155503644696) (lf 123708011454621)) (node (lf 132504104607919) (lf 1080992018976014504) (lf 15436636262) (lf 132504104607919)) (node (lf 1581121) (lf 1024117) (lf 1581121) (lf 1581121))) (node (node (lf 46732801155093) (lf 101553901350691461298487312) (lf 3473729) (lf 46732801155093)) (node (lf 125905692565637) (lf 14967038111) (lf 138548935098396) (lf 125905692565637)) (node (lf 11363716799950764670996) (lf 139104127590605) (lf 16912449620) (lf 11363716799950764670996)) (node (lf 55531042021381) (lf 8590901364) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 1204359) (lf 8486430125394151096454) (lf 16846282943) (lf 1204359)) (node (lf 10805780617) (lf 12544308438262509879316) (lf 3359079) (lf 10805780617)) (node (lf 1433773) (lf 130307766132963) (lf 131952670539816) (lf 1433773)) (node (lf 9224227824150620029082) (lf 132507192107217) (lf 138554572243056) (lf 9224227824150620029082))) (node (node (lf 1122313) (lf 1794253) (lf 17248952545) (lf 1122313)) (node (lf 35736342749209) (lf 123709622395033) (lf 117657408552976) (lf 35736342749209)) (node (lf 11879702695) (lf 1071984270166769830) (lf 123158187999296) (lf 11879702695)) (node (lf 139100905906333) (lf 811059) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674638256168252833928) (lf 5436465223) (lf 3473689) (lf 7674638256168252833928)) (node (lf 123708011454609) (lf 139103053652125) (lf 131951596797976) (lf 123708011454609)) (node (lf 106114751766673) (lf 1925347) (lf 13422461000) (lf 106114751766673)) (node (lf 12953559217) (lf 8389566565) (lf 12953559217) (lf 12953559217))) (node (node (lf 17044108140551) (lf 132505178579145) (lf 3408201) (lf 17044108140551)) (node (lf 1026919682362613892) (lf 123710025179297) (lf 12080021539) (lf 1026919682362613892)) (node (lf 1564823) (lf 9298240007368015970476) (lf 14362173526) (lf 1564823)) (node (lf 125907840311429) (lf 2072827) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 13221568645) (lf 1477220814650114056) (lf 140753462083774) (lf 13221568645)) (node (lf 981886983952621714) (lf 1761367) (lf 3482023) (lf 981886983952621714)) (node (lf 128655344124076) (lf 8707908163813707907236) (lf 109963242962996) (lf 128655344124076)) (node (lf 106115557187765) (lf 9445818464107209818288) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 40134926016521) (lf 1794243) (lf 141304224686273) (lf 40134926016521)) (node (lf 53328528777241) (lf 9224371956933029675162) (lf 10200834072) (lf 53328528777241)) (node (lf 16040583343) (lf 128108608659625) (lf 131954281152576) (lf 16040583343)) (node (lf 12953575611) (lf 2007251) (lf 12953575611) (lf 12953575611))) (node (node (lf 10403111059) (lf 14027448463) (lf 3457321) (lf 10403111059)) (node (lf 319523) (lf 15101321435) (lf 98966515908636) (lf 319523)) (node (lf 1482931) (lf 68726792429645) (lf 131954818023496) (lf 1482931)) (node (lf 680003) (lf 7852564533) (lf 680003) (lf 680003))) (node (node (lf 10268893319) (lf 132506252353737) (lf 3244363) (lf 10268893319)) (node (lf 15503532199) (lf 9445746397716005191840) (lf 14362001443) (lf 15503532199)) (node (lf 1581237) (lf 132507192058063) (lf 125359358771296) (lf 1581237)) (node (lf 1630279) (lf 2056379) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221798021) (lf 8560262142083443769540) (lf 8658067553) (lf 13221798021)) (node (lf 8117414157133615890572) (lf 999917878962176198) (lf 3219847) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1892455) (lf 125356405981236) (lf 15906250925)) (node (lf 139100906021021) (lf 958547) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 110511187370117) (lf 15906513101) (lf 3227907) (lf 110511187370117)) (node (lf 123705863954589) (lf 68725718556749) (lf 13087473688) (lf 123705863954589)) (node (lf 62126769446953) (lf 132506789388489) (lf 14362001475) (lf 62126769446953)) (node (lf 1564859) (lf 2056371) (lf 1564859) (lf 1564859))) (node (node (lf 46730922074131) (lf 14966972559) (lf 3473717) (lf 46730922074131)) (node (lf 55528894308389) (lf 15101321423) (lf 117658213859356) (lf 55528894308389)) (node (lf 11363464594523139899412) (lf 132507057823917) (lf 15301640276) (lf 11363464594523139899412)) (node (lf 1859779) (lf 16443547829) (lf 1859779) (lf 1859779))) (node (node (lf 14429708439) (lf 6107603027) (lf 3424597) (lf 14429708439)) (node (lf 1384489) (lf 1859683) (lf 16107044899) (lf 1384489)) (node (lf 1581209) (lf 16040911055) (lf 138553498501216) (lf 1581209)) (node (lf 127007486189767) (lf 139105067180221) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1106053) (lf 118211393151111) (lf 9445872513899808129212) (lf 1106053)) (node (lf 1261025489527685128) (lf 981902380672499858) (lf 3391845) (lf 1261025489527685128)) (node (lf 15637749897) (lf 13134604257418382426180) (lf 117659019165736) (lf 15637749897)) (node (lf 12819341499) (lf 70926084186161) (lf 138553901154406) (lf 12819341499))) (node (node (lf 10134610055) (lf 12175328519692063703106) (lf 17249050865) (lf 10134610055)) (node (lf 18144022470681) (lf 123709622509769) (lf 86871082516496) (lf 18144022470681)) (node (lf 15906349229) (lf 1071984270166999238) (lf 109964048269376) (lf 15906349229)) (node (lf 139101174472861) (lf 1007699) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 6493974569610265067656) (lf 14832738445) (lf 3514795) (lf 6493974569610265067656)) (node (lf 106113677861009) (lf 139103322218701) (lf 125354526933016) (lf 106113677861009)) (node (lf 132503030849681) (lf 893035) (lf 16107044931) (lf 132503030849681)) (node (lf 11806492703664705503264) (lf 958565) (lf 11806492703664705503264) (lf 11806492703664705503264))) (node (node (lf 46732801187861) (lf 123709085573321) (lf 3522881) (lf 46732801187861)) (node (lf 125906229436549) (lf 8265145767599913156766) (lf 117658348077086) (lf 125906229436549)) (node (lf 12685058213) (lf 139104127590573) (lf 123159664394326) (lf 12685058213)) (node (lf 125907840344261) (lf 966772) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 1597575) (lf 8486466157489704943750) (lf 140754267521246) (lf 1597575)) (node (lf 120409073885339) (lf 12544308434414017740820) (lf 3539303) (lf 120409073885339)) (node (lf 1532077) (lf 130307497681093) (lf 138549740404776) (lf 1532077)) (node (lf 1548349) (lf 132507057856721) (lf 1548349) (lf 1548349))) (node (node (lf 22541666164741) (lf 1925325) (lf 17248952513) (lf 22541666164741)) (node (lf 53328528793625) (lf 119311374549144) (lf 123154966773776) (lf 53328528793625)) (node (lf 12819243183) (lf 1071983720075411622) (lf 125357211287616) (lf 12819243183)) (node (lf 7084401006900703232156) (lf 679987) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 10134659219) (lf 14027448519) (lf 3522841) (lf 10134659219)) (node (lf 7084274890716363292816) (lf 1008927827197264028) (lf 138548666662936) (lf 7084274890716363292816)) (node (lf 132504104607917) (lf 2056427) (lf 117661166649416) (lf 132504104607917)) (node (lf 12953559201) (lf 8389566549) (lf 12953559201) (lf 12953559201))) (node (node (lf 10268893331) (lf 114912724066449) (lf 3457353) (lf 10268893331)) (node (lf 1368103) (lf 123710025113761) (lf 12885426211) (lf 1368103)) (node (lf 1368215) (lf 9298226494919463764140) (lf 15772336214) (lf 1368215)) (node (lf 918844288368394372) (lf 16980599003) (lf 918844288368394372) (lf 918844288368394372)))) (node (node (node (lf 11074117765) (lf 1477224663142137864) (lf 137454927200446) (lf 11074117765)) (node (lf 88521223397525) (lf 122610110881943) (lf 3539313) (lf 88521223397525)) (node (lf 11879686309) (lf 9003056068993060733092) (lf 12080283700) (lf 11879686309)) (node (lf 106115557187741) (lf 9445818464106941382832) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 40134926082057) (lf 1053962173398220994) (lf 141304224555201) (lf 40134926082057)) (node (lf 53328528777233) (lf 1810525) (lf 92369177608216) (lf 53328528777233)) (node (lf 16040452239) (lf 132506789404873) (lf 138551351017536) (lf 16040452239)) (node (lf 1581247) (lf 2007219) (lf 1581247) (lf 1581247))) (node (node (lf 14161207443) (lf 14966972615) (lf 3375413) (lf 14161207443)) (node (lf 417827) (lf 123710025162959) (lf 105563585773596) (lf 417827)) (node (lf 12148170899) (lf 110016824881924623630434348) (lf 138551887888456) (lf 12148170899)) (node (lf 1614019) (lf 7852433461) (lf 1614019) (lf 1614019))) (node (node (lf 118207768879239) (lf 123709085524113) (lf 3342667) (lf 118207768879239)) (node (lf 15503581351) (lf 9445746397716005126304) (lf 15033172003) (lf 15503581351)) (node (lf 1482921) (lf 132507192058031) (lf 126458870415456) (lf 1482921)) (node (lf 56629748359175) (lf 16846119099) (lf 56629748359175) (lf 56629748359175)))) (node (node (node (lf 7231862348606289805445) (lf 7969930299079227113608) (lf 8658067521) (lf 7231862348606289805445)) (node (lf 88521357615255) (lf 999917878962176150) (lf 3416479) (lf 88521357615255)) (node (lf 12684992677) (lf 13208400242012121219142) (lf 126455917625396) (lf 12684992677)) (node (lf 106115557138605) (lf 958515) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 95117487743109) (lf 14027432077) (lf 3252619) (lf 95117487743109)) (node (lf 123705863938201) (lf 68725718556701) (lf 109961363914776) (lf 123705863938201)) (node (lf 62126769446929) (lf 132506789388457) (lf 14362894422) (lf 62126769446929)) (node (lf 1564847) (lf 1859795) (lf 1564847) (lf 1564847))) (node (node (lf 29139004497941) (lf 8781650092566125265038) (lf 3506485) (lf 29139004497941)) (node (lf 55528088969221) (lf 15101321375) (lf 123155772080156) (lf 55528088969221)) (node (lf 11363716799950764785684) (lf 139104396091597) (lf 15435874388) (lf 11363716799950764785684)) (node (lf 1613893) (lf 974951) (lf 1613893) (lf 1613893))) (node (node (lf 14429642887) (lf 5704933395) (lf 3473749) (lf 14429642887)) (node (lf 1333091880732508196) (lf 6913040483) (lf 16912449571) (lf 1333091880732508196)) (node (lf 1384601) (lf 16040911023) (lf 15772450916) (lf 1384601)) (node (lf 127008023060679) (lf 139104664527069) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 1204357) (lf 127008023044231) (lf 9335178535360133824700) (lf 1204357)) (node (lf 1261025489527668744) (lf 12544308438262509879364) (lf 3457381) (lf 1261025489527668744)) (node (lf 8560081976655523119240) (lf 13134604257418382426148) (lf 123156577386536) (lf 8560081976655523119240)) (node (lf 12685107355) (lf 13577380161132188794928) (lf 16108052592) (lf 12685107355))) (node (node (lf 13355901063) (lf 1695949) (lf 17249050849) (lf 13355901063)) (node (lf 18144022470673) (lf 123709622509721) (lf 105562780467216) (lf 18144022470673)) (node (lf 15906218125) (lf 1071984270166999206) (lf 12885590080) (lf 15906218125)) (node (lf 139100905971885) (lf 1007667) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7674638247921714299016) (lf 15906480269) (lf 3547567) (lf 7674638247921714299016)) (node (lf 123705863905425) (lf 123709890863261) (lf 126454038577176) (lf 123705863905425)) (node (lf 97318390276241) (lf 1941739) (lf 16107724912) (lf 97318390276241)) (node (lf 11806492703664571285536) (lf 958549) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 1237015) (lf 132506252353743) (lf 3547567) (lf 1237015)) (node (lf 810742502202318980) (lf 1843297) (lf 123155906297886) (lf 810742502202318980)) (node (lf 9002857884217955877012) (lf 130307497500845) (lf 125358687682646) (lf 9002857884217955877012)) (node (lf 112713432342661) (lf 1048694) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 1597587) (lf 1646665) (lf 140754267521214) (lf 1597587)) (node (lf 837756402579759250) (lf 102762974726246480931749908) (lf 3244397) (lf 837756402579759250)) (node (lf 1925293) (lf 9003074085041039229124) (lf 105565196386356) (lf 1925293)) (node (lf 35738221977629) (lf 9445818464107210014928) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 22541666230281) (lf 1695939) (lf 17248821441) (lf 22541666230281)) (node (lf 53328528793617) (lf 14967087323) (lf 131951059927056) (lf 53328528793617)) (node (lf 11745419407) (lf 132506789404901) (lf 126456722931776) (lf 11745419407)) (node (lf 1564735) (lf 2056437) (lf 1564735) (lf 1564735))) (node (node (lf 10403094675) (lf 14966989007) (lf 3211559) (lf 10403094675)) (node (lf 8264866511433774596240) (lf 1135028616763637916) (lf 86871887822876) (lf 8264866511433774596240)) (node (lf 132503030833297) (lf 1941613) (lf 123158724870216) (lf 132503030833297)) (node (lf 9445602264933595480224) (lf 8389566517) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 118207768879251) (lf 132506252353741) (lf 3539273) (lf 118207768879251)) (node (lf 10847144907794593103878) (lf 123709890896033) (lf 1597475) (lf 10847144907794593103878)) (node (lf 12819161239) (lf 1957999) (lf 131955757547606) (lf 12819161239)) (node (lf 1026930679425286276) (lf 16980598971) (lf 1026930679425286276) (lf 1026930679425286276)))) (node (node (node (lf 11074183301) (lf 114912455614661) (lf 2105473) (lf 11074183301)) (node (lf 103914654638235) (lf 119311441649815) (lf 3252619) (lf 103914654638235)) (node (lf 12685025453) (lf 9003074083391570215076) (lf 117659824472116) (lf 12685025453)) (node (lf 139101174472891) (lf 9445818463007429755056) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 84122371432581) (lf 1679437) (lf 141303419248833) (lf 84122371432581)) (node (lf 35736342700049) (lf 68725718605909) (lf 98966247473176) (lf 35736342700049)) (node (lf 1450033) (lf 132506789404841) (lf 13423370312) (lf 1450033)) (node (lf 12953575599) (lf 2056419) (lf 12953575599) (lf 12953575599))) (node (node (lf 14161240211) (lf 16040714439) (lf 3391797) (lf 14161240211)) (node (lf 811043) (lf 15101321431) (lf 13087506460) (lf 811043)) (node (lf 1532083) (lf 139104396091621) (lf 14362001492) (lf 1532083)) (node (lf 1630403) (lf 16980549861) (lf 1630403) (lf 1630403))) (node (node (lf 14429659287) (lf 132506252353681) (lf 3211601) (lf 14429659287)) (node (lf 15503515783) (lf 9445746397715736690848) (lf 15435874339) (lf 15503515783)) (node (lf 1482905) (lf 16175194319) (lf 15772418144) (lf 1482905)) (node (lf 98531217821735768159698950) (lf 2072701) (lf 98531217821735768159698950) (lf 98531217821735768159698950)))) (node (node (node (lf 4764917767) (lf 8560262138234951729288) (lf 8657969249) (lf 4764917767)) (node (lf 105014166282395) (lf 972895731106496662) (lf 3441021) (lf 105014166282395)) (node (lf 11611185293) (lf 13208400242012121219110) (lf 131953475846196) (lf 11611185293)) (node (lf 139101174472885) (lf 974947) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 112710479093893) (lf 14832738501) (lf 3326211) (lf 112710479093893)) (node (lf 106113677893777) (lf 139103322218715) (lf 10201235480) (lf 106113677893777)) (node (lf 132503030849705) (lf 1080992019110461608) (lf 15033983072) (lf 132503030849705)) (node (lf 1564831) (lf 1126034062429536434) (lf 1564831) (lf 1564831))) (node (node (lf 46731190542357) (lf 1712209) (lf 3522869) (lf 46731190542357)) (node (lf 125905692598437) (lf 14967070935) (lf 126454307012636) (lf 125905692598437)) (node (lf 11363716796102272647188) (lf 139104396091565) (lf 1925204) (lf 11363716796102272647188)) (node (lf 55530505183301) (lf 974935) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 7895918115861830975622) (lf 14698602707) (lf 3490133) (lf 7895918115861830975622)) (node (lf 1333091880732508168) (lf 15504023779) (lf 98967321215016) (lf 1333091880732508168)) (node (lf 12148088985) (lf 131407143362735) (lf 131956697071716) (lf 12148088985)) (node (lf 118210990497927) (lf 9445872513900345131228) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1597573) (lf 7896134315035445444742) (lf 9445872510601273245884) (lf 1597573)) (node (lf 119307817394327) (lf 12544200348022960848916) (lf 3539301) (lf 119307817394327)) (node (lf 385069) (lf 13134604253569890156580) (lf 126455112319016) (lf 385069)) (node (lf 16845873339) (lf 132507192107241) (lf 16913358972) (lf 16845873339))) (node (node (lf 13356032135) (lf 1679555) (lf 17249050817) (lf 13356032135)) (node (lf 53328528793629) (lf 119311441666201) (lf 9664364560) (lf 53328528793629)) (node (lf 8707709976289488437388) (lf 1044962122311188646) (lf 117660629778496) (lf 8707709976289488437388)) (node (lf 139100905971869) (lf 811091) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7674638256168252850312) (lf 8707854109071898083468) (lf 3408153) (lf 7674638256168252850312)) (node (lf 123708011454617) (lf 139103322218653) (lf 15771828248) (lf 123708011454617)) (node (lf 132503030833321) (lf 1958123) (lf 16913031292) (lf 132503030833321)) (node (lf 106115691421857) (lf 958517) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 17044108140563) (lf 123709085556937) (lf 3342663) (lf 17044108140563)) (node (lf 1026915284316102788) (lf 123710025212065) (lf 131951999451166) (lf 1026915284316102788)) (node (lf 1564839) (lf 8855504637150434525356) (lf 126458199326806) (lf 1564839)) (node (lf 125907571875973) (lf 1048692) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 106662426886276) (lf 1477224663142154308) (lf 140754267390142) (lf 106662426886276)) (node (lf 981871590655615122) (lf 12544308438262509764628) (lf 3457393) (lf 981871590655615122)) (node (lf 1532079) (lf 9003074085041039229092) (lf 13087703092) (lf 1532079)) (node (lf 68723570810909) (lf 9445818464107210014896) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 40133852274697) (lf 1794255) (lf 141304224686305) (lf 40133852274697)) (node (lf 35736342732825) (lf 14698569883) (lf 85772107743256) (lf 35736342732825)) (node (lf 16040452263) (lf 128108608659657) (lf 15772155968) (lf 16040452263)) (node (lf 12953575611) (lf 2007267) (lf 12953575611) (lf 12953575611))) (node (node (lf 14161191059) (lf 16040730831) (lf 3408169) (lf 14161191059)) (node (lf 303139) (lf 123710025195735) (lf 10469269532) (lf 303139)) (node (lf 132504104607913) (lf 68727060930661) (lf 126457259802696) (lf 132504104607913)) (node (lf 581699) (lf 7852564565) (lf 581699) (lf 581699))) (node (node (lf 118208171548823) (lf 132505178579089) (lf 3195211) (lf 118208171548823)) (node (lf 127005338443943) (lf 9445746397716005191888) (lf 688163) (lf 127005338443943)) (node (lf 104465551376534) (lf 16175194343) (lf 138552827412566) (lf 104465551376534)) (node (lf 1026932878448541828) (lf 2056411) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 13221666949) (lf 114912455614601) (lf 8658067569) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 122609976533143) (lf 3449251) (lf 8117414155484147122316)) (node (lf 11879686285) (lf 9003074085041038983332) (lf 123157382692916) (lf 11879686285)) (node (lf 139100906021045) (lf 974965) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 110510650499205) (lf 14832771277) (lf 3195139) (lf 110510650499205)) (node (lf 53328528744465) (lf 53332555767837) (lf 105563317338136) (lf 53328528744465)) (node (lf 35737416572945) (lf 128108608430249) (lf 1597524) (lf 35737416572945)) (node (lf 12953575583) (lf 2056403) (lf 12953575583) (lf 12953575583))) (node (node (lf 1220629) (lf 16040845519) (lf 3424565) (lf 1220629)) (node (lf 1351717) (lf 123710025162911) (lf 10469670940) (lf 1351717)) (node (lf 1482805) (lf 132507057823949) (lf 15033172052) (lf 1482805)) (node (lf 1728707) (lf 16980549813) (lf 1728707) (lf 1728707))) (node (node (lf 14429642899) (lf 8855378520966094717072) (lf 3391829) (lf 14429642899)) (node (lf 1035923583082487942) (lf 9445746396616225063072) (lf 1925155) (lf 1035923583082487942)) (node (lf 1581225) (lf 16175194287) (lf 131956428636256) (lf 1581225)) (node (lf 118211393167559) (lf 114852675792889672658288700) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 4765048839) (lf 8560262142083443769480) (lf 8657969217) (lf 4765048839)) (node (lf 122606352326807) (lf 999917878962077846) (lf 3383707) (lf 122606352326807)) (node (lf 15906218149) (lf 131407277777095) (lf 138550545711156) (lf 15906218149)) (node (lf 106115557073053) (lf 974931) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 783713206245908614) (lf 15906480325) (lf 3350935) (lf 783713206245908614)) (node (lf 123705863938193) (lf 123709890977949) (lf 117657945423896) (lf 123705863938193)) (node (lf 106114751783057) (lf 1049465172316979368) (lf 15302418532) (lf 106114751783057)) (node (lf 12819226783) (lf 2007157) (lf 12819226783) (lf 12819226783))) (node (node (lf 46730922074117) (lf 62127843385361) (lf 3408193) (lf 46730922074117)) (node (lf 125906229502117) (lf 14967038159) (lf 131951865233436) (lf 125906229502117)) (node (lf 93091568025196665124454420) (lf 132507057627309) (lf 16107044948) (lf 93091568025196665124454420)) (node (lf 55531042054213) (lf 8590901364) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1253401) (lf 14430134419) (lf 3539285) (lf 1253401)) (node (lf 1333091880732491784) (lf 1053968771944571074) (lf 105564391079976) (lf 1333091880732491784)) (node (lf 12953395353) (lf 8855513644349823500462) (lf 138553766936676) (lf 12953395353)) (node (lf 127007083520135) (lf 9445872513900345131196) (lf 127007083520135) (lf 127007083520135))))))
set_option maxRecDepth 65536 in
private def p1972027 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c60d881b50221 0x100a241c49b0905 0x5ba201c407075a 0x4440dd840d025e) (w 0x101e20181990352 0xc4618883af062d 0x23218bc3b70815 0xff2026c093009a)) (q (w 0x7dc14f409387d2 0xd542ac458b85a6 0xc6a2c6c55f0ac2 0x109c200431b85f6) (w 0x126c22f458f87d2 0x16461f4840088bf 0x164e0ce83d70b1d 0x10322cac42d05e1))) (q (q (w 0x165e1f481b306de 0xc3223bc49b08ed 0x5ec27f459986aa 0x5dc25b459b82f2) (w 0x11522cdc59b0966 0x7ec14e445f88be 0x11e624b84788b3b 0xa7a24bc3e907fd)) (q (w 0x16422cfc2d503fa 0xe6c0ac45a1884a 0xee41ff415982c2 0xf5c28941618766) (w 0x168e1e183e08737 0x16961eb819d0801 0xa1e1438399051d 0xa3e0d383d70801)))) (q (q (q (w 0x4420d6c1ad0385 0x126c22a41c38226 0xb241ad84028733 0x11f4240845a8b4f) (w 0xa2c2d5c15d0b53 0x1214248847a8b5b 0x16c6183828b0b5f 0x4422d9c3c707c1)) (q (w 0x117c0e245b58372 0x57c1d5828c88bf 0x1206240847c82bf 0x14922d6c3d30b59) (w 0x149a2dbc557018e 0x100a2dcc563018e 0xb5c14f45bb869a 0x122624f848885af))) (q (q (w 0xa2a24fc3eb0561 0xecc1fe45bd8756 0x107c2644407880e 0x4e422f81588b7f) (w 0xfcc1de445f81b2 0x17061f4840a87e7 0xda224ac4950871 0x170e1868313023e)) (q (w 0x17160cb81a50221 0x88c000849508e1 0x6640d48110892b 0x10f621f843c8333) (w 0x3ea21fc1550779 0xfac1de45c781b2 0xadc03182888b93 0x36418345cb87a6))))) (q (q (q (q (w 0x14ac0ef85228b9b 0x92c1af82328b9f 0x17460ea8393071e 0x4661c981190719) (w 0x112a2e9c3f10221 0x77c142444b888a 0x175e02e84d08bab 0xa2223cc4790939)) (q (w 0x127423e83f70746 0x115c22d84410886 0x10ec21c80008747 0xe8e1e583a28873) (w 0xe3c1c9823906d5 0xfce13e83f286d7 0x146221dc0330421 0x442220c51103be))) (q (q (w 0x111422e444381de 0xe8e1d1815a88af 0x44222ec4710445 0x124424741918322) (w 0x11f61dc816488e3 0x115622a849b088d 0x124a247c48308d1 0x11162318385088a)) (q (w 0x126e1e9806102b9 0x1124235c49108d5 0x175e03085d6893b 0xc3a24ec49d0109) (w 0x11dc22345d986c6 0x112424884508bb7 0x11460d9840c8893 0x174a2eec4570935)))) (q (q (q (w 0x176c04045d38696 0x34c24d45df8512 0x5540c4449b819e 0x178e1f4840c8bc3) (w 0xe8a2f2c0f109fd 0xe8e1e6818f00c6 0xe8a0c8c19b0321 0xea4182419b8576)) (q (w 0x8e41c743a382ba 0xaec14445e78726 0x52c1c381268bd3 0x9f41678298870f) (w 0x1dc13f829c8bd7 0x6cc16a840e8bdb 0x64c0cf81108bdf 0x17c616d840e8327))) (q (q (w 0x173c2f9c3cf0515 0xbf419245f58a56 0x63c15d815e8bef 0x99c17b415f80c6) (w 0xb4c17a45f98586 0xafc17845fb84ca 0x7c419545fd859e 0x11ec22c815e8bff)) (q (w 0x1216248848482bf 0x17ba248c2d50531 0xd541ff45ef885a 0x70e09581c28c03) (w 0xe4a12fc25f0425 0x2301c33904e2 0xb5414f443d887a 0x11461d684508c0b)))))) (q (q (q (q (q (w 0xa6a0ddc1bb0b69 0x61c1de45b585aa 0x118e2328462830f 0x442232c5d30819) (w 0x17a20cac1a1032a 0xc8a303c3d300c6 0xddc2e9460985fa 0x1622305c411081e)) (q (w 0xc52306c41b083e 0x77c2bf460f876a 0x47407346118aa6 0x75410546138026) (w 0xdfe1a3837e8417 0xbfa104c1d50411 0x75410342ff83b2 0xa0e0eb8282840f))) (q (q (w 0x7aa0f7c1d303dd 0x74c0f641eb83a6 0x162e151858a83db 0xda21b3c34506cd) (w 0xd0c1a94345868a 0x3b606880ec8687 0x167a0e7c1cf03e9 0xf542ec41f58546)) (q (w 0xda61e885cc86a7 0x57a2cfc3cb0bd1 0x4342e8415f8796 0x101e1f48406821b) (w 0x88a000c4370001 0x11cc111443788de 0x624c80008447 0x3a21bc499086d)))) (q (q (q (w 0x75c007422d845a 0x74e0e9800e83af 0x3a237c4ed001d 0x76400741d583aa) (w 0x89e113800e83b3 0x3a118c231001d 0x14d400744738a7e 0x13b629b800e8933)) (q (w 0x3a290c521001d 0x151400745358a8e 0x14ee29d800e8a6f 0x3a29fc541001d) (w 0x14f400744b98972 0x143e287800e8a7b 0x8ca007c4d5001d 0x1c119400d801a))) (q (q (w 0x2e0058232800f 0xe32119c0d90745 0x2a1d1c35704da 0x100226ac2d105b2) (w 0x15622a0c3670246 0xe3a2a2c3c50786 0xf7a2a3c33506de 0x15041fe43df883e)) (q (w 0xf041e1857e8a83 0x116424283048b9b 0x9ec13c8494860b 0x116624e821284f7) (w 0x125604285db050d 0x56a24ec2b700ba 0x16f61cc84770b7a 0x4422e8c3e9081d))))) (q (q (q (q (w 0x100209fc149027e 0x6dc2e845d987da 0xf9a2f4c42705c2 0x10021f2c3e5072e) (w 0x3429046158482 0x84a30bc0070016 0x1742109c03303be 0x10741f24619884e)) (q (w 0x187621384968c37 0x18741ae81b10ba1 0x6f60de85d08c3f 0x1702310c4230b81) (w 0xf6c1f1462386de 0xf8a313c3c30c4b 0x67430f46298786 0xe7c1f1461f87ae))) (q (q (w 0x18b61b785e28c57 0xe4a317c4190ac1 0x5c4275463186de 0x5941dc84008c67) (w 0x108c21385308c6b 0x162421585328c6f 0xf5c31a46398c6e 0x18ee1b784108c6b)) (q (w 0xdbc19981fb0645 0x18fe21083e48c7b 0xf92320c01903a5 0x2c23946438832) (w 0x3fa322c007001a 0xca207fc0850892 0x14bc30b464786de 0x19260dd85e28c2f)))) (q (q (q (w 0x6942e2864b86ee 0x14bc29983e90802 0x105421084190a62 0x14ca326c61b07ca) (w 0xf94327c4210832 0x19360b8864d07ae 0xb2a328c3750b81 0xd7424b42cb855a)) (q (w 0x125a329c3d7034a 0xddc30b85c50482 0x182c2f182ad05be 0x6ec32983d70a5e) (w 0x193c298852f0ca6 0x186c1f284150842 0x1642326c1710c9a 0x7522c8c3d70846))) (q (q (w 0x5b41504655801a 0xc9232cc4130caf 0x3cc192465b86de 0x108c329465d86e6) (w 0x193431f85268cbf 0x1c005853a8cc3 0x187a331c56b001a 0x103230fc56b0856)) (q (w 0x187c156866306ea 0x194c30e81b10482 0xf5c0ce859307d2 0x15b421586430ade) (w 0x193430d86610ad6 0xa841dd83228c3f 0x193619981fb06de 0xc8c0b683b50825))))))) (q (q (q (q (q (q (w 0x7ec1b786470c9a 0x194c0dd840e8827 0xa12323c3e90846 0x6c4232427984f2) (w 0xa16215814b0282 0xa62209c3330825 0xdbc2f34465862e 0xdbc142864d8666)) (q (w 0xfb41ff46538856 0x17141ae83fe8cc3 0x69c31a46658222 0x3f422480828ccf) (w 0x52c0a081108107 0xd1c1a5840a8283 0x7dc0fe86548893 0x34005853683fb))) (q (q (w 0xd2417f46558b0a 0x87c008821885ff 0x7be0f782188023 0x170410cc13106fd) (w 0x9ac10d421f8ba2 0x75a01bc03703ca 0xddc206426b84fe 0x73e23381ce8693)) (q (w 0xf240ee83510605 0xd4616e829883bb 0x81a1e4c3db07c1 0x119e0128253052e) (w 0x102334c26305e9 0xff2011c2590046 0x1204146425986aa 0xa161b78284851b)))) (q (q (q (w 0xe52108c1df0421 0x93c232466b86ae 0x1d414d424b8496 0x119621385e2849f) (w 0x175218fc31f06fd 0x8402245d5879e 0xa4c066802300fa 0x9c417a4021813e)) (q (w 0x2c424e40238546 0x27e02d808080fb 0xbba058c5a902b5 0xff2149c2710546) (w 0x7e4191449d8846 0x102a2d4c37903f3 0xf141f1466d86de 0x19c616c84108cdf))) (q (q (w 0x68c201467386ea 0x7be00881ee8ceb 0xf541f481a107fd 0xb1c2d043ff86c6) (w 0x115c2434677834e 0xa64012829a8cf3 0x80e101829e8cf7 0x8662058219081d)) (q (w 0xbc212cc3d504b1 0x24a33ec433018e 0xe42049c3d506aa 0x1cc101467f8256) (w 0x127e167849e8407 0xa2a300c3d50c01 0x9f433d46818162 0xcfe07c833e8d07))))) (q (q (q (q (w 0xa6a342c2090531 0xfa42f7468784fa 0x1a2e1ee83e28d13 0x882346c3dd0cdd) (w 0x106c1f2422184e2 0x16661ea85988d1f 0xf541f483550939 0x1a461e383e6893b)) (q (w 0x1942349c27f0b69 0x474072465185b2 0x1c00684ec8d2b 0x9aa34bc55d0016) (w 0x9ae14f829b040a 0x184269828f0a19 0x64072429f80ba 0x2c00684b88033))) (q (q (w 0x127a263c4c7000e 0x17c224fc2bd04fa 0xf8a34cc3b7084a 0x60c088469b878e) (w 0x1a7620083fd0246 0x195234fc0610abd 0x27a32ac585000e 0x9f41a8409f8146)) (q (w 0xa7603a829c86a3 0x13ea350c41f07c9 0x3cc2fb46a38836 0x1a961e284ee8bef) (w 0xb5427946a787c6 0x5c435084ea8d53 0x106c32584fa8d57 0x42427b83e5082a)))) (q (q (q (w 0x1aac27c817109d6 0x1a9635283e08c97 0xc72355c5d30779 0x1a8c275431d87b6) (w 0x192c27b81910b8a 0xb4042419187ca 0x34003846e8c97 0xb0c15e82d909aa)) (q (w 0x13ec27c85910c8e 0x108420d841f09e6 0x18cc0c883e509ee 0x2c006846e8323) (w 0x37c1a9446f800e 0x18ce11f81ea89ab 0x13aa351c17909d5 0x165e20a84210b2e))) (q (q (w 0x916122812506cd 0x122a2d7c5af0ba9 0xddc0ca448b88ae 0x1abe1ee86a68d5b) (w 0x13aa237c4f708dd 0x107420f84f30bde 0x1a6a27bc6af09e2 0xc7427a46b187b6)) (q (w 0xfa427b431d86de 0x64427483c707ce 0x13de153859c87cf 0x172a1f3c3e709f1) (w 0x57422d84810c56 0xf1c06780d300c6 0x13d2067c19109d2 0x1a9c1f383db0c46)))))) (q (q (q (q (q (w 0x31413a82f481a7 0x13cc2cb83e48b3b 0x13c41ed84f505aa 0x1a9406983e70d5e) (w 0x68c2d344f589f6 0x133c06784ee8b2f 0xb7416f846f0b2e 0x13c427a842109d6)) (q (w 0x13ec06983e70d5e 0x13c427d80d30d52 0x34e34780cf8d5e 0xdbc10443e78d46) (w 0xd461a886830816 0x344208836d0639 0x114c24481b301aa 0x13c416a84ef0936))) (q (q (w 0x12c406984eb0d5e 0x3460c884e907ce 0x33c068864309e5 0x34e20b83e481a3) (w 0x33e06780d109f2 0x10540c8869109d1 0x109c1ff40cf819e 0x356211862c81a3)) (q (w 0x16f20c8c4310b2d 0xf44119431d87a6 0xf9e1eb86648467 0x194a010c2e90041) (w 0x21c010422b8456 0x21e2a283e08043 0x1702122c2450131 0x2e404842e9884a)))) (q (q (q (w 0x39c04b8099000a 0xb0414743ff8c26 0x19e4183445387d6 0x167a237c3d102ba) (w 0xe941d583f708f2 0x15ec32243a58796 0x11e61f483bc87ef 0x6961ae81a50805)) (q (w 0x1622244c4270ce9 0x133224dc419083a 0x1282059c4a30166 0x29e05980a7015a) (w 0xa82056c2c70809 0xb1417940b385aa 0x120c119440584da 0x12860fd85ea8467))) (q (q (w 0xff2251c4250379 0x21b1c54106c6 0x33c13d4001819e 0x10f6067843c84f7) (w 0xb8a067c0cf0871 0x36428142e3855a 0x24404b44398aca 0x5600280150026)) (q (w 0x34003800b0a79 0x3640ae40918aea 0x5763568464812f 0x10a258c05b09ad) (w 0x10e01a813f0076 0x133620f84170a65 0x1122267c32d0649 0xd2c206444985aa))))) (q (q (q (q (w 0xd1e0d9842b068e 0x6618780190619 0x15721a5c63f0ae9 0x19ec34244d78d1a) (w 0x13ae032816e89d3 0x112622484d70ad5 0x83a18ec0610639 0x39a247c303091e)) (q (w 0xd1c29740e7802a 0x135e34783478b0a 0x9e60ef82b504f1 0x78606d81e1060d) (w 0x135c2c384230b09 0xd1e1a3834b0892 0x161a1a5c4250891 0xd1c2ba834b01a6))) (q (q (w 0x19d21a3c3470c36 0x1a2a1a5c433058e 0xa5c19544498782 0x128e16d84a289af) (w 0x199a277c4250ba1 0x6f2278c42f058e 0x18342bb84e705b6 0x185a0dec415083e)) (q (w 0x143a16dc2bf058a 0x13ce003800b001a 0x146428e84250125 0xc9a049c5170a3e) (w 0x5d426544f581ea 0xcb41b7860882eb 0x13ee1a3864889f3 0x11720ddc3470375)))) (q (q (q (w 0x5ba15ac2b9056a 0x4c34a445d8376 0x14660d986188027 0x14a2297c1790995) (w 0x133a2aec427084a 0x103a267c2fd06de 0x1944279456b8366 0x24c28e82bd0586)) (q (w 0x24e1a38517084a 0x1714279c37b05d1 0xc36196830c8aeb 0x164c2d085750a59) (w 0x19522bac34707ae 0x15ee174836f06f2 0x6c2186c2fd0619 0xd1c08841b1868e))) (q (q (w 0x101e1a384068223 0x6621b5c34706d5 0xd1c2e14199868e 0x64e1a381928b0b) (w 0x6520e1c3470385 0xd1c2e24195868e 0x1e1a380068b0f 0x2a09fc347027d)) (q (w 0xd1c006400b868e 0x165e1a38646801b 0x5021f3c34707cd 0xd1c1424141868e) (w 0x7f61a381fc850b 0x10a2cfc3470d39 0xd1c2214043868e 0x5761a3815c8887)))))))) (q (q (q (q (q (q (q (w 0xe121a3c0070a1d 0x6ec20741398272 0x168600685348a1f 0x1c006800b0a7d) (w 0xaf4161857b0b7b 0x3400583468b87 0x17160dd860a868f 0x1686003800b0b41)) (q (w 0x17ae26080610a2d 0x182e26480610a39 0x175c25780630969 0x18b60cc84028c33) (w 0x191609e81470221 0x18b2323c2c10c2d 0x3a316c38906ee 0x3e003800d0016))) (q (q (w 0x19261eb85870801 0x10f2328c1890221 0xbca21ec05900be 0x5040e6465384ca) (w 0x199e08a81ba8ccb 0x86e13381e50435 0xc9206ec0dd06a5 0x9d417b435386e6)) (q (w 0x10bc12c4675885e 0x88e21e822284b3 0xc4c18780170c65 0x19e609881988c67) (w 0xba22d7c2b30b5d 0x78c188468386f2 0x9a41ca41e386ae 0x191e16486468623)))) (q (q (q (w 0x16ae06c85ab0511 0x103c068c0d10361 0x103412b85d08d0b 0x2dc325425787d2) (w 0x11f6309847c816f 0x6ea309c35d0361 0x392348c0d506ba 0x184c24b40e58236)) (q (w 0x38c189411b81aa 0xdec23241e783ce 0x1a561bd83248c27 0x6540d081b10c25) (w 0x1c00584988c27 0x11540ac469d801a 0xaf416186168d47 0x44422186948d4b))) (q (q (w 0x7e61b881f88887 0x6640d4837709f5 0xd340f8848e8d2b 0xdec0cc448f84ba) (w 0x178a0ccc1a909f6 0x8e42a041a986fe 0x6a612b81a889f7 0xff2353c1830355)) (q (w 0xdec2fb44fb89f6 0x15415782828d53 0x4e6238813880ab 0x55421f80550311) (w 0x11c615184a082ab 0x6f20f1c33903c5 0xf640f341bd8842 0x7e619981f883cf))))) (q (q (q (q (w 0x7820e8c1d104f5 0xf3c13c41e1879e 0x9ee211869484f3 0x147a1d2c2bb0749) (w 0x108c31640938126 0x16c61e785b08943 0x6b2021c0c30085 0x77c2f941ad88c6)) (q (w 0x2d4017808488c7 0x18b61dc816e8be7 0xffa30ac615092d 0x100c31a83ed023e) (w 0x69c163828f08a6 0x26423e80ac87db 0x69c16383d7048a 0x352056c3ed085e))) (q (q (w 0x110a122c65f0376 0x4421f6c645021a 0xffe1eb85870bb2 0x2c006800703b1) (w 0xed41d784008887 0x107c2108576875f 0x8ce1cc823288fb 0x163a2ecc1b304ad)) (q (w 0xf1c28946358c26 0x1a5a1f0c3e10c8b 0x25a32fc2bd0586 0x9ec2d3409787a2) (w 0x46e309811a84f7 0x81a126c24d0721 0x6c40ae425384a6 0x4541c8415d8342)))) (q (q (q (w 0x6fc2cf41a186ba 0x115404b41bf87d2 0x21204fc05b013e 0x19b21e8c05b0d46) (w 0x16fc25b445585a2 0x16fe13182ee8b4f 0xf7434d81710a25 0x1a3421085250d1a)) (q (w 0x1a0a34ac68d0aae 0x1514345468385b2 0xffe0d283fe8d47 0xb441fe83610d2d) (w 0x1ab62ec85190cbe 0x1a8c1ea841507d2 0x1a9a357c68d0d2a 0x6840c1812b07ce))) (q (q (w 0xb641ba84110722 0x125c163865f04ca 0x157c2c683e9093a 0xfd43578525083e) (w 0xf54180868d082a 0x197a095c6950d46 0x9c419c838d06ea 0x107c2af858d093a)) (q (w 0x686180841507ea 0x1a620a1c1430221 0x17820dfc425037e 0x43c1ff41af835e) (w 0xc8412a837e87cf 0xedc31682a1025e 0x13da097c40f0822 0xa8c14c425580ea)))))) (q (q (q (q (q (w 0x434088432185aa 0xfbc1f8865d0646 0xdbc142840d076a 0xc821bfc1b30856) (w 0xc9a27bc5ef076e 0x16c219bc1fb066e 0x3640ef846f0756 0x16361e286248757)) (q (w 0xa622f0c3710c11 0x2c430346098762 0x87a058c3cb00c6 0x25404643cb884a) (w 0x181e04d8051030a 0x49408f804d0035 0x85410b81d50216 0xf5414c867b06ce))) (q (q (w 0x26c30384010806 0xf7c2b6401b80a2 0x2742f8404d878a 0xfac15e82f10137) (w 0x2740df82b0813b 0xac204ec2bd07d6 0xfac04e83b10136 0x21a04dc2bd05e2)) (q (w 0x1a1a043c56d083e 0xac4043809d8036 0x1a3411485410762 0x127c026408787d6) (w 0x21c1ea8401012a 0x32c138868d07d6 0xbc40e082ef04e6 0x159a026c09b057a)))) (q (q (q (w 0xf6c04a849f0332 0x47e350856c810f 0x10041d882b1013a 0x8a4065804d010e) (w 0x1a3404d82f107d6 0xaf4177827304e2 0x6c14d404d8382 0xfac114827d093e)) (q (w 0xaf417882ef04e2 0x82c044821c8037 0xef417e83090616 0xfac11783fd09f6) (w 0x117c0bd8502810f 0x159428a8063031a 0x107c34683d507ae 0x54c00480868113))) (q (q (w 0xd8c0c281ab011a 0xabc1f582290802 0x70405082bd0112 0x1a342b680bb09b2) (w 0x11140e2408784e2 0x10041fe818b069a 0x107c04382b10762 0x13400d856d0276)) (q (w 0x97417880a107d6 0xbbc138868d0136 0x71c2e8401b857a 0x149c1f5856a809b) (w 0x11c410f40878d1a 0x8bc00d80870113 0x6e15e82ef04e2 0x9cc00d80890951))))) (q (q (q (q (w 0xaf4177822f04e2 0x19ec104401b8d1a 0x3141a88276810f 0xfac11782ef05e2) (w 0x22600d8229057a 0x19b404ec6250acd 0x31413b8089078a 0xbbc1f58229045e)) (q (w 0x6c34682bd05e2 0x82432e81108113 0xd741c582990cf6 0x22c04a83af0806) (w 0xbc4117827d093e 0x1702045c2bd05de 0x26c17880cb0942 0xaf417782750112))) (q (q (w 0x12cc1198468818b 0x100c0bb820f069a 0x1a1c14c860703e2 0x12d413e849f03be) (w 0x97425d84bf0986 0x96400d868d05de 0x3041f585a50c32 0x22415e82f1018a)) (q (w 0xe240b58324824b 0x181c1d784030716 0x9f424f84e90d0e 0xaf417882ef045e) (w 0xbc0ef845882a7 0x54c25485650a96 0x16940608619024a 0xfac12c8275018a)))) (q (q (q (w 0xbbc12e82f10142 0x6c044868d057a 0x1a3408f8526805f 0x42c1ea83668113) (w 0x181c04684010806 0x22424f868700a2 0xbc13b80c9017e 0xfac114822f0036)) (q (w 0x26c15e82f105de 0xf540a983668037 0x23420084030216 0x8a434380510c0e) (w 0x26c15e82f107d6 0x22c13b402f893e 0x8a4117802f017e 0xbe15e82ef05e2))) (q (q (w 0xbc2aa812b07c9 0x4e4230402f8036 0x2260be81c50a02 0x14940d5813b0342) (w 0x129c05081cb0196 0xac40c280950316 0x157c04d825d05e2 0xd8c27d801b04e6)) (q (w 0xbbc01782710452 0xaf41fe834d0802 0x134065408b87d6 0x13414783e0809b) (w 0x1742026c12b07ba 0x16dc09d80890d4e 0x4ac026867d0176 0xd34045827d0aaa))))))) (q (q (q (q (q (q (w 0x10041fe83630316 0x28417283eb0452 0x26c253825d05e2 0xbc13882730abe) (w 0x13600d82bd05de 0x15541ee812b0b65 0xe6c17886070d0e 0x1341f583b10562)) (q (w 0x1552044c01b057a 0x23434580510d0e 0x124c0d6840e8117 0x149409d841f070a) (w 0xd9c085808b0182 0xac40448403069a 0x1341d883bf07aa 0x9c413984a70abe))) (q (q (w 0x97404d801b005e 0x8a417882ef0142 0x5ba00dc2bd07d6 0x1a3428a402f804e) (w 0xb442b5404d8a26 0x22e34684ec8113 0x25621983eb0111 0x15641ee812b0b45)) (q (w 0x26c1ea86ac8137 0x155204dc3e90866 0x159a04dc09b0d12 0x16fa062c3db0c6a) (w 0x5c428a412585a6 0x4ee346813980c2 0x159415983d50c69 0xf6c04b82890ace)))) (q (q (q (w 0xf4c34683a1073e 0x111c1f184770732 0x1a3428a83d30a06 0xc3c08e801882a7) (w 0x6417e809c8033 0x198409f401987aa 0xcbc04e411d8392 0x32408e80490032)) (q (w 0x66219827307aa 0xd8408ec5d90cc5 0x14541e980950032 0x12a4019854b0052) (w 0x5c40a98085005a 0x5dc28184bf0276 0x66219809b0d1a 0xe841ce8305012d))) (q (q (w 0xb0c08e413f8d36 0x26c3468433012a 0x4cc22880c4823b 0x6540e480470d36) (w 0x4fc1a6811d0806 0x9cc00c85650872 0xcc254854b0192 0x54c0428029005a)) (q (w 0x4ec0bb85030866 0x5c428a83d3097e 0x138a00cc09b0d1a 0xd2c26c80a30946) (w 0x6404d868d097e 0x159421c813e8033 0x10cc2ec866306c2 0x4ec0bb8503012a))))) (q (q (q (q (w 0x5c428a83d3097e 0x641a6809b0d1a 0x11dc31582888033 0x19a2016c3c5089e) (w 0x62023c2a305a6 0x1a5a00cc1790d12 0xcaa04ac6630d1a 0x124204dc2990776)) (q (w 0x1912051c1d503ae 0x80419140c5878a 0xb5427740c986f2 0x13e401384ce823b) (w 0x14943468526804f 0x4ee34685568267 0x54e1d583a708c5 0x5ae16f82dd068d))) (q (q (w 0xa9417a417b8826 0x61616a82e882fb 0x6361f484230c01 0x5f20d0c2090541) (w 0x12220bec42d05aa 0x1840a941ab869a 0x6b605a864a82a7 0xc0a0dfc1b30821)) (q (w 0x1bc16b41c58b76 0xf5c23c406f854a 0x186c04841c782a2 0x8c4113822d05aa) (w 0x105c28c85348413 0x1a8430b820907ca 0x826113822d0462 0x8b4104808b0cc5)))) (q (q (q (w 0xef2107c231044e 0x176c231421582a2 0x876167867a842f 0xc8a10fc0c70b29) (w 0xed41f783f107da 0x10a4336836f066a 0x976212801a8467 0x1ae03580710a75)) (q (w 0x1782038c18f0161 0x63c0ac40b18402 0xe9c0e2405b80b6 0x120c18e828b0316) (w 0x1a1a0e2c3d308ee 0x10a43184273859e 0xa261af831084eb 0x7de0fe81f7000d))) (q (q (w 0x3fa03ec03300f9 0x7b206dc0db00be 0xdcc1b540ff802e 0x5ea0c9c193033e) (w 0x146a0bdc2850c9a 0x147a0f6c3c50c4a 0x1f426881910c86 0x145c2f3832d0882)) (q (w 0x5e425a82d502d6 0x5ec288836f050a 0x6fc346851503da 0x19aa03ec1ed06de) (w 0x10ac336416b84d2 0x346068825682f7 0x146a0f6c4270d09 0xb541e541fd8792)))))) (q (q (q (q (q (w 0x79401e824684af 0xdd416f862084d3 0x2c619680b08517 0x862147c42b0729) (w 0x10ac31d421987de 0x167c09885c08533 0xf8a14dc3e9081e 0xa2c32f849d0a8a)) (q (w 0x155c2af812b0aaa 0x106c210841f0ac2 0xcc406e42af87b6 0x1a406740dd85fa) (w 0xe9c23742b180ce 0x7fe0ff84f4859f 0x5ba16bc1bb02a9 0xba607985f70262))) (q (q (w 0xbf40b7818305ad 0xedc08583d902a2 0x32029c05304fe 0x8fc0f5834503f2) (w 0x65c0b18313061e 0x141ec82fd02aa 0xa0413f83b70216 0x5540b3805282ab)) (q (w 0xf6417e81510d56 0x32029c10b021e 0x18cc1de85a907de 0x8fc0918165009e) (w 0x44406f8313061e 0xf640a882fd01e6 0x10241de410f80a6 0x544025804f02de)))) (q (q (q (w 0xbf4087832507b2 0xc3c09181648097 0x442027c3d901be 0x14c025804f0d52) (w 0x61a025c15105fa 0x8bc0b281110506 0xc3c103863306b2 0xf6400180e303ce)) (q (w 0xd140cb811080a7 0x18cc0f4804f02ca 0x79c0298313061e 0x17dc07a81d501c6) (w 0x54417e83250646 0x1942029c04b07b2 0xdec0dd80550b0e 0xbf426a847907d2))) (q (q (w 0x15602983d902a2 0x38c32081ff03d5 0x8a41a28585061e 0xbf42e983bd0506) (w 0x15402583d902a2 0x74a02ac05306de 0xc4c00b863303fe 0x54417e80df009e)) (q (w 0x154027c04b07b2 0x7540f3820680ab 0xdf41748327004a 0x54417e805501e6) (w 0x14da029c0530096 0x81427a4055841e 0x65c1b8834481bf 0x7a40b2830f000e))))) (q (q (q (q (w 0xbf40e980170c82 0xdbc29b401787b2 0x5c18980e30412 0x3cc027811107e6) (w 0xf640a883270646 0xbf402980df0096 0xd4c1fc8344802f 0x9f408883bd01e6)) (q (w 0x7a40b2800707e6 0x38c189830f0c66 0xf640a8804f03aa 0x7ec17e80df0096) (w 0x5e02980170402 0x142a025c27d0b91 0x13341f2404f81a6 0x1334306853080a7))) (q (q (w 0x15b420f852681bf 0x4741bd859e81c7 0x14a434181850d4a 0xfa420a841f083a) (w 0xb542e1829a81eb 0x3d4298847d0d06 0x5c407184150632 0x5c19683d90256)) (q (w 0x5c400b832d01be 0x1a3425f401787ca 0x18c1d2410f897a 0x4c12341238336) (w 0x14c411984fe8027 0xe7c34d41558a52 0x59e21385d882c7 0x972035c07500d5)))) (q (q (q (w 0x42c021418385a2 0x31e063817c8087 0x492044c3ef0111 0x9f410e41258546) (w 0x5ae19c816a82fb 0x46a0c3c2df0495 0x63c091411b884e 0xae01580da8247)) (q (w 0x71206dc3c3027d 0x9c413a413f80c2 0x132c030851e832f 0x132c20b84c88337) (w 0xd5c00981e2838b 0x10a41f784548027 0x79e142827483c7 0xed42e981290649))) (q (q (w 0x7ae132825a8253 0xa720fcc00700a9 0xfda0ffc1d503ae 0x682102c26d04ca) (w 0x85a0d0c00900ee 0x81e33785f3073e 0x8262b0868d0add 0x1822107c1fb0b05)) (q (w 0xe9c1464087810e 0x11fc1d485dc842f 0x18406c81530756 0x16b41d485b082a7) (w 0x8fe1e985de843b 0x18c2105c3330415 0x126c1f2424b8856 0x7460f081d084b7))))))))) (q (q (q (q (q (q (q (q (w 0x786106807f0555 0x47a09cc1390a4d 0x12a426c82c70cea 0x2140d680a1015e) (w 0x187c2b1803303c2 0x15bc22581530a2a 0x19dc26c411f8d1e 0x15bc1eb811f00ba)) (q (w 0x145430f85630d1e 0x694073411f82a6 0x10bc27883e708a6 0x2fc254825f0ada) (w 0x158c16380ad0172 0x47c30f81a708da 0x17409c851509b2 0xc0407c805700c2))) (q (q (w 0x158a056c03303be 0x145430f80b98032 0x19ba05fc56f02a6 0x47c23f8463073e) (w 0x2b405f852701cf 0x7740e840ad8ade 0xe7433740bf874e 0x39c0b88526834b)) (q (w 0x1752073c1530a2a 0x7405f80cf056a 0x121c109843b0492 0x4e408f846d08fe) (w 0x15a429c805900be 0x88a00ec0ad03be 0x16617d81f303ba 0x175202fc43d039d)))) (q (q (q (w 0x2fe0ee82b9074e 0x98405a81370105 0x11d40d28303069e 0x17c00f80bf086e) (w 0x10ec13c824900b2 0x11b423f84870426 0x4e400e811f0c3e 0x54c28a80ad01ce)) (q (w 0xf3c2b485390066 0x186c28b401d83be 0x143200fc51f0032 0x7e069801f0d42) (w 0x102a02cc14d0285 0xec4043405f875a 0x21e196837e8107 0x10fa056c42d0111))) (q (q (w 0x145a05ac1110ba6 0x105420882d50832 0x7e00f851c817f 0xf9203ec42b00f9) (w 0xdbc06a851f017e 0x143200fc04d003e 0x13600f81b30c7e 0x106c28e86230a3d)) (q (w 0xb541f28415083e 0x13428b868d0a2a 0x7c0d9850d0a26 0x10843148092803f) (w 0x146c1ed841f0836 0x7c0fe404d803e 0x144c1e2804d003f 0x7e062801e809b))))) (q (q (q (q (w 0x13f2049c4310cc9 0x1474289817700fa 0x6428f841700fb 0x2fe026850d003e) (w 0x2fc28b841d00f9 0x7e026850d003e 0x1360a783350495 0x7a03ec22f0431)) (q (w 0x6407140bf8d36 0x10742b184170ade 0x18a42b240c58ada 0x199c1c840cf87b6) (w 0xdd4132841101a7 0xaf4161866305b2 0xfa412c83550c02 0xd6c069840281cf))) (q (q (w 0x198c13682c301a7 0x3540f1836f0d06 0x105407380cf0ace 0x119c195411f818a) (w 0xee42e980f302de 0xd7c0d8840d076a 0xdbc142822b0722 0x149c04e826d05e6)) (q (w 0x47c2b783c10836 0x194a04ec415018a 0x224293413785b2 0x198c08f856f0836) (w 0x31420a809d026e 0xb641ba81be813b 0x4de16282bf0cc6 0xf8c1d0839f00e1)))) (q (q (q (w 0x15541e0813709b2 0x15bc20d8527013a 0x1c620a80c5023e 0x1c404ec171003d) (w 0x47c2b7841b0a4e 0xa64301825280e3 0xdbc14284f9004e 0xf6c0b880be804f)) (q (w 0x15bc0d980d50ace 0x158c21084190a4e 0x159a038c0c500e2 0x15940d980d50c4e) (w 0x93417140bf893a 0xa140bd81b707f6 0xfa406a811b06de 0xf6c3378554818b))) (q (q (w 0x6405f80c50ace 0x107405c40bf882a 0x79a05cc0bf0ada 0x189205fc2710666) (w 0x31605c856f0782 0x134281801d0aa9 0x2fc2b282eb0a96 0x3142b380270532)) (q (w 0x16e42b684bf0366 0x15bc20c84170ac6 0x1c420a81c10172 0xbac17380d2803b) (w 0xdbc341866d0cc6 0x9e1f480d503c6 0x9c2b380e7019d 0x1054071841b0ade)))))) (q (q (q (q (q (w 0x7429384210ac6 0x67400f401d80e2 0x1c61f7840e804f 0x1f205fc0f50999) (w 0x7240c9407d85ba 0x33e346855e818b 0x157a069c2410ca9 0x17a424d40e38cde)) (q (w 0x34415680d281cf 0x163c1f481ed0c3a 0x622069c1c10c6e 0x3d608881b10ba6) (w 0x38e2c083db01c5 0x1a2c30f411b802e 0x7c08d857d0786 0xf54069411b8aee))) (q (q (w 0xe6404b857d01a7 0x2dc1f184470742 0xf1c0d180bd095a 0xe8434d40b78a12) (w 0x72c069857d012e 0x58c2e540978a12 0x157c04b845b0902 0x96c34f80b709be)) (q (w 0x5e42bb84c90236 0x96c2bb409782ee 0xb240d580da816f 0x15f4284865501b2) (w 0x1464069817705ba 0x68c067856d02ce 0x41c1a140bd8d3e 0x3ec246844d01da)))) (q (q (q (w 0xb4158800101b6 0x4d42be802b01b2 0x65418c81cd01a6 0x14241fa85430352) (w 0x195411a81b302ee 0x33c2b6851905ba 0x6034806702ce 0x41bd86b10b01)) (q (w 0x8fa000c1b308ca 0xadc31c80010c56 0xf1c0e080bd09be 0x157c34f83f50156) (w 0x604b8577016e 0x27400081790991 0xae31285808003 0x139c2b680e707c9))) (q (q (w 0x606785770002 0x642c483c10055 0xac0fd84f68057 0x1ec03b80548057) (w 0x33c015856c80cf 0x1712000c5510002 0x7ec008402b85aa 0xb3409240118666)) (q (w 0xbdc162800680d3 0x10d406085fd0bf6 0x8941178068812f 0x16c31284dc80d3) (w 0x16e1e384470732 0x20400f85d70961 0xc6a02dc01f00b6 0xf6c30c81590916))))) (q (q (q (q (w 0x131425e84c3031e 0x16e00f805b095e 0x16c055c6250b05 0x16d41c3806501ae) (w 0x72c144816b0486 0xedc1b6814b0142 0x8c177800703e2 0x13dc2f784110056)) (q (w 0x1a40d982d50112 0x5e400f83c7012e 0x64151801102e2 0x159a008c271086a) (w 0x136202dc3dd07b6 0x112400e85550246 0x26419980c480d3 0x36c31380570ab6))) (q (q (w 0x25e280855901b2 0x10e428180db0ac9 0x10d404b868d00c2 0x9a4009834d0182) (w 0x5dc03482c5007a 0x4410481e504e2 0x86a009c1570032 0xaa401c82210416)) (q (w 0xe60f282250006 0xe408780130139 0x19cc00340118022 0x4421a81b30112) (w 0x19cc04a40118002 0x421a81b30112 0x17b413981f68027 0x2a01cc2a300ee)))) (q (q (q (w 0xa8c03d817d0b16 0xa8c01c80a2807b 0x4e0088013007a 0x1a4a01cc07b03e9) (w 0xa8c01c822700ee 0x159c346855a8073 0x6410483c10c4a 0x4400980390456)) (q (w 0x18942a740118002 0x6cc16a82990027 0x152c00c85530782 0x4400085490d1a) (w 0xe609d85628023 0x1c201ec12b0171 0x54c291406985a2 0x1252044c52b0a4a))) (q (q (w 0x15fa02ec05d015e 0xe9c10e409782a6 0x22425b40998756 0xb1415f80068113) (w 0x116c10b83688143 0x18c0af8159090a 0x2be15d80d9031e 0x2660ef80d90131)) (q (w 0x19c2039c07300a9 0x1cc13540b786f2 0x1cc036826a80e7 0x3400581f880db) (w 0xde416f85c080e7 0xb0416480728173 0x30616785ac817b 0xb32062c26700e5))))))) (q (q (q (q (q (q (w 0x89417782f50176 0x163428340cf845e 0x142c28080d501a7 0x6cc20e84190a12) (w 0x6402740e787ca 0x34a027c0e70a0a 0x140c16a81b30532 0x13c28485010d1a)) (q (w 0x65a027c0e70a0a 0x13c27f40d38666 0xdbc312850681cf 0x61427f841f0a12) (w 0x13e28083c5009e 0x140a076c41b01cd 0x3b4285812b009e 0x141421080e6809f))) (q (q (w 0x19fc206404f809e 0xeb430740e786ee 0x31c216818681db 0x41e0b2801e81f7) (w 0x7a087c3d7003d 0x54400f411b82e6 0x48e0ab8180823f 0x7a074c15701d1)) (q (w 0x165c00f41258b0e 0x4e62c8801e826f 0x7a09dc593003d 0x15d400f41438c3e) (w 0x5460ab85ea829b 0x182a0acc1570c31 0x91400f415f82ae 0x5961ff801e82c7)))) (q (q (q (w 0x7a0b5c649003d 0x55c0724171842a 0x5ce0e3801e81cb 0x7a0abc1570335) (w 0x5d400f4017802e 0xeec32c8328803f 0xb7c0648379076a 0x179c22141758402)) (q (w 0x5a42c5417d864a 0x3120b4c11d04ae 0xeec19040c584c6 0x14c20c0c33703f6) (w 0xb0c0fb40018002 0xb742054187857a 0x6c039418987de 0x6e15180470bf2))) (q (q (w 0xbd402c80a10195 0xd7c136839105de 0xcac14a82010c2e 0x10440b6810b076a) (w 0x10a40f1802b0cda 0x148403c82d506de 0x43a023c07700f6 0x2fc06f83d50112)) (q (w 0xf9203bc53107ca 0x1dc1518609017e 0x14c203cc53105aa 0x7ec03b40a18c36) (w 0x13fc050852900f2 0x3742fa407580ea 0x1a0c352850f053e 0x1de17283e90aba))))) (q (q (q (q (w 0xf9203cc0f90b35 0x28616a823301be 0x6041cf807700f1 0x28416a80f90bca) (w 0x134c031815a80ef 0xd34201818b0332 0x11ec22b84850606 0x14ac2e7807708fe)) (q (w 0x1a94287816b01ba 0xfa42ae868309e6 0xe741cb83a10142 0xb9416a85e50302) (w 0x1d203bc52501f2 0x18141f18077008e 0x1fc29181fb0546 0x53203ac525078a))) (q (q (w 0xd040ba80530d4a 0xb5403f83190112 0x3e42988075041a 0x14c091801680a7) (w 0x46a00bc0f900fe 0x5c27f80770d36 0x31c11b821e802f 0x199c1c7405385aa)) (q (w 0x9401740758bc6 0xbe2158348804b 0xbba03bc4290ce5 0x13c1f24079818a) (w 0x1fe152824e809f 0x61408e86790805 0x1e2050c2c7084a 0xa8c16a84250306)))) (q (q (q (w 0x2fe0bf804e80f3 0x18d406880bd0595 0x10541ea853103da 0x32e16a8132818b) (w 0x34629482d502a9 0x9c09d82410c39 0x2942554027821e 0x29605384e509b6)) (q (w 0x10c02482510081 0xd406181090292 0xcb42f38090806b 0x8dc1c840438162) (w 0x3241da817a8093 0xcd411c809105be 0x6241428547009a 0xa62026c36f0856))) (q (q (w 0x30e16f80a78366 0x2940bc83d10981 0x2960c5819f09b6 0x5e407480150199) (w 0xc405281cd024e 0x8dc11d826f0956 0x13c06c835f0722 0x135c0b740158ae2)) (q (w 0x27400a80b501e6 0xed41db83b907e2 0xa14021840d075a 0x30c048822b0a9a) (w 0xdbc2158189009a 0x560d980a705c2 0x155a021c2370719 0x264027404d82a2)))))) (q (q (q (q (q (w 0x29e0a58126814b 0x30e21581b10399 0x50a064c2a501f5 0xfa430a40dd8522) (w 0x3ee19d859881e7 0x101a084c42300a9 0x1ac31385bd0d22 0x8c411680550212)) (q (w 0x16bc0458473044e 0xe741cf800f060e 0x2940ef866f00c6 0x22c29d82a70932) (w 0xf0c1138231045a 0x7fc027847301b2 0x3e276808b0a76 0x1ae1ed866f09d9))) (q (q (w 0x18f4084c6250a7d 0x2540ec80550d3a 0xf4c11682270462 0x294239410b89da) (w 0x14840ae818d02ee 0x18429a80550842 0x1861f2810b09da 0xd5418a80e50319)) (q (w 0x76402a80fb07aa 0x14d2052c53503a6 0x8c403084c7001e 0x3e052822d044e) (w 0x3c0bb863f0a41 0xb543368108801f 0x89c118809507d2 0x10bc27683d3045a)))) (q (q (q (w 0x14d4007853d00aa 0x14e1528052801f 0x7b2017c1b5005d 0x9fc0d0406187d2) (w 0xae214802a812b 0xd200dc0230035 0x6c403840238006 0x1c61e680ae806b)) (q (w 0x13a03ac42300e9 0x51c02740a5828a 0x3960a7804e815f 0x13a07dc335009d) (w 0x4f4027410982ee 0x40e081804e8217 0x13a080c101009d 0x3c402740ef81de))) (q (q (w 0x13e082804e81e3 0x3a207bc0f901ed 0x3e419e40e981f2 0x75c0ec817281f3) (w 0x14fa007c535001e 0x75402a806b09f2 0x1484347800e80d7 0x1a3429d4105813a)) (q (w 0x14ec15280a28237 0x190c29e408b8116 0x1262007c00f0116 0x76402a81530c7a) (w 0x3c25c858d0a7e 0x3c0358472801f 0x3c407d865a801f 0x15433783db0a7e))))) (q (q (q (q (w 0x46c276800f03b2 0x156082800f89da 0x1ae327802b0af1 0x22e057810b0221) (w 0x100a051c42304f5 0x77c03840af846e 0x13e06b804e80e3 0x15ca011c03b0045)) (q (w 0x562bb8529002a 0xd6c1c68075015d 0x19b41b782dd0122 0x24201dc0b907d2) (w 0xf5403080f305ba 0x15aa030c6130172 0xe41f480af85ba 0x3ac275809e81af))) (q (q (w 0x136c1f185c70742 0x100c15980bd005a 0x36406d834d0706 0x95408484c1009a) (w 0x3cc1d883b30366 0x155c06b8091004e 0x184c05c85e909ca 0xe403085710786)) (q (w 0x14a42bb84170af2 0x1302026c41508fa 0x4242ab815302f2 0x146416e8091004e) (w 0xe403085710172 0x27e337855680c3 0x105402680610a99 0x105c2bc847d0a52)))) (q (q (q (w 0x59c048404d8aee 0xf6c04f4061804e 0xf6c34d8060813f 0xe4026857300fa) (w 0x11f420b85290af2 0x52026c4150aee 0xe40e083810d62 0x15ca00ac09d009a)) (q (w 0x1862bc809f02c6 0xff4092823701cd 0x43c1f4835b01e6 0x19b4312857280fb) (w 0xf1c1f4803905ba 0x15c404c854c813f 0x15cc01d832d0666 0xe42ab80630d62))) (q (q (w 0x2f405184da817b 0xa2c030809f0122 0xea030c5790072 0x1ac42b9403b81f6) (w 0x15e401c80610076 0x24416e81368077 0xe4145803b00fa 0x54294841b0af2)) (q (w 0x62200ac415009a 0x1f4092861706ee 0x14b201cc15d0516 0xb74336803b8d62) (w 0x63401c815d07d2 0x8f4186803a809b 0xf541aa804d0c2e 0xe40ae828b093a)))))))) (q (q (q (q (q (q (q (w 0x43c0b8404d831a 0xf6c13f83e90d36 0x13418c806185fe 0x185c1ad80428123) (w 0x14b41b780fb0312 0x10e02a828b0122 0x185c1ad80750805 0xa2c1b780fb0312)) (q (w 0x186030852c80eb 0x13402a804300ea 0xb7433680608087 0x16aa030c04d07d2) (w 0xadc1f183a1073e 0x134a03ac3c300c6 0x1f429280750146 0x14ac02180610c2e))) (q (q (w 0x10e02a804d0516 0x29c02280cd0185 0xe5405f81010206 0x3dc22e404581ca) (w 0x6c407a80d500a2 0x90c02280e9014e 0x9c2018161046e 0x154026835b0322)) (q (w 0xfa4017804102ba 0x9e14580430bd2 0x10c01380af0019 0x9e14583e900aa) (w 0x100c11b82430089 0x1041ad815d0322 0x10614583e9005e 0xfa416e856b0075)))) (q (q (q (w 0xa5c01b833e8087 0x5bc1ca80cd0042 0x8dc12181410126 0x100c0b081af01ee) (w 0x6cc0bc8041011e 0x17a4017815d0a32 0x1c1ad80a30076 0x13414583e90086)) (q (w 0x4ac00e8027000a 0x1620a80150842 0x1f4003811f0095 0xa2c17f8005021e) (w 0x4ac00e8027009a 0x1620a80150842 0x3ec2f2808b02f9 0x6e405184d300ea))) (q (q (w 0x149403e80d506de 0xdbc0c4828b0a56 0xa1402484028043 0x861ad802102ba) (w 0x141b78189000e 0x74026828b004e 0x105400a84210256 0x624010800a800b)) (q (w 0x422010c28b06de 0x90c07a80a701d2 0x6442018161011e 0x134114835b00fa) (w 0x5741f4802f0bd2 0x9c057800a804f 0xc004828b07d2 0x1084095801d000a))))) (q (q (q (q (w 0xea001c415002a 0xb2c2e240098042 0x22010c35d06b6 0x191c0104009809a) (w 0x43c01c8139092e 0xa2c00280030012 0x108420a812b003a 0x543178003802a)) (q (w 0x160c199837e800b 0x21c05540098b1a 0x861e281530afe 0x50a013c58d0b05) (w 0x1a3400485530042 0x193c20c80050a5e 0x193c08480150006 0xd4a001c0150006))) (q (q (w 0x312002c0fb01de 0xfa420a83d501e6 0x422004c5310c26 0x4004857d02a6) (w 0x107421085310936 0x1602004c0150006 0x107400480218b1a 0x132406e80150006)) (q (w 0x1084298849b007a 0x5e40018015083a 0x107421080030a62 0x1074001855f002a) (w 0x15ec0104003802a 0xf5414d82bd0586 0x4ac00e82d5082a 0x13a004c41f0006)))) (q (q (q (w 0x29415080c1063e 0x12b403280290742 0x81c04080850d36 0x57c09f80a9088e) (w 0x6ec078807f0b4e 0xa6c0b583b1037a 0x16342c080b90b86 0x70420a855103be)) (q (w 0x61409883e905aa 0xc095801d023a 0x5620f80090afa 0xb0c15e857b02d1) (w 0xb542af801500f2 0xc095801d083e 0x26403f815e802b 0x170c14d816b0762))) (q (q (w 0x10542c685810172 0x61409883e905aa 0xc095801d023a 0x86004841f0afa) (w 0xaf40f7857b01f1 0xa8c0c382ed0586 0x842a8801b00f2 0x157c16a80150012)) (q (w 0x4ac00e8003082a 0x3402a4009883e 0xaf4003c0070016 0xabc2ad400b8586) (w 0xfdc1028246801b 0x1a0200ac1db03be 0x5433783a1073e 0x2340c58121093e)))))) (q (q (q (q (q (w 0xd74050840302b2 0x171425181b9012a 0xddc0b2849d023a 0xa6c04182a5030a) (w 0x2c14983e90cda 0xc14582d5082a 0x34009812b003a 0x2c149849d0a8a)) (q (w 0xb541f4828b0cda 0x4ac00e8003082a 0x123c1c940098012 0x42c19482f9071e) (w 0x3ec0778373000a 0x26c096803e800b 0xa942ce820300de 0x4e169820103d6))) (q (q (w 0x14b200ac1b30b4d 0x19bc00dc3db0032 0x1492010c0030012 0xec403f40298032) (w 0xb5405c800b0536 0xbc00b8014805f 0x105400480290042 0xc095801d023a)) (q (w 0x59200ac0030032 0x19b4005801b0d36 0x61409880150516 0x105408e82d507d2) (w 0xc004812b003a 0x106c013800c8013 0x1634296400b8012 0x33a005c00b0a4a)))) (q (q (q (w 0xe8c2d0400d84ca 0x174a00ac32d0162 0x140458323021a 0xfc41da836f01f6) (w 0x168405d8404800b 0x18c152800d09c2 0x264104856102ae 0x3fc083400d8ac2)) (q (w 0x5e08b8115048e 0x1ac1af83910386 0xfc41dc805f0822 0x19b43088005001a) (w 0xdbc00a857f078a 0x154c2b0820905aa 0x106c20a800b03c6 0x2406f800304da))) (q (q (w 0xb1402e84e08033 0x7c01980190566 0x18442bf8005001a 0xb54336836f002a) (w 0x154c2b083c50412 0x2c00181e30836 0x1620a800901be 0x168410086570655)) (q (w 0xc5c20883b5000a 0x105410482d50cda 0x37c1b7800303c6 0x1620d80090016) (w 0x4a420582d50411 0x9c419980d30232 0xc20a841b000a 0x2400580df06de))))) (q (q (q (q (w 0x3619683a2800b 0xd7c1c88113002d 0xbbc15280890b8a 0x17c26682e501a2) (w 0x4cc16a866d0772 0xdbc006826d000a 0xc00480df0016 0x17fc1084015882a)) (q (w 0x11ec07e846b01d6 0x15c0188287005a 0x70c02c8107094a 0xe4403881350cce) (w 0xacc16d824109a6 0x342e7852b002a 0x14cc0f1861704da 0xdbc02f84110a4a))) (q (q (w 0x148c26682e501a2 0x19b41f883b9076a 0xc002813305aa 0x2406f800b082a) (w 0x4c02382a0802b 0xb5418b80150402 0xdbc00184150266 0x14004800b01be)) (q (w 0x9d408c81288027 0x32c205401586de 0x4c1388333002a 0x37c005836f000a) (w 0x160048003082a 0x2400084170aa5 0x157a005c0050382 0x74104868d082e)))) (q (q (q (w 0x16342b040138012 0x105c07140158b06 0x660848004802f 0x5600480170029) (w 0x5e2b080970995 0x8a00dc1530af9 0x9dc0348035036e 0x31c029806d00e6)) (q (w 0x7e16a80c9054a 0x3b2010c0090389 0x8e1b280e103d2 0x5c20b801b0abd) (w 0x8c04e80210012 0x1cc033837b016a 0x10441d683b5076e 0x15ac056812f016e))) (q (q (w 0x5400c801f0366 0xc20a801305aa 0x2ca005c00b000a 0x8c007807b004a) (w 0xac1af828f067e 0x17bc04a83b70772 0x1dc003826d05aa 0x1a6a007c0ad0366)) (q (w 0x64007801580b6 0x3e0058003000a 0x3c0a5802b0029 0x274001800b000a) (w 0x1a2c00e400f800a 0xa6400682d50b9a 0x1dc003800f06de 0xc20a81b3015a))))))) (q (w 0x1e00580050012 0x83a005c3810021 0x158433784f707b6 0x240008013082e) (w 0x14003820d0382 0x1c106800b0006 0x1f28003000a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1972027 : (runProg 5 (evenMask 217) (s1972027,get4 s1972027 0) p1972027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h52 h60 h81 h91 h92 h106 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1972027 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1808,Z3207,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z588 u28 28) u44 44),(R u121 Z2109 121),Z3763,(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1030 92),Z2541,(R Z4023 u106 106),(R u92 Z1030 92)⟩,⟨(R (R u92 Z1446 92) u124 124),Z2859,Z4150,(R (R u92 Z1446 92) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),Z1870,(R u60 Z3283 60),(R u65 Z116 65)⟩,⟨Z777,(R Z2222 u123 123),Z3896,Z777⟩,⟨(R u85 Z1110 85),Z2639,Z4066,(R u85 Z1110 85)⟩,⟨Z1541,(R u57 Z2922 57),Z1541,Z1541⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1939 101),Z3333,(R Z352 u69 69)⟩,⟨Z819,Z2365,Z3931,Z819⟩,⟨Z1217,(R Z2699 u124 124),Z4090,Z1217⟩,⟨Z1606,(R u60 (R u57 Z2947 57) 60),Z1606,Z1606⟩⟩,⟨⟨Z475,Z2035,Z3617,Z475⟩,⟨Z928,(R u127 Z2427 127),Z3959,Z928⟩,⟨(R Z1314 u28 28),Z2796,(R Z4122 u106 106),(R Z1314 u28 28)⟩,⟨Z1732,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u188 188),Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1814,(R u127 Z3252 127),(R u65 Z25 65)⟩,⟨(R u92 Z608 92),(R Z2140 u44 44),Z3784,(R u92 Z608 92)⟩,⟨(R u85 Z1060 85),Z2568,Z4030,(R u85 Z1060 85)⟩,⟨Z1496,Z2888,Z4163,Z1496⟩⟩,⟨⟨Z141,(R u101 Z1891 101),(R u127 Z3298 127),Z141⟩,⟨Z783,Z2267,Z3908,Z783⟩,⟨(R u85 Z1156 85),(R Z2645 u123 123),Z4070,(R u85 Z1156 85)⟩,⟨Z1546,(R u57 Z2927 57),Z1546,Z1546⟩⟩,⟨⟨Z405,(R u37 Z1959 37),Z3436,Z405⟩,⟨Z823,Z2375,Z3936,Z823⟩,⟨Z1222,(R u101 (R u85 Z2745 85) 101),(R Z4103 u106 106),Z1222⟩,⟨(R u92 Z1643 92),(R u57 Z2951 57),(R u92 Z1643 92),(R u92 Z1643 92)⟩⟩,⟨⟨Z517,Z2049,Z3653,Z517⟩,⟨(R Z933 u81 81),Z2468,Z3983,(R Z933 u81 81)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2803,Z4127,(R u92 (R u91 Z1373 91) 92)⟩,⟨Z1757,(R u127 (R u121 Z3132 121) 127),Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1842 u44 44) u52 52),(R u127 (R Z3262 u123 123) 127),(R u65 Z65 65)⟩,⟨(R Z670 u69 69),Z2170,Z3830,(R Z670 u69 69)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2590,Z4038,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1527,Z2909,Z1527,Z1527⟩⟩,⟨⟨Z160,(R u101 Z1898 101),Z3305,Z160⟩,⟨Z790,Z2325,Z3920,Z790⟩,⟨(R u85 Z1170 85),Z2677,Z4075,(R u85 Z1170 85)⟩,⟨(R u127 Z1583 127),(R u121 Z2933 121),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1988 101),Z3512,(R u65 Z443 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z2411 127),Z3944,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2770,Z4110,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2955 57),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u91 Z546 91),Z2054,Z3665,(R u91 Z546 91)⟩,⟨(R u91 Z971 91),Z2484,Z3997,(R u91 Z971 91)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2838,Z4133,(R u92 (R u91 Z1421 91) 92)⟩,⟨Z1765,(R u127 (R u121 Z3144 121) 127),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1865,(R u60 Z3276 60),(R u65 Z71 65)⟩,⟨Z723,(R Z2217 u123 123),Z3868,Z723⟩,⟨(R u85 Z1106 85),Z2594,Z4042,(R u85 Z1106 85)⟩,⟨Z1536,(R u57 Z2917 57),Z1536,Z1536⟩⟩,⟨⟨Z182,(R u101 Z1934 101),Z3321,Z182⟩,⟨Z807,Z2346,Z3927,Z807⟩,⟨Z1200,Z2685,Z4083,Z1200⟩,⟨(R u127 (R u91 Z1592 91) 127),(R u121 Z2941 121),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩⟩,⟨⟨Z463,(R u101 Z1999 101),Z3568,Z463⟩,⟨Z898,(R u127 Z2416 127),Z3951,Z898⟩,⟨(R Z1309 u28 28),Z2792,(R Z4116 u106 106),(R Z1309 u28 28)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2981 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u91 Z557 91),(R u57 Z2070 57),Z3710,(R u91 Z557 91)⟩,⟨Z989,Z2488,Z4009,Z989⟩,⟨(R u92 (R u91 Z1426 91) 92),(R u127 Z2849 127),Z4139,(R u92 (R u91 Z1426 91) 92)⟩,⟨Z1797,Z3193,Z1797,Z1797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1809,Z3208,(R u65 Z19 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2112 u106 106),Z3776,(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 Z1035 92),(R Z2562 u52 52),Z4024,(R u92 Z1035 92)⟩,⟨(R u85 Z1475 85),Z2874,Z4152,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 (R Z1888 u5 5) 37),(R u127 Z3292 127),(R u65 Z125 65)⟩,⟨Z778,Z2254,Z3897,Z778⟩,⟨(R u85 Z1111 85),(R Z2641 u123 123),Z4067,(R u85 Z1111 85)⟩,⟨Z1542,(R u57 Z2924 57),Z1542,Z1542⟩⟩,⟨⟨Z400,(R u101 Z1940 101),Z3337,Z400⟩,⟨Z820,Z2369,Z3932,Z820⟩,⟨Z1218,(R u37 (R u21 Z2710 21) 37),Z4095,Z1218⟩,⟨(R Z1631 u28 28),(R u60 (R u57 Z2948 57) 60),(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩,⟨⟨Z478,Z2042,Z3619,Z478⟩,⟨Z929,Z2430,Z3971,Z929⟩,⟨(R u92 Z1325 92),Z2797,Z4124,(R u92 Z1325 92)⟩,⟨Z1750,(R (R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60) u188 188),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1817,(R u127 (R Z3258 u123 123) 127),(R u65 Z27 65)⟩,⟨Z654,(R Z2141 u44 44),Z3792,Z654⟩,⟨(R u85 Z1062 85),Z2573,Z4032,(R u85 Z1062 85)⟩,⟨Z1500,Z2897,Z1500,Z1500⟩⟩,⟨⟨Z155,(R u101 Z1892 101),(R u127 Z3299 127),Z155⟩,⟨Z784,(R (R Z2273 u106 106) u124 124),Z3909,Z784⟩,⟨(R u85 Z1157 85),(R Z2646 u123 123),Z4071,(R u85 Z1157 85)⟩,⟨Z1547,(R u57 Z2928 57),Z1547,Z1547⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1985 101),Z3439,(R u65 Z434 65)⟩,⟨Z824,(R Z2377 u106 106),Z3938,Z824⟩,⟨Z1223,(R u101 (R u85 Z2746 85) 101),Z4104,Z1223⟩,⟨(R u92 Z1644 92),(R u57 Z2952 57),(R u92 Z1644 92),(R u92 Z1644 92)⟩⟩,⟨⟨(R u91 Z541 91),Z2050,Z3656,(R u91 Z541 91)⟩,⟨Z936,Z2470,Z3987,Z936⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2804,Z4128,(R u92 (R u91 Z1375 91) 92)⟩,⟨(R Z1760 u106 106),(R u121 Z3137 121),(R Z1760 u106 106),(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1844 u44 44) u52 52),(R u127 (R Z3263 u123 123) 127),(R u65 Z67 65)⟩,⟨Z698,Z2203,Z3832,Z698⟩,⟨(R u85 Z1103 85),Z2591,(R Z4039 u106 106),(R u85 Z1103 85)⟩,⟨Z1529,Z2910,Z1529,Z1529⟩⟩,⟨⟨Z161,(R u101 (R Z1904 u69 69) 101),Z3306,Z161⟩,⟨Z792,Z2329,Z3922,Z792⟩,⟨(R u85 Z1171 85),Z2679,Z4077,(R u85 Z1171 85)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R u121 Z2934 121),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1995 101),Z3563,(R u65 Z447 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2413,Z3946,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 Z1271 121),Z2777,Z4112,(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u57 Z2956 57),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z547,Z2055,Z3670,Z547⟩,⟨(R u91 Z980 91),Z2485,Z3999,(R u91 Z980 91)⟩,⟨(R u92 (R u91 Z1422 91) 92),Z2839,Z4134,(R u92 (R u91 Z1422 91) 92)⟩,⟨Z1775,(R u121 Z3150 121),Z1775,Z1775⟩⟩⟩,⟨⟨⟨Z87,Z1866,(R u60 Z3277 60),Z87⟩,⟨Z751,(R Z2219 u123 123),Z3875,Z751⟩,⟨(R u85 Z1107 85),(R Z2615 u52 52),Z4043,(R u85 Z1107 85)⟩,⟨Z1537,(R u57 Z2918 57),Z1537,Z1537⟩⟩,⟨⟨Z285,(R u101 Z1935 101),Z3322,Z285⟩,⟨Z816,Z2348,Z3928,Z816⟩,⟨Z1202,Z2686,Z4084,Z1202⟩,⟨(R u127 (R u91 Z1597 91) 127),(R u121 Z2942 121),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩⟩,⟨⟨Z471,Z2009,Z3569,Z471⟩,⟨Z899,(R u127 Z2418 127),Z3952,Z899⟩,⟨(R Z1311 u28 28),Z2793,(R Z4117 u106 106),(R Z1311 u28 28)⟩,⟨Z1712,(R u60 (R u57 Z3001 57) 60),Z1712,Z1712⟩⟩,⟨⟨(R u91 Z558 91),(R u57 Z2074 57),Z3712,(R u91 Z558 91)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2490 57),Z4013,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1428 91) 92),(R u127 Z2850 127),Z4143,(R u92 (R u91 Z1428 91) 92)⟩,⟨Z1799,Z3201,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1811,Z3209,(R u65 Z21 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z2138 u44 44),Z3780,(R (R Z591 u28 28) u44 44)⟩,⟨Z1038,(R Z2563 u52 52),Z4025,Z1038⟩,⟨(R u85 Z1481 85),(R Z2885 u52 52),Z4155,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1889 101),(R u127 Z3293 127),(R u65 Z129 65)⟩,⟨Z779,Z2256,Z3903,Z779⟩,⟨(R u85 Z1112 85),(R Z2642 u123 123),(R Z4068 u106 106),(R u85 Z1112 85)⟩,⟨Z1544,(R u57 Z2925 57),Z1544,Z1544⟩⟩,⟨⟨Z402,(R u101 Z1941 101),Z3339,Z402⟩,⟨Z821,Z2370,Z3933,Z821⟩,⟨Z1220,(R u101 (R u85 Z2736 85) 101),Z4096,Z1220⟩,⟨(R Z1632 u28 28),(R u60 (R u57 Z2949 57) 60),(R Z1632 u28 28),(R Z1632 u28 28)⟩⟩,⟨⟨Z512,Z2045,Z3620,Z512⟩,⟨(R Z930 u81 81),Z2435,Z3972,(R Z930 u81 81)⟩,⟨Z1339,Z2798,Z4125,Z1339⟩,⟨Z1751,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u188 188),Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1818,(R u127 (R Z3259 u123 123) 127),(R u65 Z32 65)⟩,⟨(R Z665 u69 69),Z2142,Z3813,(R Z665 u69 69)⟩,⟨(R u85 Z1064 85),Z2588,Z4035,(R u85 Z1064 85)⟩,⟨Z1512,Z2906,Z1512,Z1512⟩⟩,⟨⟨Z158,(R u101 Z1894 101),(R u127 Z3300 127),Z158⟩,⟨Z786,(R u101 Z2304 101),Z3914,Z786⟩,⟨(R u85 Z1167 85),Z2674,Z4072,(R u85 Z1167 85)⟩,⟨Z1553,(R u121 Z2931 121),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1986 101),Z3500,(R u65 Z437 65)⟩,⟨Z825,(R Z2380 u106 106),Z3940,Z825⟩,⟨Z1224,Z2753,Z4105,Z1224⟩,⟨Z1656,(R u57 Z2953 57),Z1656,Z1656⟩⟩,⟨⟨Z542,Z2051,Z3660,Z542⟩,⟨(R Z962 u27 27),Z2476,Z3990,(R Z962 u27 27)⟩,⟨(R u91 Z1384 91),Z2806,Z4129,(R u91 Z1384 91)⟩,⟨(R Z1762 u106 106),(R u121 Z3138 121),(R Z1762 u106 106),(R Z1762 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1845,Z3264,(R u65 Z69 65)⟩,⟨Z700,Z2205,Z3854,Z700⟩,⟨(R u85 Z1104 85),Z2592,Z4040,(R u85 Z1104 85)⟩,⟨Z1530,Z2911,Z1530,Z1530⟩⟩,⟨⟨Z178,Z1905,Z3310,Z178⟩,⟨Z794,Z2335,Z3923,Z794⟩,⟨Z1182,Z2680,Z4080,Z1182⟩,⟨(R u127 Z1588 127),(R u121 Z2939 121),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1996 101),Z3564,(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 Z2414 127),Z3948,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2790,(R Z4114 u106 106),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2977 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z2057,Z3690,(R u91 Z548 91)⟩,⟨(R u91 Z982 91),Z2486,Z4003,(R u91 Z982 91)⟩,⟨(R u92 (R u91 Z1423 91) 92),(R u127 Z2840 127),Z4136,(R u92 (R u91 Z1423 91) 92)⟩,⟨Z1791,Z3158,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1868,(R u60 Z3281 60),(R u1 Z103 1)⟩,⟨Z753,(R Z2220 u123 123),Z3876,Z753⟩,⟨(R u85 Z1108 85),(R Z2616 u52 52),Z4046,(R u85 Z1108 85)⟩,⟨Z1539,(R u57 Z2920 57),Z1539,Z1539⟩⟩,⟨⟨Z291,(R u101 Z1936 101),Z3327,Z291⟩,⟨Z817,Z2358,(R Z3929 u106 106),Z817⟩,⟨Z1215,(R Z2695 u124 124),Z4086,Z1215⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R u121 Z2945 121) u123 123),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩⟩,⟨⟨Z472,Z2011,Z3570,Z472⟩,⟨Z922,(R u127 Z2420 127),Z3954,Z922⟩,⟨(R Z1312 u28 28),Z2794,(R Z4119 u106 106),(R Z1312 u28 28)⟩,⟨Z1724,(R u60 (R u57 Z3002 57) 60),Z1724,Z1724⟩⟩,⟨⟨Z560,(R u121 Z2102 121),Z3713,Z560⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2516 121),Z4017,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u92 Z1434 92),Z2851,Z4144,(R u92 Z1434 92)⟩,⟨Z1800,Z3205,Z1800,Z1800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1813,Z3210,(R u65 Z23 65)⟩,⟨Z598,(R Z2139 u44 44),Z3783,Z598⟩,⟨(R u21 Z1044 21),(R Z2565 u52 52),Z4027,(R u21 Z1044 21)⟩,⟨(R u85 Z1482 85),Z2886,Z4159,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1890 101),(R u127 Z3294 127),(R u65 Z130 65)⟩,⟨Z781,Z2258,(R Z3907 u106 106),Z781⟩,⟨Z1128,(R Z2644 u123 123),Z4069,Z1128⟩,⟨Z1545,(R u57 Z2926 57),Z1545,Z1545⟩⟩,⟨⟨Z404,Z1957,Z3433,Z404⟩,⟨Z822,Z2371,Z3935,Z822⟩,⟨Z1221,(R u101 (R u85 Z2742 85) 101),Z4100,Z1221⟩,⟨Z1635,(R u60 (R u57 Z2950 57) 60),Z1635,Z1635⟩⟩,⟨⟨Z513,Z2048,Z3651,Z513⟩,⟨(R Z932 u81 81),Z2465,Z3977,(R Z932 u81 81)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2802,Z4126,(R u92 (R u91 Z1372 91) 92)⟩,⟨Z1754,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u188 188),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1839 u44 44) u52 52),(R u127 (R Z3260 u123 123) 127),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z666 u69 69),(R Z2143 u44 44),Z3829,(R Z666 u69 69)⟩,⟨(R u85 Z1066 85),Z2589,Z4037,(R u85 Z1066 85)⟩,⟨Z1519,Z2907,Z1519,Z1519⟩⟩,⟨⟨Z159,(R u101 Z1895 101),Z3304,Z159⟩,⟨Z789,(R u101 Z2320 101),Z3918,Z789⟩,⟨(R u85 Z1168 85),Z2676,Z4074,(R u85 Z1168 85)⟩,⟨(R u91 Z1580 91),(R u121 Z2932 121),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1987 101),Z3509,(R u65 Z441 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2409,Z3941,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1226,Z2764,Z4107,Z1226⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2954 57),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z545,Z2053,Z3663,Z545⟩,⟨Z969,Z2482,(R Z3995 u106 106),Z969⟩,⟨(R (R u91 Z1393 91) u123 123),(R u127 Z2837 127),Z4131,(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z1763 u106 106),(R u127 (R u121 Z3143 121) 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1851,(R u60 Z3275 60),(R u65 Z70 65)⟩,⟨Z722,Z2214,Z3861,Z722⟩,⟨(R u85 Z1105 85),Z2593,Z4041,(R u85 Z1105 85)⟩,⟨Z1533,(R u57 Z2914 57),Z1533,Z1533⟩⟩,⟨⟨Z180,(R u101 Z1933 101),Z3319,Z180⟩,⟨Z795,Z2342,Z3925,Z795⟩,⟨Z1199,Z2683,(R Z4082 u106 106),Z1199⟩,⟨(R u127 Z1589 127),(R u121 Z2940 121),(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨Z459,(R u101 Z1998 101),Z3566,Z459⟩,⟨Z883,Z2415,(R Z3950 u106 106),Z883⟩,⟨Z1288,Z2791,(R Z4115 u106 106),Z1288⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2979 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z2060,Z3708,(R u91 Z554 91)⟩,⟨(R Z985 u81 81),Z2487,Z4006,(R Z985 u81 81)⟩,⟨(R u92 (R u91 Z1425 91) 92),(R u127 Z2841 127),Z4137,(R u92 (R u91 Z1425 91) 92)⟩,⟨Z1796,Z3181,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1869,(R u60 Z3282 60),(R u1 Z104 1)⟩,⟨Z757,(R Z2221 u123 123),Z3881,Z757⟩,⟨(R u85 Z1109 85),Z2626,Z4048,(R u85 Z1109 85)⟩,⟨Z1540,(R u57 Z2921 57),Z1540,Z1540⟩⟩,⟨⟨(R Z347 u69 69),(R u101 Z1937 101),Z3328,(R Z347 u69 69)⟩,⟨Z818,Z2359,Z3930,Z818⟩,⟨Z1216,(R Z2697 u124 124),Z4088,Z1216⟩,⟨(R u127 Z1599 127),Z2946,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z474,Z2030,Z3615,Z474⟩,⟨Z927,(R u127 Z2425 127),Z3957,Z927⟩,⟨Z1313,Z2795,(R Z4120 u106 106),Z1313⟩,⟨Z1726,(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u188 188),Z1726,Z1726⟩⟩,⟨⟨Z565,(R u121 Z2106 121),Z3715,Z565⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2537 u81 81),Z4019,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u92 Z1437 92),Z2855,Z4146,(R u92 Z1437 92)⟩,⟨Z1801,Z3206,Z1801,Z1801⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1972027 ok1972027)
