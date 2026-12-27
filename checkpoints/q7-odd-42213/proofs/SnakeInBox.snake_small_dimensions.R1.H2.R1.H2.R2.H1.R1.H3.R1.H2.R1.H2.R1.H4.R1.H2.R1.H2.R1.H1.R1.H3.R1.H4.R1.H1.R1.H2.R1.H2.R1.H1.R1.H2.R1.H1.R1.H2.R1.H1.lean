import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2756097 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7046832169) (lf 5436465167) (lf 66527500509225)) (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 1761367) (lf 16040730801)) (node (node (lf 954862087519248516) (lf 125355600674856) (lf 954862087519248516) (lf 954862087519248516)) (lf 17114325179) (lf 53332555767837) (lf 2072701)) (node (node (lf 53330676293661) (lf 14227955796) (lf 53330676293661) (lf 53330676293661)) (lf 127007083520135) (lf 9371954918371161194654) (lf 3473689))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 44535523123217) (lf 128108474212521)) (node (node (lf 96217938927759) (lf 116558702215196) (lf 96217938927759) (lf 96217938927759)) (lf 12148162708) (lf 53332287348809) (lf 1007699)) (node (node (lf 50029725442067) (lf 12080472116) (lf 50029725442067) (lf 50029725442067)) (lf 12953452704) (lf 123709890928845) (lf 70927023726655)) (node (node (lf 1008894837821505680) (lf 15772418144) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 99135754527527676485877768) (lf 123709890961569) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 15101206729) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358203) (lf 123709622509781) (lf 8121131061)) (node (node (lf 121506840682651) (lf 138551351017536) (lf 121506840682651) (lf 121506840682651)) (lf 55531042021381) (lf 53332690034775) (lf 70927023808577)) (node (node (lf 125905692598437) (lf 16644923512) (lf 125905692598437) (lf 125905692598437)) (lf 12175328519692063703106) (lf 130307766132933) (lf 3522881))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 13503516619794991923246)) (node (node (lf 3556941829) (lf 14362001443) (lf 3556941829) (lf 3556941829)) (lf 69823350956091) (lf 6241869851) (lf 16712007896)) (node (node (lf 10671579279) (lf 17046683715) (lf 10671579279) (lf 10671579279)) (lf 1630279) (lf 140202833862875) (lf 3416479)) (node (lf 11745435815) (lf 6241755205) (lf 128108608413863) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3293535) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 7449731087) (lf 128108608659625)) (node (node (lf 112711552835717) (lf 15771762704) (lf 112711552835717) (lf 112711552835717)) (lf 11289668610479358230546) (lf 12618104422856315822162) (lf 130857723298000)) (node (node (lf 1302663) (lf 136350717116456) (lf 1302663) (lf 1302663)) (lf 17114325151) (lf 68725718556749) (lf 114852675792889672658419804)) (node (node (lf 53330676293649) (lf 139652204838996) (lf 53330676293649) (lf 53330676293649)) (lf 8486430125394151096454) (lf 1843297) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 53331750363153) (lf 136904835670185)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 1564851) (lf 5973401673) (lf 679987)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 680003) (lf 123709890863261) (lf 115457138711704186097745982)) (node (node (lf 319523) (lf 126459138850916) (lf 319523) (lf 319523)) (lf 119311039013061) (lf 1013431976714698912) (lf 3359023))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 8265082710607389065360) (lf 15906676941)) (node (node (lf 10109185075051814354963) (lf 125354929586206) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 16845856923) (lf 136904298930391) (lf 7852564565)) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125907840344261) (lf 69825498701911) (lf 70926889394241)) (node (node (lf 99517413499013) (lf 17047576702) (lf 99517413499013) (lf 99517413499013)) (lf 1925325) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 102762089264516544363790356) (lf 16040911023)) (node (node (lf 46732801187861) (lf 1925155) (lf 46732801187861) (lf 46732801187861)) (lf 69823216607263) (lf 14832853203) (lf 16712007896)) (node (node (lf 2214846493) (lf 123158724870216) (lf 2214846493) (lf 2214846493)) (lf 56630687899719) (lf 123710025162911) (lf 3383707)) (node (lf 15503532199) (lf 14027432133) (lf 1071984270166769830) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 16040730831) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532083) (lf 14564384967) (lf 130857454665904)) (node (node (lf 117658348568710) (lf 12080144436) (lf 117658348568710) (lf 117658348568710)) (lf 35738356260897) (lf 105181121531399715726917660) (lf 139105067180253)) (node (node (lf 106113677910161) (lf 14362173526) (lf 106113677910161) (lf 106113677910161)) (lf 48933166964805) (lf 106390194929471084095471648) (lf 3522847))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 15101206735) (lf 876643)) (node (node (lf 26939175837705) (lf 138548935098396) (lf 26939175837705) (lf 26939175837705)) (lf 532533) (lf 6510288981) (lf 2056371)) (node (node (lf 981886983952621714) (lf 116561118134336) (lf 981886983952621714) (lf 981886983952621714)) (lf 1859779) (lf 139103053717661) (lf 140204511707326)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 7969930299079227113608) (lf 6913040483) (lf 3391797))) (node (node (node (lf 1140924423) (lf 3539321) (lf 1140924423) (lf 1140924423)) (lf 91277957943850287122137102) (lf 5704933395) (lf 15906480301)) (node (node (lf 1269907) (lf 138549069316126) (lf 1269907) (lf 1269907)) (lf 68723839311925) (lf 136903762026697) (lf 8121147479)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 125907571875973) (lf 69825498701855) (lf 3187075)) (node (lf 1026915284316102788) (lf 1794243) (lf 61029942616135) (lf 3424585))) (node (node (node (lf 756683911430455428) (lf 3342721) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702673) (lf 121510330785941) (lf 140203773452495)) (node (node (lf 117110136283283) (lf 98967321215016) (lf 117110136283283) (lf 117110136283283)) (lf 140200686117051) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 4362346527) (lf 15772221512) (lf 4362346527) (lf 4362346527)) (lf 56630687883271) (lf 140202699612375) (lf 3293455)) (node (lf 15503515783) (lf 15906480325) (lf 57731273498697) (lf 3490133)))) (node (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 16040845519) (lf 15638241481)) (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 4094074901) (lf 53332287348821) (lf 958547)) (node (node (lf 1261056276323008520) (lf 117659824472116) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 12953567408) (lf 123709890977949) (lf 139105000063196)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 57729796874249) (lf 123710025179345) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (lf 11611185293) (lf 14027432137) (lf 1925347)) (node (node (lf 7674566190327676371080) (lf 98966650126366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 532521) (lf 66526963769417) (lf 137454121795762)) (node (node (lf 51131384602653) (lf 126456722931776) (lf 51131384602653) (lf 51131384602653)) (lf 55531042054213) (lf 9298167940976811344028) (lf 70927023841401)) (node (node (lf 88253503491431971867082756) (lf 136354877866086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8560262142083443753096) (lf 107598678076773038304280644) (lf 3178813))) (node (node (node (lf 4899020805) (lf 3391869) (lf 4899020805) (lf 4899020805)) (lf 12819226791) (lf 14698586323) (lf 1957999)) (node (node (lf 5704425491) (lf 12885426211) (lf 5704425491) (lf 5704425491)) (lf 68723570810909) (lf 1117012018962530504) (lf 2039929)) (node (node (lf 10551960982613844549646) (lf 1925315) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 125908377182341) (lf 69825364418639) (lf 3293443)) (node (lf 56628003282983) (lf 5436448837) (lf 108203214755541699262988326) (lf 3195211))) (node (node (node (lf 15944059559941) (lf 98965710602256) (lf 15944059559941) (lf 15944059559941)) (lf 12953460909) (lf 990910679573217428) (lf 16040960209)) (node (node (lf 117110136283269) (lf 109962437656616) (lf 117110136283269) (lf 117110136283269)) (lf 106115691307167) (lf 53332555816989) (lf 17114816731)) (node (node (lf 2214830097) (lf 117661971955796) (lf 2214830097) (lf 2214830097)) (lf 127007486189767) (lf 122609976598687) (lf 3277077)) (node (lf 22542605918217) (lf 1695823) (lf 57731273269289) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 6375989319) (lf 15638257893)) (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (lf 12953460881) (lf 52232641470535) (lf 15906709713)) (node (node (lf 1302675) (lf 126455112319016) (lf 1302675) (lf 1302675)) (lf 140200551866527) (lf 68725987057741) (lf 68727732019293)) (node (node (lf 4362346513) (lf 15772319828) (lf 4362346513) (lf 4362346513)) (lf 127008023109831) (lf 9371954918371161129118) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 53331750412305) (lf 16712016073)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 99517749035156) (lf 66526963769431) (lf 1007667)) (node (node (lf 10404369013426366930962) (lf 15772057652) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1597507) (lf 139103322218709) (lf 115457138711704186634747998)) (node (node (lf 1008911880453079196) (lf 136354475212896) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 99135754527527676485861384) (lf 123709890896033) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3506547) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 123709085524113) (lf 13429720636300764741676)) (node (node (lf 1204243) (lf 116558836432926) (lf 1204243) (lf 1204243)) (lf 4228341811) (lf 119311441764553) (lf 8389566565)) (node (node (lf 121506840682645) (lf 139650862661696) (lf 121506840682645) (lf 121506840682645)) (lf 97926090784102505085681668) (lf 69825498701915) (lf 70927023611969)) (node (node (lf 99517145063557) (lf 16912449643) (lf 99517145063557) (lf 99517145063557)) (lf 1695949) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 1744981) (lf 13503584176538449985582)) (node (node (lf 5704425477) (lf 15033172003) (lf 5704425477) (lf 5704425477)) (lf 69823350956079) (lf 8255168603) (lf 2040040)) (node (node (lf 14966579355) (lf 17047249022) (lf 14966579355) (lf 14966579355)) (lf 47834058006599) (lf 123710025195679) (lf 3449251)) (node (lf 96218610196615) (lf 7315497029) (lf 1071984270166999238) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 100949364644900102929432590) (lf 16712016103)) (node (node (lf 112711552966797) (lf 136349106503696) (lf 112711552966797) (lf 112711552966797)) (lf 1482931) (lf 12618104419557713788998) (lf 130857723297968)) (node (node (lf 14429708423) (lf 138549740404776) (lf 14429708423) (lf 14429708423)) (lf 140200551768223) (lf 51132995575837) (lf 114852675792889672658419772)) (node (node (lf 88521357631633) (lf 123159664394326) (lf 88521357631633) (lf 88521357631633)) (lf 8486466154191170060422) (lf 106390194929471084095537232) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3506535) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 12396576851988690042896) (lf 9150634525732254580904)) (node (node (lf 927828394321764486) (lf 10469859356) (lf 927828394321764486) (lf 927828394321764486)) (lf 1564839) (lf 8120901719) (lf 111830139851395718072385586)) (node (node (lf 837756402579759250) (lf 12885450816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1614019) (lf 139103322218653) (lf 115457138711701987074490430)) (node (node (lf 417827) (lf 15301697636) (lf 417827) (lf 417827)) (lf 119310502109321) (lf 1013431976446263456) (lf 3211569))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 1728595) (lf 15906676909)) (node (node (lf 1220755) (lf 126454441230366) (lf 1220755) (lf 1220755)) (lf 1126004372998078618) (lf 136903762043081) (lf 7852433461)) (node (node (lf 990879889489084556) (lf 14362001475) (lf 990879889489084556) (lf 990879889489084556)) (lf 112713432342661) (lf 53332690001951) (lf 70926620958785)) (node (node (lf 125906229502117) (lf 138555109113976) (lf 125906229502117) (lf 125906229502117)) (lf 1695939) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 11879702697) (lf 102762974726248130400632852) (lf 17114718415)) (node (node (lf 83418980840616371454885892) (lf 16643981347) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11732417495893935505438) (lf 16846135515) (lf 2056315)) (node (node (lf 18144022470673) (lf 125357748158536) (lf 18144022470673) (lf 18144022470673)) (lf 47833655336967) (lf 140202833862863) (lf 3178761)) (node (lf 127004935774343) (lf 14832771277) (lf 1071983720075411622) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 14966972615) (lf 136904835915945)) (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (lf 1466515) (lf 14967038151) (lf 129757943038128)) (node (node (lf 270357) (lf 13087703092) (lf 270357) (lf 270357)) (lf 96718788228421268288176160) (lf 105181121517887267174711324) (lf 139105000063196)) (node (node (lf 123705863954577) (lf 15772336214) (lf 123705863954577) (lf 123705863954577)) (lf 57729796874311) (lf 106390194929471083827036192) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (lf 7315234829) (lf 123709085573265) (lf 1007723)) (node (node (lf 82209907429036952849072140) (lf 139648446742556) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 434217) (lf 66526426865737) (lf 1859795)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 139103053652125) (lf 140204511576254)) (node (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 8560226109437932765320) (lf 15504023779) (lf 3424565))) (node (node (node (lf 4899020807) (lf 3187075) (lf 4899020807) (lf 4899020807)) (lf 11879702695) (lf 6107619411) (lf 139104127590605)) (node (node (lf 1728659) (lf 139648580960286) (lf 1728659) (lf 1728659)) (lf 68723839311917) (lf 136904298930377) (lf 8523800679)) (node (node (lf 34636696870927) (lf 15435874371) (lf 34636696870927) (lf 34636696870927)) (lf 125908377247941) (lf 69825364451415) (lf 3227907)) (node (lf 1026919682362613892) (lf 1925339) (lf 61029808365639) (lf 3457353))) (node (node (node (lf 900799099506311300) (lf 85771570872336) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751766697) (lf 121510599237781) (lf 140203773452463)) (node (node (lf 99516339626117) (lf 105564391079976) (lf 99516339626117) (lf 99516339626117)) (lf 12953575599) (lf 1810525) (lf 17114833147)) (node (node (lf 6509830175) (lf 136352864600136) (lf 6509830175) (lf 6509830175)) (lf 98530627489893313900199942) (lf 122610245099679) (lf 3522833)) (node (lf 1035923583082487942) (lf 13758931085) (lf 57731273498665) (lf 3539285)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375461) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 15638241449)) (node (node (lf 43433863536647) (lf 10469531676) (lf 43433863536647) (lf 43433863536647)) (lf 3557072917) (lf 48934106603593) (lf 1007735)) (node (node (lf 17044376608787) (lf 123157382692916) (lf 17044376608787) (lf 17044376608787)) (lf 12953567392) (lf 139103053766869) (lf 16980476124)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 99135754527527676485877828) (lf 123710025179297) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (lf 15906218149) (lf 15101206733) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120705065) (lf 6510288969) (lf 8389599349)) (node (node (lf 85837127537679366701088780) (lf 12885778496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 46734143692805) (lf 9298167940976811278492) (lf 70927023841377)) (node (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 647245) (lf 107598678076773038304280612) (lf 3211583))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 14295916691) (lf 69826438291535)) (node (node (lf 1946329093) (lf 1597475) (lf 1946329093) (lf 1946329093)) (lf 68723570745373) (lf 1117015867454570696) (lf 8121147497)) (node (node (lf 10805829787) (lf 16643981379) (lf 10805829787) (lf 10805829787)) (lf 7822338331541218279556) (lf 69825364418591) (lf 3326211)) (node (lf 56627600613383) (lf 6241787981) (lf 108203214782563297027211302) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 972894631594852500) (lf 16040960177)) (node (node (lf 810733704834072708) (lf 116559507521576) (lf 810733704834072708) (lf 810733704834072708)) (lf 140200686117039) (lf 51133398294557) (lf 17114816699)) (node (node (lf 4362346525) (lf 123159530176596) (lf 4362346525) (lf 4362346525)) (lf 113812943986823) (lf 140202699579551) (lf 3375385)) (node (lf 3288670247) (lf 5436465223) (lf 66527500738633) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 7449731143) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 125353990062096) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 103367511432038939215151174) (lf 15906709681)) (node (node (lf 14429708435) (lf 11275165736) (lf 14429708435) (lf 14429708435)) (lf 12819226783) (lf 53332555702301) (lf 70926889492573)) (node (node (lf 6509830161) (lf 136353669906516) (lf 6509830161) (lf 6509830161)) (lf 127008023044231) (lf 9371954918370892693662) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 128655344124076) (lf 53331750395977) (lf 16712016041)) (node (node (lf 113811198713999) (lf 123155772080156) (lf 113811198713999) (lf 113811198713999)) (lf 99517749035156) (lf 6510288983) (lf 811091)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 123709890928797) (lf 115457138711704186634747966)) (node (node (lf 1008911880453079184) (lf 138553498501216) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 114912455614601) (lf 1013431976714764496) (lf 3309867))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (lf 3288719375) (lf 14027399313) (lf 13429788191944845393964)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 12819325083) (lf 136903762043093) (lf 8389566549)) (node (node (lf 121506840682637) (lf 13423370312) (lf 121506840682637) (lf 121506840682637)) (lf 97926681079912863791333380) (lf 53332690034719) (lf 70926889590881)) (node (node (lf 125906229469349) (lf 16913358972) (lf 125906229469349) (lf 125906229469349)) (lf 1679555) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605713) (lf 51132995510293) (lf 17114718439)) (node (node (lf 5704687637) (lf 15301640227) (lf 5704687637) (lf 5704687637)) (lf 69823350956063) (lf 104576584825608357357961242) (lf 2040024)) (node (node (lf 8191210140627843104910) (lf 116561655005256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 56630151028807) (lf 123710025162959) (lf 3514795)) (node (lf 127005338443943) (lf 7315628109) (lf 1071984270166999206) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 14027448519) (lf 15638257865)) (node (node (lf 774704907479523460) (lf 138548129792016) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550840499) (lf 12618104422856315822150) (lf 1071986469257216176)) (node (node (lf 1761439) (lf 139649252048936) (lf 1761439) (lf 1761439)) (lf 9371810785588751483038) (lf 68725718556701) (lf 114852675792889672658288700)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 8486466157489704943750) (lf 106389051217826615441096736) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 3020201997) (lf 123709085573321) (lf 893035)) (node (node (lf 927837191354310790) (lf 15771861020) (lf 927837191354310790) (lf 927837191354310790)) (lf 12752142502) (lf 53332287332425) (lf 2056419)) (node (node (lf 981871590655615122) (lf 13087801408) (lf 981871590655615122) (lf 981871590655615122)) (lf 1630403) (lf 139103053717709) (lf 115457101795695841518534718)) (node (node (lf 811043) (lf 15772450916) (lf 811043) (lf 811043)) (lf 119311039013001) (lf 1013430876934635680) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 5839167571) (lf 16980484301)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 123709622493385) (lf 8523817079)) (node (node (lf 990878240020267148) (lf 14362894422) (lf 990878240020267148) (lf 990878240020267148)) (lf 125908377215173) (lf 69825498701903) (lf 14167680482238421270592)) (node (node (lf 125906229436549) (lf 139654620758136) (lf 125906229436549) (lf 125906229436549)) (lf 1794255) (lf 1062977070777794724) (lf 3375433))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783057) (lf 102762974708232082422267924) (lf 17114718383)) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (lf 12953575611) (lf 14832853147) (lf 8523849851)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 56629748359175) (lf 123710025097375) (lf 3178765)) (node (lf 11745419399) (lf 15906513101) (lf 1908841) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 1044928033423917192) (lf 16040714439) (lf 128108608430249)) (node (node (lf 17043571204103) (lf 92369446043676) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 999917878962176198) (lf 974965)) (node (node (lf 172041) (lf 109963242962996) (lf 172041) (lf 172041)) (lf 106115691323553) (lf 123709890978005) (lf 16980590828)) (node (node (lf 123708011454623) (lf 136353804124246) (lf 123708011454623) (lf 123708011454623)) (lf 44535120453641) (lf 106390194929469984315408416) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 14027448465) (lf 1941739)) (node (node (lf 114909770817673) (lf 10603487262) (lf 114909770817673) (lf 114909770817673)) (lf 8120606761) (lf 5973385289) (lf 1859763)) (node (node (lf 33537319477275) (lf 123158187999296) (lf 33537319477275) (lf 33537319477275)) (lf 46734412161093) (lf 9298167940976811344076) (lf 140203706269886)) (node (node (lf 55528894341157) (lf 15435915366) (lf 55528894341157) (lf 55528894341157)) (lf 8560262138234951729288) (lf 1053968771944571074) (lf 3506485))) (node (node (node (lf 1140924421) (lf 3219847) (lf 1140924421) (lf 1140924421)) (lf 12819243183) (lf 5839151123) (lf 139104127590573)) (node (node (lf 1220629) (lf 11274616867) (lf 1220629) (lf 1220629)) (lf 68723839311901) (lf 1008925627905638600) (lf 8523800663)) (node (node (lf 10551960966121102983182) (lf 15436636262) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 117111747289221) (lf 52232909938719) (lf 3252619)) (node (lf 1026919682631049348) (lf 1053962173398220994) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 900812293645844612) (lf 86871082516496) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879686313) (lf 121510330671253) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 11274838056) (lf 117108525670533) (lf 117108525670533)) (lf 12953575583) (lf 53332555817045) (lf 16980599003)) (node (node (lf 53328528793617) (lf 138551887888456) (lf 53328528793617) (lf 53328528793617)) (lf 98531217785703672605851654) (lf 140202699612319) (lf 3522835)) (node (lf 1384489) (lf 15906611405) (lf 66527500755017) (lf 3359063)))) (node (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 1712209) (lf 136904835899593)) (node (node (lf 9961593105863934074886) (lf 13087506460) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 93091568025196665124454420) (lf 66526426882133) (lf 974931)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (lf 106115624206496) (lf 121510733455517) (lf 2089087)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 99135164195684672269221896) (lf 123710025113761) (lf 3506473))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 123709085556881) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 10603749406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 991297) (lf 8120967257) (lf 8121131109)) (node (node (lf 85837127663781805736280084) (lf 15772155968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55530236715013) (lf 9298167940976408625308) (lf 70927023841345)) (node (node (lf 99517413531813) (lf 139653412798566) (lf 99517413531813) (lf 99517413531813)) (lf 745549) (lf 107598678058756990325784612) (lf 3309887))) (node (node (node (lf 4899086345) (lf 3441021) (lf 4899086345) (lf 4899086345)) (lf 12819226767) (lf 14698602707) (lf 69826438291503)) (node (node (lf 3557007381) (lf 13422362659) (lf 3557007381) (lf 3557007381)) (lf 95507501207548606221221916) (lf 1117015867454554312) (lf 8658034793)) (node (node (lf 12819112095) (lf 16644595832) (lf 12819112095) (lf 12819112095)) (lf 8412634141899923931268) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 128108608643271) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (lf 106114751733905) (lf 990909030104334484) (lf 16040927441)) (node (node (lf 954848892909928580) (lf 117659019165736) (lf 954848892909928580) (lf 954848892909928580)) (lf 140200686117023) (lf 53332555767885) (lf 16846119099)) (node (node (lf 6509830173) (lf 125358553464916) (lf 6509830173) (lf 6509830173)) (lf 127008023060679) (lf 140202699514015) (lf 3408153)) (node (lf 3288670245) (lf 6376005711) (lf 66527500738601) (lf 3490135))))) (node (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 7449862223) (lf 128108608659657)) (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 12617996333166656897094) (lf 15906513073)) (node (node (lf 1761427) (lf 15771959336) (lf 1761427) (lf 1761427)) (lf 17114325167) (lf 68725987057693) (lf 70926889492541)) (node (node (lf 6510092321) (lf 138552693194836) (lf 6510092321) (lf 6510092321)) (lf 7896134315035445444742) (lf 9371950412022486253726) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 53331750395921) (lf 15638012073)) (node (node (lf 113811198697607) (lf 125354795368476) (lf 113811198697607) (lf 113811198697607)) (lf 12148048020) (lf 66526426882121) (lf 811059)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 581699) (lf 139103322218701) (lf 115457138711704186634616894)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (lf 119310502125705) (lf 1013431976714764448) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 15101206673) (lf 16980484325)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (lf 16845889723) (lf 123709622509769) (lf 8389566517)) (node (node (lf 720662262378037388) (lf 14227767363) (lf 720662262378037388) (lf 720662262378037388)) (lf 117111747322053) (lf 53332690001999) (lf 70926889590849)) (node (node (lf 125905424130181) (lf 17046683755) (lf 125905424130181) (lf 125905424130181)) (lf 1794253) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (lf 11215908654132681343016) (lf 102762974726248130400632900) (lf 16040911055)) (node (node (lf 29139004465157) (lf 15435874339) (lf 29139004465157) (lf 29139004465157)) (lf 69823216705567) (lf 14967087323) (lf 16712007896)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 43435608825863) (lf 140202833862871) (lf 3547567)) (node (lf 11342766215) (lf 7315496973) (lf 1044962122311188646) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3408225) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 14966989007) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 14967054551) (lf 130857723101360)) (node (node (lf 1761415) (lf 105565196386356) (lf 1761415) (lf 1761415)) (lf 1581121) (lf 105180088500219139439820828) (lf 114852565098911132447113276)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 106390194929471084095537184) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 14027448521) (lf 909419)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 4362510377) (lf 66526963769429) (lf 2056403)) (node (node (lf 981886983818403986) (lf 109964048269376) (lf 981886983818403986) (lf 981886983818403986)) (lf 1728707) (lf 121510330736797) (lf 140204511707358)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 8560262142083443769540) (lf 1859683) (lf 3227955))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 6107603027) (lf 16980484269)) (node (node (lf 12013707411) (lf 136350046027806) (lf 12013707411) (lf 12013707411)) (lf 68723570860061) (lf 136904298930389) (lf 8121147495)) (node (node (lf 990879889489035404) (lf 15033983072) (lf 990879889489035404) (lf 990879889489035404)) (lf 117111478853765) (lf 53332689936415) (lf 3162371)) (node (node (lf 810742502202318980) (lf 139654889193596) (lf 810742502202318980) (lf 810742502202318980)) (lf 1925327) (lf 1892455) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 3309953) (lf 110512261177481) (lf 110512261177481)) (lf 12953460911) (lf 102762974726248130400518164) (lf 16040714415)) (node (node (lf 117108525670547) (lf 17046683683) (lf 117108525670547) (lf 117108525670547)) (lf 106115691405471) (lf 16846151899) (lf 8523833435)) (node (node (lf 2214846481) (lf 13422649416) (lf 2214846481) (lf 2214846481)) (lf 56630687948871) (lf 140202833862815) (lf 3326221)) (node (lf 15503581351) (lf 14832738501) (lf 66527500755045) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 13893165199) (lf 16712016101)) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (lf 29140480991253) (lf 1777753) (lf 1007733)) (node (node (lf 729097) (lf 116560312827956) (lf 729097) (lf 729097)) (lf 106115624206496) (lf 139103322218715) (lf 16980590812)) (node (node (lf 106113677893777) (lf 138552827412566) (lf 106113677893777) (lf 106113677893777)) (lf 44535120437257) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 123709085556937) (lf 1958123)) (node (node (lf 6493974569610265067656) (lf 92369580261406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 991285) (lf 8120901717) (lf 1728691)) (node (node (lf 51131384569883) (lf 125357211287616) (lf 51131384569883) (lf 51131384569883)) (lf 55530505183301) (lf 8265136760400524181660) (lf 1148555359906676926)) (node (node (lf 55528894275589) (lf 15772467302) (lf 55528894275589) (lf 55528894275589)) (lf 8560262142083443769480) (lf 1876069) (lf 3522869))) (node (node (node (lf 40133315338245) (lf 3375485) (lf 40133315338245) (lf 40133315338245)) (lf 16040468655) (lf 14430150867) (lf 9298226494919463764140)) (node (node (lf 1946329107) (lf 12080021539) (lf 1946329107) (lf 1946329107)) (lf 68723570810925) (lf 1117015867454570708) (lf 7986798679)) (node (node (lf 10551960982613844549658) (lf 1597547) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 125907840311429) (lf 69825364451359) (lf 3260675)) (node (lf 1368103) (lf 1679437) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 1155085) (lf 92368640737296) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 990910679573217476) (lf 16040960233)) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (lf 17114341567) (lf 68725987057755) (lf 16980598971)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 118211393167559) (lf 140202699579599) (lf 3227925)) (node (lf 2751782949) (lf 8707854109071898083468) (lf 66527500754985) (lf 3408215)))) (node (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 113809185431687) (lf 109961632350236) (lf 113809185431687) (lf 113809185431687)) (lf 12148162724) (lf 5973401685) (lf 1007715)) (node (node (lf 50029859676187) (lf 126455917625396) (lf 50029859676187) (lf 50029859676187)) (lf 106115624206496) (lf 139103053766813) (lf 70927023726687)) (node (node (lf 864779649745649808) (lf 15033262176) (lf 864779649745649808) (lf 864779649745649808)) (lf 99135754527523827993837576) (lf 123709890961617) (lf 3162411))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 1062946280693858444) (lf 14027432081) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 991273) (lf 8120901705) (lf 8121131093)) (node (node (lf 85837127663781805736230924) (lf 136352327729216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55531042086981) (lf 1826911) (lf 70927023808609)) (node (node (lf 95119098552453) (lf 16643981419) (lf 95119098552453) (lf 95119098552453)) (lf 745551) (lf 130307497681061) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 14430134419) (lf 69826438094895)) (node (node (lf 5704491029) (lf 14227767331) (lf 5704491029) (lf 5704491029)) (lf 1564735) (lf 1794139) (lf 113643749955258445950943320)) (node (node (lf 14966595743) (lf 16913031292) (lf 14966595743) (lf 14966595743)) (lf 8412670172895966150788) (lf 123710025195735) (lf 3391749)) (node (lf 10847144907794593103878) (lf 5436448781) (lf 131407277777063) (lf 3293515))) (node (node (node (lf 9887797121270329483268) (lf 109960827043856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460905) (lf 990910679573102740) (lf 16040927409)) (node (node (lf 954862087519248530) (lf 123156577386536) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819325087) (lf 68725987057749) (lf 9372081034554964132026)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 118210990497927) (lf 8265145767599913156766) (lf 3424537)) (node (lf 3288670217) (lf 7449747535) (lf 57731139051561) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x274625c84af12c9 0x274e1b484a10909 0x275607981c9054d 0x3cc4ebc1c3054d) (w 0x276e376872693b3 0x119a4eec44d0911 0x8924efc7090d42 0x1c9a178c2f105f6)) (q (w 0x24924f0c69d0d42 0x20724f1c6cb0542 0x1a7424349e590b6 0xfcc0474487891a) (w 0x152c2528486811f 0x12362bb849487e7 0x1f344f3c8650fe9 0x17e41cf89e9890e))) (q (q (w 0x216c42c49eb86d2 0x1c244f6c80f10b3 0x18fc28189ef8b1e 0x27ce35a85e493e3) (w 0xf54048809f0175 0x27de357872e93eb 0x11e4323802d06b9 0x116437a871308ee)) (q (w 0x27ee4f3877a93f3 0x27f638986af08f1 0x11aa4ffc6f30e25 0x218a500c44d0936) (w 0x1c9c42b8a0390ca 0x1bb436a855b0e1a 0x3e41a7847a940b 0x249c323891c940f)))) (q (q (q (w 0xbbc17c82249413 0xbe62d885d485df 0x24fc49784d11261 0x1e2642d87889417) (w 0x28364318865108d 0x1fa2507c6f30e2d 0x24fa508c7f510ca 0x284e4d188cf032a)) (q (w 0x169250ac8550fb1 0x21944064a178882 0x11b250dc8631433 0x20fc3554a1d9422) (w 0x21543d0483f8ed2 0x288641e87fa943f 0x1a942de4a239052 0x289e42d87ea944b))) (q (q (w 0x28643fa4a29901e 0x179a515c4851433 0x205c40a4a2d83d2 0x28be42687ec902b) (w 0x11da518c6a10e45 0x1bcc38a4a33868e 0x28de31186e8946b 0x11fa51cc2730449)) (q (w 0x9fc1904a3b868e 0x22e045814a947b 0x8620a5c6470e35 0x202c3ef4a3f838a) (w 0x290610d83c10f4a 0xa82521c6e512e5 0x291e0788a45851e 0xc62524c0f1001d))))) (q (q (q (q (w 0x6f41534a4b84fe 0x11a434c846e949b 0x1e2c3b187ed08d3 0x1e9a3f6c5010276) (w 0x11e23d3c21b0eba 0x193c1124a4f88ae 0x294e36a89cc94a3 0x11e252ac6f70449)) (q (w 0xa2c1504a578a62 0xed41f483b694b3 0x297611a822494b7 0x3a3d8c85b0f61) (w 0x193438d4a5f92ba 0x20f43f74a618a66 0x16f42368a639042 0x299e514859494cb))) (q (q (w 0x892534c0f70541 0x299c2374a6b8602 0x299e40b87f088df 0x212a536c63d0e35) (w 0x289c4244a6f909a 0x2096432882494e3 0x1a22539c6ef0e4d 0x1bd42784a758c8e)) (q (w 0x1e963d2821a94ef 0x29e630a81eb042d 0x19d253dc52b0e2d 0xfc43444a7d882a) (w 0x2a0613a821894ff 0x2a0e13981bd0431 0x1a4a542c27f063d 0x1222543c64f04ea)))) (q (q (q (w 0x22fc0074a8993c2 0x2a2e2518486917f 0x189c546c27f042d 0x2a46426885c951f) (w 0x1c32524c0f91491 0x14bc51d4a938a0e 0x245425689169477 0x2a5e1a685c8952b)) (q (w 0x1b9a37ec6fd0d71 0x32c0074a9989a2 0xf0450a88329537 0x21343fc4a158cc2) (w 0x1f4254fc869153b 0x2a8640887d1909a 0x1cba551c5930742 0x21143a94aa58de6))) (q (q (w 0x2aa600087a3154f 0xf040008aa70fb5 0x2aae4f6870c954f 0x862556c28b0545) (w 0x147c2784aaf80d2 0x286c3934ab1824e 0xb942a885931567 0x1d6e3ae875a956b)) (q (w 0xf043b688530fad 0x119c35285b88ebb 0x1d863b087eb103a 0xa8407980ed001d) (w 0x1fae40b87fc8edb 0x29623fec0ed1489 0xc444ed481d81e6 0x215c434858f0e1a)))))) (q (q (q (q (q (w 0x1fe43b48763101a 0x113436a84850fea 0xc4627f86c50dda 0xc6a3b4c6f50d71) (w 0x28ac2c74a4585da 0x24dc19c892e9457 0x103432883d4956f 0x2ae619686910d16)) (q (w 0x163a55dc44d08d5 0x8dc3444aab9556 0x28642c74abd8d22 0x17862f086e2957f) (w 0x195a370c4c50dc1 0x892560c689157a 0x205c3ea4ac38df6 0x1e163b38784958b))) (q (q (w 0x119a563c18d0641 0x37c44b4ac98672 0x2b36517885c9597 0x1fc438686a108d5) (w 0x1ed43b1876510ba 0x1d4c00047638f66 0x1b143b147538eaa 0x96412983188eab)) (q (w 0x1d962ff839e8ec7 0x1d9237ec45d0df9 0xce448e476580c2 0xf8c38447b3922a) (w 0x1fc6145829e8f6b 0x892567c42910f1 0xb7c3924ad183ca 0x1d9e3b387b695a7)))) (q (q (q (w 0x86a3dbc27d0181 0x72c3f84aa99552 0x1e8e3d1821a95ab 0xf0256bcacd08d5) (w 0x6bc15347db8fb6 0x13c256cc6a50b7a 0x1be42ba8adb824e 0x2b7e32385c695bb)) (q (w 0x227a570c9e50f9d 0xac1504ae381be 0x2b9e41e87d295cb 0x39456547818f02) (w 0x2ba632a85c69597 0x2bae0c3817d1131 0x2576ca270ef9 0xc5a3a7c7510e9e))) (q (q (w 0xa2c3b6475185ea 0x2bbe280858e8edb 0x1cc2578c17d0b1d 0x15241884af385ee) (w 0xa840158a9a8623 0x18ec5614a9b8fe2 0x2bd6576846a9587 0x2264159876d121d)) (q (w 0x225257bc1e911e6 0xac415c88f10eda 0x1dfa3b6c1e915ee 0xa441654af7909a) (w 0x2bee379873095f3 0x282a57ec3590b91 0x28642c94a0b8572 0xd6423f4aff890e))))) (q (q (q (q (w 0x23f42a4890c9603 0x2c1614986b89607 0x7a44794b0788b6 0xb640b68aaa9613) (w 0x34c2304b0b8d8e 0x115c23d44618d72 0x2c3e432881a961b 0x2c462ad82e50e4d)) (q (w 0x1a2a589cacd0e19 0x2a6a58ac69107da 0x2a6e026832d0516 0xc84079823503a1) (w 0x2c5e0cd82a1053e 0x176258cc4d3146d 0x208c41585bd03ee 0x16c436487d5102e))) (q (q (w 0x17e43d9891d073e 0x2c6e1b48617122a 0x133c48c89170dae 0x1b9437184970992) (w 0xacc48f891500c2 0x2c5e58b80fc963b 0x1fc401580cb0396 0x2c7e14582250542)) (q (w 0xf4c31c895908c1 0x13242678b1f0c76 0xa2c17682f30dca 0xe7c30b8ab687a7) (w 0x122c3fa88650f9a 0x24c436b844d06d2 0x125c26484cf1266 0x118649786e30dca)))) (q (q (q (w 0x12a41b4855b090d 0x17e4030846092b3 0xab41e98939125e 0x2c640fa8b1d0516) (w 0x2c8e06580fc9643 0xbc2592c6170dc5 0x2c9e18d832104ee 0xa7a594c4c90dc9)) (q (w 0x8dc38a86b1046a 0x27ee4fd81189657 0x2cb63bd80d50231 0xa2c597c2f50559) (w 0x2cce14582ac9663 0x2c7a59ac50d08d5 0x2ccc59bc2ed05e6 0x24fc4e081f508c6))) (q (q (w 0x222c22180ba9673 0x18402d809312e6 0x1e3c08c8159009e 0x1fe4432884d0ef6) (w 0x110434747f98fea 0x1a843968b3b8cb2 0x222c22183b0967b 0x16f4027805b0666)) (q (w 0x21943bd881b0232 0x1a642668b3d10c6 0x1fe44ac848912e6 0x17cc2d8855b0dae) (w 0x47408f8a40967b 0x55c0ec83e3167f 0x1e4410185bd0b76 0x21943e1879b1036))))))) (q (q (q (q (q (q (w 0x1b0c396886310da 0x169429189cb0dda 0x26fc33a83f90832 0x2734475895b1382) (w 0x1a3c4dc85f30b62 0x25cc59d8441135e 0x2cf424b84a9022e 0x72c11c855b135e)) (q (w 0x2734113823b046a 0xbb417982f7044a 0x26e436b89c105be 0x5a406a87f1035e) (w 0xa2c15080f7115e 0x45e15f82b3124a 0x2cc4467828b055a 0x261415f82b3124a))) (q (q (w 0xacc492893f1672 0x4621f1c2bf1642 0x7243f8479b95da 0xbcc52f82251037) (w 0xab4087810705da 0x249414583e3132a 0xacc59089c1127e 0x206c52f43e3857e)) (q (w 0xbcc112810f020e 0xa2c15682ed1382 0x218e42688689037 0x11041db84cd163d) (w 0x2772576c9c10c1a 0x2bb2590c49f0ff2 0xbd40658111007e 0xbb417981f51036)))) (q (q (q (w 0x2bb649f828b055a 0x77c10d8a1f0f2d 0x1cb4101811d049e 0x21a43ce815902ae) (w 0x213440b86a10f1e 0x1fe43bf87830912 0x23ac4df81690232 0x2c820efc55b0daa)) (q (w 0x2dc4c2888b02de 0x77c457819b01ee 0x11403084a90bfe 0x4444b98031007e) (w 0x3540658aed135e 0x8d411c82a10396 0x1b542ad87f1035e 0x2734113881b132a))) (q (q (w 0xbcc17b88cf044a 0xab416f82f505da 0x270449f89250516 0xf4c15641df8b9e) (w 0x93e26786e48407 0xc323cbc60b0dc5 0x179a3cec21d043e 0x287e302881b8b66)) (q (w 0x2bb600280030221 0x74e5768a5903a5 0x11b2598c6730449 0x2ce60b480df0f36) (w 0x207a101c28b0405 0x2d063858b3d9522 0x77a5a1c5650929 0xafc15983e30f2e))))) (q (q (q (q (w 0x224098814c83bf 0x2ca448c4089843e 0x44406582a087c7 0x2d1e0ca831a968b) (w 0x1241558b45968a 0x1fc25a4cb290516 0x2d2e1458ae595ca 0xf8c5a48b291265)) (q (w 0x12525a6c1df0566 0x24925a7c45d0abe 0x14a40454b519696 0x41c0248a5e8117) (w 0x2d560838a5e96a7 0x4625a8cb5116a5 0x159c3994b5382f2 0x2d444ca4b5785ee))) (q (q (w 0x77c15f82b3169a 0x45c0f88a48969b 0xbd446782a112ba 0xafc15989250516) (w 0x25760b38320822f 0x35408b89851642 0x1fc41508239046a 0x273411286d50ab6)) (q (w 0xbd417b82ed119e 0xa2c4e082df04b2 0x45e15f82b3124a 0x1204024828b1689) (w 0x29241504b21927e 0x2774508846a9493 0x249408b8b20968b 0x77c15f82b3127e)))) (q (q (q (w 0x3541504117969a 0x2d6640b882a96a3 0x245c48a80611635 0x1b9424b84cf09a6) (w 0x1e1408c4b1b8dc6 0x1b5c1598b1a96b7 0x2d7602481f29637 0x4625afc76303ea)) (q (w 0x1e5c5af4af595ea 0x2d86364846c96bf 0x1c325b1c937156e 0x288c2454ad795ae) (w 0x17645ac87d496cb 0x16c40308369073e 0x188c49b892f156e 0x1b8c49c85ed0c2e))) (q (q (w 0x1cd23eac49f0f2e 0x22ec5acc56f0612 0x75c3ea4b399672 0x18459c47d596be) (w 0x1844302892f156e 0x7c43b686e30bbe 0x1b5436b89431272 0x113424f87d50d2a)) (q (w 0x24c22efcb5f125a 0x45c5af85df049e 0xa7a08bc1df169a 0x77e10f828d03a2) (w 0x3a2efc19b0641 0xab457682930096 0xc6c2408b5f032a 0x249449482f707c6)))))) (q (q (q (q (q (w 0x45c19682bf0566 0x7d45a482028d2b 0xbdc54d82ac8407 0x1a541458203139a) (w 0x46234ac117057e 0x122a3b6c3a10f02 0x2c7a3c0c7d31442 0xbb4179804b1492)) (q (w 0x2a6c145832d055a 0x80e10189c103ea 0x7ca3e9c0df115d 0xac52f47d58ec6) (w 0xa2c15087f10196 0x80e15f82029443 0x197632d865d1481 0x45a524c4410771))) (q (q (w 0x2c6458e42038406 0xafc1598203124a 0x11343c0839e9537 0x133c48e89170672) (w 0x1b9425485ed0c0a 0x45c1b083e30dc6 0xafc1598203124a 0x1ba2302c0611536)) (q (w 0x132437447818c16 0x245436a8604963b 0x2a6c1f186e30c22 0xacc34a8203124a) (w 0x1e5c49f4203857e 0x18461018605857e 0xcb426484d30715 0x24fc02586110dca)))) (q (q (q (w 0x45e15f81170406 0x4ba101c1d70bad 0x2844245412f89da 0xda424d8a010c23) (w 0x89234ac44d0dae 0xc8413c826f148a 0x2916566870e9403 0x16ea40fc84d103d)) (q (w 0x19040d8870f167a 0x47c09e4a9b8d86 0x1cb44318826959b 0x20a641e882890c7) (w 0x2a6a2b4c5690b55 0x15942d54a9b85b6 0x188c4b24b1f8862 0x25404b8aa89673))) (q (q (w 0x55c0ac811d0236 0x20f44104b4982d6 0x20f6279847e9043 0xc6c190827705dd) (w 0x2d7e35882a0969b 0x13cc06a8b678e2e 0x212a5b4c46708da 0x1ce436f870d1522)) (q (w 0x211a425c6bb0dda 0x1b7c2438a9193ce 0x1b7a5b5c4a706d2 0x2a442444a0d941a) (w 0x12742268a918dbe 0x2dbe176822496db 0xec2092c1250595 0xbdc1564b718666))))) (q (q (q (q (w 0x1ce450689da96e7 0x841534b758d9a 0x29c42354b77803e 0x17dc4b64a718dbe) (w 0x191c38a4b798c02 0x16f458787f496f7 0x16c41b483390916 0x297612a8a5c8feb)) (q (w 0x2972587c0430bcd 0xc8415082a7051a 0x2db63688b6c96fb 0x2dfe2f586ad0e61) (w 0x1cba5c0c6b5053d 0x1ad41514b838cca 0x1d6e3ad8000970b 0x4f409f807b167d))) (q (q (w 0x25c59f82db02d6 0x1e3c0ac81570132 0x179a04bc16b0f16 0xe8a0b5c5b30c06) (w 0xbb452e405f80be 0x2e1e36a8b108f17 0x281639e82e51409 0xa8a535c30714d5)) (q (w 0x1cf45894b89839a 0x96c1564b138dda 0x1bcc18387311717 0x2e3e2d885d6971b) (w 0x25ca5c8c5611705 0x1f0c3e04b7196e2 0x2e4e43683130f83 0xda45cac5b10bb1)))) (q (q (q (w 0x2e6654f8488972f 0x1bb439e855b1622 0x1b5c5cb4b9b8daa 0x148c11d871a972f) (w 0xac06580fd044a 0xa7c0cd82ed05e6 0xa2c19083190542 0x2e7e1318318973b)) (q (w 0x24fa5d0c2f70631 0x24e25d1c2bf0dca 0x1cc2230c60508c2 0x7fc23046059586) (w 0x2e8c26981170402 0xab2230c2bf127e 0x118c59b828b1642 0x218c5c74b219382))) (q (q (w 0x18341db48639676 0x218c4dc8b378882 0x18fc59f486384c6 0x5640ab85bb048a) (w 0xd8c352878f1046 0x121c244884d102e 0x4643fc877f0f06 0x218c4b984a90eff)) (q (w 0x8ec0e589af0d86 0x156c11282270472 0x5a416f82ed05e6 0xfc45782ad119e) (w 0x3dc02481090096 0xa8414f8a2101aa 0x7d436a8b21130a 0x23ac4ad89bf0516)))))))) (q (q (q (q (q (q (q (w 0x27045ce89cb0dda 0x43c510478384c6 0x1e0e3c1878f932a 0x26bc0b486c30efd) (w 0x8e40e58973115e 0xa7c26680d501ee 0x2c842ad89850542 0x26fc14581f50daa)) (q (w 0x2e744e588eb12b6 0x89411382df04c6 0x233c4e082ed05e6 0x1dfe24b8b9f05ea) (w 0x1e3a3fcc79b08d1 0xc623bfc7830efe 0x7d43bf83d387a6 0x8040fe81ff04c6))) (q (q (w 0x118415f811703f6 0x7f65d089cc83f7 0x7f20e9c1d31559 0x7d423081fb07a6) (w 0x45e15f811704c6 0xab20fdc4a912e5 0x126c4ee41ff8092 0xf4e42688268403)) (q (w 0x2cd208bc2b9022d 0x118635d849d089a 0x11e23bfc6bf16d9 0x1aec5ba47838a46) (w 0x1b2c0748b348f1f 0x205e2d985e281d3 0x1212411c44d1689 0x2e4c588482786d2)))) (q (q (q (w 0x213636a82e50dda 0x24923c8c7c30f21 0x247a431c2b3057e 0x45c43187971636) (w 0xacc08b886307c6 0xf8e3688a52822f 0x2c42529c381166d 0x19b45614b118dda)) (q (w 0x172a58dc7350e66 0xc0c3994b218d5a 0x1c5259bcac3044a 0xa845be86b10c6a) (w 0x156c4ed4b3b8636 0x9c11c81d0968b 0x23e014808e96db 0x19d237fc63b0dfd))) (q (q (w 0xcb41c646758c6e 0xe261968388871b 0xe1a2dac3310b69 0xcac1af4387865a) (w 0xd6e195835a86bf 0xe2a1aec32b06b9 0x18d432b438b865a 0x29f631b8a7c8caf)) (q (w 0x190a322c62d0c89 0x6a40ee46438c5a 0xa260d5828883bb 0xdca1a2c3250689) (w 0xc9c1ba4373864e 0x6e60d381b886eb 0xd0a331c62f0cc5 0x18bc3304343864a))))) (q (q (q (q (w 0x6ee0d381ba8cc3 0x2e5a53cc06714f1 0x1b5c4e94b758be2 0x278e35f89e293a7) (w 0x2c4259ac6c51669 0x1b344254b118daa 0x2d1636a8b449097 0x2ae2188c4990621)) (q (w 0x6445a64ab98442 0x27e61e889f8969b 0x2ad24f8c6c313e1 0x141c5854ab58e86) (w 0x2261e380889617 0x19725b5c6d716d5 0x2c4fa465d8c5e 0x1fd636b87f493eb))) (q (q (w 0x23acc7590001 0x1d7c00d40018eae 0x3263ba80c88037 0x86a3abc79f0435) (w 0x1ea4128421b8f42 0x1d7e3d7828884a3 0xf02144c7ad0511 0x1f641e047758fae)) (q (w 0x1e863ee83c08f3f 0xf023d4c7df0781 0x1f8c20543c18fc2 0x139640084e48817) (w 0x1aaa3d6c8410d55 0x219412846ab9086 0x6e42d801a84a3 0x1e323d6c85b0f59)))) (q (q (q (w 0x1f0c3b9478d8f86 0x3263e180c88ee7 0x1dd23abc8530ead 0x215410d477590a6) (w 0xa2642a82888437 0x1dda3cfc8550f3d 0x21143ca4777908a 0x1ebe42287c88f2b)) (q (w 0x23afc8450ebd 0x20dc3d04001906e 0x1dc640587708f43 0x1d623e1c80b1011) (w 0x202c3d447599016 0x1e1e3df87868f53 0x3a3b7c7bf0edd 0xcbc00743cb8796))) (q (q (w 0xcae195800e865f 0x3a3dfc8db001d 0xc8c00747c992ae 0xcb6196800e8647) (w 0x3a198c331001d 0xf4400743c5878a 0x1f5e47b800e87a3 0x3a3ecc951001d)) (q (w 0x252400747dd928a 0x1f86496800e8fbf 0x3a3f1c95f001d 0x2534007480192c6) (w 0x202e4aa800e9013 0x3a41bc94f001d 0x21f400748419226 0x3e44e800e9087)))))) (q (q (q (q (q (w 0xf52006c00d07a9 0x2c1ea4007800e 0xf5639e8b108017 0x27e2188c7430621) (w 0x5dc55a4845878e 0x226002808890a7 0x27d242ac5f516d5 0x17c43fa485b8006)) (q (w 0x2c003832e8feb 0x116c4fb866b10cb 0x21f42b5886490fb 0x116c22c86350c9a) (w 0x2196291847913fa 0x11fc22d834f065d 0xee243ec52308f2 0x22762208619069a))) (q (q (w 0x1c005800d14bd 0x15ac00548db9382 0x8d40ea48f78ac2 0x7ac30a8a79042a) (w 0x71414782a29227 0x1afc35e897c925b 0x24541b4891e928b 0x183c332868a9293)) (q (w 0x11541b58752929b 0xa8a1b5c489090e 0x17ec460494f8386 0x1d044e749519192) (w 0x12744ee49558e8e 0xb5444b49578da2 0x1af44d842d185a2 0x10c42d2495f8d76)))) (q (q (q (w 0x24724fac56b12c7 0x24724fcc6bd0d82 0x29724fec9150bf6 0x85c10a82ad0602) (w 0x7a4332860f13e6 0x19940f485e494f3 0x2dba55ac61b0b66 0xc8418d826d04ee)) (q (w 0x2c46258898484ef 0x77c146802b053d 0x2cac12a822503bf 0x2cee59d83210636) (w 0x21642dd869f0e11 0x2a9a5b5c6c313ca 0x11a2553c451089e 0x37c2374b7d81be))) (q (q (w 0x35456c446f8a02 0x2794364846908ce 0x8dc52a4ad9944e 0x1b9252ac71b0e2e) (w 0x76c5544b93898a 0x1bcc39941d983b2 0xac11d81d0972f 0x1c5c358829f0542)) (q (w 0x77c1504b9d8e36 0xb7c18b41df851a 0x29ce2a18a72973f 0x163a5d1c0ed0fbd) (w 0xa340924ba58a8a 0x15cc22e8ab0824b 0x286c2c745738dea 0x2e9e08688ce9563))))) (q (q (q (q (w 0x163a5d4c4f508cd 0x2eb627a8bab8a86 0x2ebe17a82f711a5 0x11aa5d2c4f51749) (w 0x20345138a0313c2 0x236a5d8c58f101e 0x1bdc38b4bb38ae2 0x2ede17e8b96976b)) (q (w 0x2eaa000c0010ef1 0x14b4519477989f2 0x2ee606b87589757 0x1c005800d0fc1) (w 0x18419c83a29777 0x1c0058800977b 0xbf418e4bbf9392 0x2f0e17387269783))) (q (q (w 0x20025e2c10d1175 0x280c3bd4bc7821e 0x21b43c881569793 0x2f3627f85949797) (w 0x11e25e7c7b905b9 0x43c5aa4bd18986 0x90c123872496ab 0xca41928466848f)) (q (w 0x2f5632c868e97a7 0x19125ebc64f05e1 0x2f663168775105a 0x1f9621587750fc9) (w 0x1f1a5edc37d0929 0xc9400c83430eb6 0x1f1e1848b968687 0x1d7e161875f0f45)))) (q (q (q (w 0x1e8e08781070fc5 0x1d8631f833f0ec1 0x1752000c00101d5 0x1a425eec403080e) (w 0x16c42dc4bdf8cca 0xefc1de842a97c3 0x36406b8512877b 0x1f6c3d08753100a)) (q (w 0xefe22b8bd081af 0x10ae319862f0e45 0x5621a1c4650685 0x16e2121c243048a) (w 0x199439a424587ca 0x119622b847c87cb 0xe82289c6cf1729 0xffc3914b9580c2))) (q (q (w 0x1c2a5e8c54d0b26 0xcaa114c6410452 0x10a41d14be3805e 0x2f9e332873697cb) (w 0x11f25f4c0f90fc5 0x2eea5f5c45701ee 0x1d144a04bbb927a 0x18c42dc4bed8e96)) (q (w 0xfbc29d4bef8c5a 0x19ac5524bf188f6 0x2fd63278a3497e7 0x2f25fbc1df0449) (w 0x2b4a5fcc0a3086a 0xe0c20d4ad38cb2 0x15e405184350cce 0x2fee006832c8af3))))))) (q (q (q (q (q (q (w 0x277e1ec83dd13bd 0x20be3d4882f0c85 0xeda41dc83b0cc1 0x7bc2f24bfd883a) (w 0x9e458d4bff8cd2 0x2022600c2f71742 0x264c00680070016 0x301617983189807)) (q (w 0xe8a603c2f50631 0x30262c98aa19542 0x1bcc5fa8a6b0e65 0x1cac34d87289817) (w 0x1cae1788b1a8e53 0x9e413782f10c09 0x303619e839e8c0b 0x16e2607c0f714b1))) (q (q (w 0x18fc1ec8709167a 0x115c5ed43d98d86 0x96c1124b3d8986 0x1ab437b85e70bc6) (w 0x96e38d87170c9e 0x236a5edc2df0631 0xd72608c42f0872 0x304e23c847b07de)) (q (w 0x1c5260ac00501e2 0x15444e74c178dee 0x2d2c0e84c1991a2 0x193c38a4c1b8fe2) (w 0x1bb45554c1d844a 0x30862a8873b183f 0x2f8a611c48f0dc9 0x1c1ae4c258016)))) (q (q (q (w 0x1cbc35685e4984f 0x178a614c60b0cca 0x1784615c72f0d5a 0x17863058c290cca) (w 0x30a62a685430f51 0x30b62a685430fb5 0x30be28080df1761 0x2efa227c44f1751)) (q (w 0x11e25d4c9c9001a 0x163a5dfc457098a 0x13fc5d84c3189fe 0x30d6283858e9867) (w 0x30de13c826f0449 0x3f261ccbf505e1 0x30dc18c4c3b8286 0x2a86550858a987b))) (q (q (w 0x30fe07b80f9001d 0x2fea620c2830641 0x51a5fdc37706fe 0x2f2621c2a516da) (w 0x3c41964c4584e2 0x312622b8a06988f 0xed2625c34b0771 0x30fa52dca5b06be)) (q (w 0x18e42da4c3f81e2 0xedc01183ae8b6b 0x31361af83ae876f 0x11aa627c0f108f5) (w 0x314e2c78c519452 0x163a62aca030e49 0x19645c74c57902a 0x163c50d872298b3))))) (q (q (q (q (w 0x316e37687229437 0x1cc262ec66b1581 0x14b44ff4c5f8cda 0x188c54c4c618c9a) (w 0x1c5411d87f09533 0x442631c6f31836 0x30f20e9c1d301e2 0x188c26a4c6583be)) (q (w 0x2f9602e8be498cf 0x16e2634c0df1669 0x31ae36183370c7e 0x31b625e84bb12e5) (w 0x164a637c3f106b9 0xf41b94bdd97ba 0xffc1fd85d486e7 0x2f25eecbdd18e3))) (q (q (w 0xab2639c0bf003a 0x15c424a4c7583c2 0x6e611781b898ef 0x11a263cc1c30431) (w 0x208a1a0c34101c6 0x124c1c34c7b8d7e 0x4c263ec04b0826 0xb1c37f4c7f81a2)) (q (w 0x320630b8900858f 0x14e629e83c70a71 0x23e229ec815109d 0x320e24383691532) (w 0x32160c284290b25 0x2f405f801d0121 0x2f62578aee8123 0x29c2577c4130719)))) (q (q (q (w 0x1c5a538c49d089a 0x17d436f4c878b2e 0x322e32387129913 0x240a646c2f70635) (w 0x12cc36f4c8f8c16 0x324e33286049923 0x2c3a64ac339073d 0x109432e40418082)) (q (w 0x325e2d98040961f 0x279c64cc369090d 0x16464f685909937 0x12224f6c6a10911) (w 0x327e2c78c9d9432 0x2bfa650c62311f1 0x279c2444ca38852 0xc6433d8a34994b))) (q (q (w 0x1bb45854ca795f6 0x193c38d4b0b8aa2 0x32ae29e86de9953 0x3192656c6d5193d) (w 0x242c61c8a350c8e 0x1cfc3a28caf921a 0x32c648386e51212 0x1b7a659ccab0179)) (q (w 0x216453787090d36 0x240a65ac80f1022 0x327a65bc8f90bea 0x23ca65ccaab0d42) (w 0x1d2c39f8745195e 0x1f141a24caf920e 0x14fc39943458e9e 0x1b7c29e858a8f8b)))))) (q (q (q (q (q (w 0xab265dc6d10a96 0x1aec42a4cbd93e6 0x192c0e585c6997f 0x21dc0ba88b69983) (w 0x241c18d8b2705fa 0x279c1004b2782ce 0x190c1dd86608403 0x11b414d85bc8777)) (q (w 0xa6e3648a2713ca 0x2844564c6c91591 0x16cc2e34cc393a6 0x331e36a89da998b) (w 0x141c47d8a691129 0x61c252858f09fe 0x203c15888f10516 0x30c62588c309993))) (q (q (w 0x125c25d8ca10dcd 0x333615e89091997 0x3dc5df8cc911f9 0x163c2798507112a) (w 0x203c61888fb199a 0x242415888f1030e 0x97c5c54bbf857a 0x141c60788949717)) (q (w 0x23c2664c2b111e2 0x29644784ccd981e 0x3e43eb4ccf8562 0x334e1508cd18196) (w 0xac466ac8f10516 0x2c405b887699af 0x1dc189811904c6 0x206409f87c10f0a)))) (q (q (q (w 0xb7c150858f01aa 0x23f415681a3094a 0x1240228109007e 0x61c2c48cd7021e) (w 0xb546648bbf0f12 0xc3c1458a69112a 0x11aa03bc2b111e2 0x43c47e844d16a2)) (q (w 0x289c15888f10516 0x13fc36284b1177e 0x1f5a03bc07711f6 0x23c466780cb1696) (w 0x1de03b80b18562 0x27725dfc0ed0fad 0x7c450f4cc98dae 0x43c66488fc943f))) (q (q (w 0x279c0258a1f1206 0x2aa266bc58f101a 0x2ec422882e305c2 0x1b24113890d08d6) (w 0x240460d8c630682 0x163c4078a2719ae 0x61c48288f511aa 0x242c06a84b10062)) (q (w 0x2c415e890900ee 0x7fa554c2b111e2 0x185c53a41ff8516 0x164c394841d0cb2) (w 0x279c3f5880d10d6 0x243408788fd1992 0x72c50f8a6b1206 0x241c55484f3173a))))) (q (q (q (q (w 0x7fc16f804b030e 0xac447887f10962 0xaf448480771216 0x21da50fcccf0162) (w 0x329253ac429017e 0x164c429880d0d42 0x95453a4aa98daa 0x2c9454c8bf711f2)) (q (w 0x12943ce8aa9083a 0xfc47e88b70346 0x241c08780450212 0x2c40ff81870b12) (w 0x23ec53482bd1212 0x23c4187828b143e 0x242c507890d0562 0x11cc372407780ee))) (q (q (w 0x287c47d8ccf00ee 0x318a03bc2bd1212 0x1b8c486890b0c2e 0x242403b87430e92) (w 0x1de15882bd11e2 0x57c24781d309a9 0x2c945008c010c46 0x32c448481ff0dc6)) (q (w 0xbdc2c48907195e 0x2dcc02487d48163 0x1e761488c3c83a7 0x23cc17b890703a6) (w 0x1f563cb81d380ee 0x2c447882b71212 0x1a3a058c07711e6 0x2df250fc63d083a)))) (q (q (q (w 0x328c43b4a758672 0xda417b831b032e 0x1dc4798b270162 0x2df615b8ccc964f) (w 0x23f43718b27191d 0x22545be89091726 0x23e427f88fb0a0e 0x2df448486e509a2)) (q (w 0x13fc28388fb112a 0x2ec631186e2964f 0x23f40838ae50fad 0x23ec058877f17ef) (w 0xa2c5b9804916fa 0x1f5448482b711e2 0xc6261ec07711e6 0x30f42f789031926))) (q (q (w 0x241c3ea890905ee 0x31923eac07711e6 0x1dc47982f7120e 0x19940e94c3d8b6e) (w 0x1c3417b86eb0e62 0x216461e88f105b2 0x22540be858f101e 0x23cc3618b270faa)) (q (w 0x24020e9c0b100ee 0x22520e9c1d3164a 0x13fc28388fb16fa 0x12415b8cd48fab) (w 0x289c2308bf6964f 0x5f405e80df101e 0x2df615b88f10516 0x225452c8ae5177d))))))))) (q (q (q (q (q (q (q (q (w 0x12459388fb16fa 0xadc478828b16e6 0x1dc47981d31212 0x1b9448440b18162) (w 0x2c9e24b84bd03a7 0x329a5bec531141d 0x242c4838a3517ae 0x1dc4798b270162)) (q (w 0x32c02487d68163 0x2acc2c74b27855a 0x1c5427986eb1567 0x8940b9823b0e36) (w 0xbd417982ed116e 0x12f4593890705be 0x2c4486873f0d9a 0x1dc47987f114b2))) (q (q (w 0xadc478828b15ca 0x21ac0b98c56977f 0xb7c17a89db116e 0xc5c141887697af) (w 0x163c5fbc167030a 0x1f545eb886b102a 0x1b3439f8bbf1216 0x23cc058890d097a)) (q (w 0x2f5c5fb4c3d80ee 0x1cfc5df890b0faa 0x243448484bd0d9a 0x2fde03b88f30162) (w 0x108c32185ef0cc1 0x16dc0ef4423884e 0x3540a9813a884f 0x190c1f38a590166)))) (q (q (q (w 0x30dc43b8423084e 0xadc47889070506 0x17d41dd40b3849a 0x68422288f90bf6) (w 0x99c05983170d1a 0xb742f681510266 0x1ee441686df05d6 0x29bc3d587bb1066)) (q (w 0x86c3ab878d0ee6 0x8c416088191022 0x27bc555858f0c7a 0x1c8c126865917ee) (w 0x1f545eb8c3d13b6 0x2efc48586ed0d76 0x23cc2c4890511aa 0x1b3425e82b700ee))) (q (q (w 0x2424058890d0e7e 0x4ee02e81188167 0x99e2268c8311f5 0x2cc13389d31941) (w 0x39463288f084cf 0xce44f0846905be 0x132c47d88f91592 0x241c13388fd1726)) (q (w 0x24340598b251202 0x323c03b88f30162 0x279c50186e50dc6 0x163c407880d144e) (w 0xbcc11242dd8166 0x193c37b83bb8632 0x108e38d87170d0a 0x13cc48384ff1216))))) (q (q (q (q (w 0x1c6a213c07711e6 0x190e17682f314a2 0x2f62133c9e704cd 0x1dce2de8685845e) (w 0x13cc211c9070845 0x1dc47982dd0f57 0x21dc4068c848f73 0x241c500819704ce)) (q (w 0x182c481807711e6 0x242c28388950166 0x23ec5c988fd0f72 0x99e16e80b3084e) (w 0x99e13386e30165 0xb762438a230ba9 0x99c47c8bb10165 0x109e3ca87da84cf))) (q (q (w 0x1c4a3cac7eb090d 0x1eac47947b98d62 0x1cec48586e300ee 0x1eae058890d0166) (w 0x75c2438a230bb1 0x108c47947d5855a 0x1cec48586e300ee 0x2cc058890d04ce)) (q (w 0x1e563ca882a8847 0x1e761b4879d0fa9 0x163408e811f161d 0x20a440681570baa) (w 0x1ffc3fd89e70f22 0x89445b822712b2 0xb7c17682f305ea 0x23d446a89070f3a)))) (q (q (q (w 0x16c42f6807711e6 0x1eac3698b251202 0x182c48188fd06d2 0x108c298889511f2) (w 0x1624371862309aa 0x1cec48580b30dca 0x108e058890d04ce 0x9740e88b770175)) (q (w 0x65c1e185368f3b 0x10a434788770cea 0x23c23eac589083a 0x289c56c846901ca) (w 0x1bd43ea858d101e 0x190c112864f0e2a 0x17b4176831505e6 0x23ec19c87ab0c16))) (q (q (w 0x188c47c84231726 0x2cc59289010dc6 0x99c39d890b1402 0x1dc47980b1121a) (w 0x4541d140b1920e 0x204451387d108d2 0xc6208ac58d101e 0x10a443b86438506)) (q (w 0x23ec19c80b1022a 0x23e43d584231726 0x2c942f686231202 0x99c03b88f30dc6) (w 0x188c37040b18166 0x2ce66580b2822b 0x208a133c45708ed 0x2d3443b44238daa)))))) (q (q (q (q (q (w 0x2c40b988b7030a 0x1dc47989070166 0x63417e831a80ef 0x7fc66984d48163) (w 0xa2c2c48309021a 0x23c437186230dca 0x23cc15e89090562 0x16f40d787f08167)) (q (w 0x35423487ef1042 0x13fc19c82a10f57 0x152c47e8b9311f6 0x1b0c47c80b3116e) (w 0x17b431184970b62 0x1b9448589031202 0x302c2f08b250dc6 0xa2c03b853f120e))) (q (q (w 0xaf448482b111e2 0x2e2c56140b391e6 0x178653587350e66 0x22da3e8c33914c9) (w 0x24345818551021a 0x2ce03b80b30fab 0xa2c5728b2714b1 0x2cc60087d490ef)) (q (w 0x21da03bc0770a7e 0x156c41140b385ee 0x23fc0cd8b2291eb 0x29641458ae500ee) (w 0xc6c3c5832094a3 0x29463f8890714a2 0x1fc2532c25303e5 0xc6c190878b8f16)))) (q (q (q (w 0x148c38d4b03920e 0x2c9e2208692961f 0x2efe2f685fb11f2 0x115c5ebc04b0929) (w 0x14fc2ad88fd0982 0x23f25fbc07711fe 0x2fdc3c784ab021e 0x2424587890b177e)) (q (w 0x72c11d8901049e 0xbcc1768cd1044a 0xb7c18a87f114b2 0x2944059890d120e) (w 0x23fc5818195116e 0x55a059c87700ee 0xadc0e94877826e 0x122a0e9c0b311e2))) (q (q (w 0x1b5c1b4829b0fee 0x240448183390b62 0x125c2f686170c16 0x23f422684d311f2) (w 0x23fc12788fb0992 0x23c415b890900ee 0xadc48486e30166 0x11b2059c0b311e2)) (q (w 0x74a14dc44d0c22 0x67413b40b38166 0x2ab40d787f483a7 0x1b2419c829b01aa) (w 0x32041b486d7089a 0x93c47d84d311f2 0x2ca447e86e5092e 0x23c4371807711fe))))) (q (q (q (q (w 0x23cc15e89090562 0x1e5c48140778166 0x23cc15e890900ee 0x12d453a40778166) (w 0x2e2213bc50d0167 0xce4234429b81e6 0x58c0a444c9895a 0x114c64f416382be)) (q (w 0x294627b85410c23 0x29d626384410b55 0x2ab618c8c0516dd 0x11e2581c5b30d71) (w 0x11a25b7c477005a 0x163a5dfc0df0a02 0x15243a185010302 0x19b439a4bf78932))) (q (q (w 0x110426385a4987b 0x3d41a7847e98af 0x320622385a898cb 0xa9a641c3790bc5) (w 0x15ac39a4c8f838a 0x8ec0e74ca18cd6 0x32be1a6847a9947 0x32c6335857d0e69)) (q (w 0x28d2626c3b71899 0x10cc2d54cc98caa 0x2efe2588bbe9997 0x333623c83ef08f5) (w 0x1cd25f8cbf108f1 0x19642ea4ccf8cd6 0xb24162873299a3 0xb260c985aa858b)))) (q (q (q (w 0xd72669c43b0b59 0x2eaa66ac6470c9a 0xee25d5c4570986 0x5cc2c74cd7885e) (w 0xe140f5816a99b3 0x336e2b38a7482d7 0x11e266ec27f0d25 0x191c60b4cdf88b6)) (q (w 0x33862d985c8982f 0x338e2b086f909e1 0xfb423b86af0e25 0x18943744ce587d2) (w 0xb262b782c899cf 0x1b92674c45d17ad 0x1bcc5bd44cb8996 0x33b6217869099d7))) (q (q (w 0x1a4c677c4110d15 0x18641a683ae99e3 0x1732679c377085e 0x19bc3454cf5835e) (w 0x33e60fa862a99ef 0x125267dc54b0b1d 0xd341334cfd8712 0x33fe35985c484cf)) (q (w 0x1acc2e48ca30b89 0x34060f482149947 0x1732648c6bf1921 0x92c3314d038c96) (w 0xa5e14b87ac8cc7 0x27fa682c52308ed 0x15ac5f949ff8a46 0x176e0eb85da9a0f))))))) (q (q (q (q (q (q (w 0x852684c64b0b8d 0x3172685c61500da 0x1f7a62ec3c30862 0x260c0058007001a) (w 0x2b0c18181249a1b 0x9ec1388225024b 0x14a404381489a1f 0x28e61348a388293)) (q (w 0x34460f2826b042d 0xee420a80430719 0x11d41af4d13875e 0x7e41cf435f805a) (w 0x27ba0fccb7506d2 0x1b1439d84ff0dda 0x176412581dc88eb 0x16cc5164d158baa))) (q (q (w 0xa2c07b82a29a2f 0x13fc3768a1a9a33 0x34765358afa9a37 0x347e3a584a30b1d) (w 0x76013801d041d 0x9e015801f041d 0x2a4a63bc45d18ed 0x164a549c6ed05b2)) (q (w 0x345a690c42902ea 0x1ab438a4d178c12 0x34963f589dc9a47 0x126436a85490d56) (w 0x6ae0d681ab089a 0x2dd23fac44d0fe9 0xeea3cac3690f2a 0x2e7410686f70476)))) (q (q (q (w 0x1b9423987170e36 0x23a452c86e30fe2 0x141c16a8aaa8777 0x34a60f482ac9a4f) (w 0x34ae2f48361090d 0x2d2c15080cb0f7d 0x34be14581ff1a5b 0x275a698c4970dc9)) (q (w 0x12a43ca4d33804e 0x156c47288dd11ce 0x238430f86290c26 0x6a401f810f042e) (w 0x23743ca88e68c3f 0x1b8c0d486290c26 0x23946988d358ab6 0x41c065892d11c2))) (q (q (w 0x24b6699861f0f7e 0x24b4698c2b911a9 0xc1c46c88b511de 0xbcc182825904aa) (w 0x83424b86e684ab 0xc340ef861f1a6a 0xaac472829f061e 0x43c4708109116a)) (q (w 0xa2c15080cb0f7e 0x95638e82551696 0x3f430f81431739 0x23641dd878b0642) (w 0x42445a82ab04aa 0xa2c15080cb0f7e 0x318a12ac8e91696 0x23a414f8a6b037a))))) (q (q (q (q (w 0x95447742598516 0x9566978b2504b2 0x834535861f11dd 0x1240ff88e9037a) (w 0x1b8a12cc109116a 0xeee698830d8c4a 0x187e14580491a59 0x21ac44988151869)) (q (w 0x1cec46f8cc701ee 0x1bb425281730356 0x93c58b41ab8ab6 0x1b0c47081ab11c6) (w 0x72c3df88e5021e 0x2d2c150829f0196 0xbb447788b5044a 0x2dcc16f82f305ea))) (q (q (w 0x23a40fa861f055a 0x236412a88ed0516 0x1e2c10b41ab8776 0x7fc01f804904b2) (w 0xa8414f80cb0f7e 0x95614588e91696 0x235212cc2f318e9 0xeec46c81ab04aa)) (q (w 0x1b5c1b485d88357 0x23520d4c1ad0352 0xafc46a4255822e 0x41c08787be8777) (w 0x224e07c894e8c3f 0x236230fc8e10c3e 0x130c62448b5857a 0x23b619c85bc91c3)))) (q (q (q (w 0x2ab20d3c1ad034e 0x23a43f881bd041a 0x6a430f88de835b 0x211c4f28825034e) (w 0x12e436786df1092 0x239446e88e70d7a 0xa2c30d86270c1e 0x6b446c874b0bda)) (q (w 0x23ac1dd81ab11d6 0x6b412a41a78356 0x23ac45a81a711c6 0x7c10a41a78356) (w 0x1e2c45a41a98386 0x6a43df803f042e 0x6ac47588e90556 0x23620d4c0cb034e))) (q (q (w 0x7c10c82bd04fe 0xab402487bf0386 0x23ac14580cb0352 0x4420d3c1a70356) (w 0x29620d4c1e701a2 0x28c424441a7834e 0x23ac0d383ba835b 0x193451a41a78356)) (q (w 0x8360e58ae88357 0x95622b84c3195d 0xd6a1ddc66515f5 0x1524391461f87e2) (w 0x13fc55d47bf8dda 0x2b644248c90916b 0xd6a46cc3390bf6 0x23762e385c90c92)))))) (q (q (q (q (q (w 0xe1a46fc2f71509 0x2352471c5e5082a 0x69c46b82b3061a 0x23961a6847c91ab) (w 0x23aa471c8e31459 0x69c46b88d5056e 0x23560b98cfa834f 0x86246bc66b19d9)) (q (w 0x71c2e648e7837e 0x23ae26986e891d3 0x1c6a477c04b070d 0xbc1ad492d89e6) (w 0x193421d8692929f 0xd7e1f7835e9463 0x2272133c4c304cd 0x17bc289489d899a))) (q (q (w 0x2ab61f58ce48a27 0x52255dc60f1a21 0x130c67941498332 0x211628d8844962f) (w 0x8a243ec4cd10f9 0x1cec58542298d86 0x2f9625d8be49617 0x3172624c4bb1909)) (q (w 0x1b1c5494c5d879e 0x1efe39d87be9527 0x244a3fac49b0fe9 0x17fc5de49138006) (w 0x1d863628760977b 0x29c21ecc3db07b1 0x1aec65a4a718da2 0x31ee3688c7a98eb)))) (q (q (q (w 0x11ba426c73d1099 0x1b144ef446f82fa 0x6b636a81ac93bf 0x2aa2617c17d185d) (w 0x12cc46c4aa98a92 0x3fc002810091b3 0x16041e6858481ff 0x160615d80768203)) (q (w 0x2a4a2c2c45b1829 0x1b543df4a938e76 0x1fd636487f48f7f 0x2ef2489c0671225) (w 0x14243b04bbd896a 0x29c635f8a708ec3 0x11ba60ac49d18f5 0x14244ef446f8962))) (q (q (w 0x277e2588c2e8a13 0x32fa554c7431551 0xb452d4c2f8e8a 0x17f44d44a5b876a) (w 0x19c52f4c7b8bee 0x1cec6194c859212 0x32d60de87f09867 0x32fe00180091875)) (q (w 0x13f627a84fd0781 0x2ee60d380db1771 0x3092672c52b0295 0x3dc5b34c25801a) (w 0x2de465b4b678a62 0xaa43e289dc96f3 0x69c1a247c58d62 0x193c13d8692868b))))) (q (q (q (q (w 0x33b62958898996f 0x33ce37a851f0e2d 0x33ee0a5830d1739 0x1b2425687ab14b1) (w 0x24dc4978ab70b62 0x182c30b86231272 0x24d449886e30bda 0x33ec279852b0a62)) (q (w 0xf3408b85368f57 0x189447987ab0786 0x20840fc85bc99f7 0x1fa43f7882515ce) (w 0x16c424d844d1592 0x1fc3f64d118d92 0x48449a8aeb17ca 0x2eec3a7876f0a4e))) (q (q (w 0x191426f882d1062 0xdb40d981b117b2 0x16f42dc83dd07f6 0x2b9c4108bbd0eca) (w 0x12d405980df0fde 0x1c0449584f319f6 0x23cc2f687ab1132 0x24e42d8892f0c4a)) (q (w 0x1b243118ab70c16 0x69c30b89371262 0x6c653685b88243 0x16c405987ef1042) (w 0x45c49a476f8d92 0x2adc090876f0a02 0x17b43d588991262 0x182c49c862511e6)))) (q (q (q (w 0x188c4978617126e 0x1dbe1f8871a8243 0xa823d5c4731739 0xa2c3728b9d08e6) (w 0x1b8c30b86250242 0x1fb61f7894e8243 0xda425484550915 0x110426c48318dae)) (q (w 0xd7226cc5a70b52 0x170e666802f0b86 0x2f6636886d71371 0x16c467dc3690ba9) (w 0x266c39f89b29a5b 0x34c637986b89a5f 0x34ce22084cd0b49 0x165269ac5fd1219))) (q (q (w 0x157229ec6df0a7a 0x122a403c79f100e 0x311a69bc6d706d2 0xa2c4494c4781f2) (w 0x34ee214853c9a73 0x266269ec35d08f9 0x234a69fc5510a96 0x34fe69f88c50a92)) (q (w 0x2a426a0ca19090d 0x18dc5984a918946 0x8bc3224b318bd6 0x1a9434c85bd0b72) (w 0x162c50c89dc845f 0x16a2322c4ff0932 0x34126a1c43b0a52 0xdf45a74d058982)))))))) (q (q (q (q (q (q (q (w 0x1bbc2a98722969f 0x351e2ad81ac9a8b 0xdd22aac5550911 0x10cc00347cb8f96) (w 0x1acc23e4d49887a 0x164c1ed858e9a97 0x2d260d38b4887b7 0x25a59fc1a7167d)) (q (w 0x69c32e4097834e 0x7660d381d88cbb 0x2a9a3a7c1a70e9d 0x69c3ad4aa7834e) (w 0x1d4e0d387528eb7 0x1e923acc1a70eb1 0x69c3d347a5834e 0x1d5e0d387568f4f))) (q (q (w 0xdaa10dc1a70435 0x69c520436b834e 0x1d7e0d3875e9483 0x35a1a1c1a70685) (w 0x69c00040d7834e 0x69e273857e8003 0x1da6a6c62500ed 0x1e640ee42af855e)) (q (w 0x55a6a7c0390eb2 0x99452040c5818a 0x18242f242658fca 0x1a326a8c5b303d2) (w 0x1daa6a9c23b046a 0x1f42031c0630e9e 0x2c41b476b8b62 0x1f464d0800d000e)))) (q (q (q (w 0x355632684390d11 0x30d26abc75b0781 0x65c18e4c358302 0x1dbe1f7876e9ab3) (w 0x1c5438d86f50a6d 0x85c01082108a6f 0x357643180769ab7 0x357e25f84b51309)) (q (w 0x17a211ec23d029d 0x127c4ee4d6195a2 0x1dd4401850e9ac7 0x7ac1c285e68a1f) (w 0x200e535873683d7 0xec26b2c3351aad 0x3e423e4d67803e 0x1b542ad84889ad3))) (q (q (w 0x35b60f485ea9ad7 0xf242e2894f0b8d 0xe1a4a7c6390c6a 0x180c2f24d6f8086) (w 0x1f6c3d783749ae3 0x18d431d871486eb 0x35d63a28a709ae7 0x9fc6bbc2bf120d)) (q (w 0x35ee15b89229af3 0x248e60d82b31245 0x9fc48385b70442 0x1124267894e9afb) (w 0x1a2437485c50752 0x35f44d682830c2e 0xf2431b8d791382 0xea631c8635079e))))) (q (q (q (q (w 0x18ec35d87151389 0x7cc156494f8c6a 0x2d765ae82ac9af3 0x35e60ff828b1af1) (w 0x1ae24e2cd731389 0xa2c31c863b08ae 0x1f2e3ad87ca8c73 0x35ce37687390e11)) (q (w 0xd6a3d3c7a71075 0x45c03b483b805a 0xb4066832c9afb 0x341622b8d04819b) (w 0x35fe291845716dd 0x36061d482bd1279 0x8ae11582310b75 0x27026c1c24d1481))) (q (q (w 0x24f26c2cd810dc6 0x27021d4c3a90572 0xea44838d810c4a 0x17e468843a99b0a) (w 0x3606376870a9a23 0xea431a86370d15 0x361e4f38d369b0b 0x34546c4c7590f31)) (q (w 0x25761d4895c9b17 0xf4c4e986a519f5 0x15243df8869153a 0x248c48349d38da6) (w 0x361411086250c2e 0x241e2a4858a8443 0x248e2dc8ae10735 0x20f606a83331079)))) (q (q (q (w 0xc82023c0470711 0x141c4568ae1832e 0x11243a2895d0a7a 0xea41e783c91342) (w 0x25c425f841d129e 0x2bca1e4c2211382 0x27121e7c6370c76 0x183c6bb43c98792)) (q (w 0x18dc34582211382 0x35da31dc3a90c6a 0x18d431b868b0c4e 0xf2411089c10752) (w 0x2704366868b0bda 0x1a3c1e789c90442 0x24f41d486350c6e 0x26b430d8d7c8793))) (q (q (w 0x264c31c89830672 0x2b141d083a306d2 0x271439c86df109e 0x253c1e789c90d9a) (w 0x12fc20e868b0bda 0x222402e82211382 0x1a3c2208971088e 0x35ec1d486350c6e)) (q (w 0x24f431d89b70792 0x23621d4c2211382 0x152461743c989fe 0x16f40dc85b8879f) (w 0x153432d87228373 0x270415e83a88c6b 0x1841d142218442 0x18de2838af08753)))))) (q (q (q (q (q (w 0xb8617182e10f49 0x108a31cc0f51601 0x9342eb463b89e6 0x6bc10742498492) (w 0x186c0ea488983ae 0x236619c8a24915b 0x1f1a322c5490c89 0xdc4245493d8ade)) (q (w 0x914233494f8eb6 0x20142884245867e 0x110426b45118f42 0x32023d0c3b50766) (w 0x19945ac48058ade 0x25c6320870a92bb 0x2eea4c1c73918b5 0x3f24c9c5190a52))) (q (q (w 0x268652c87f10056 0x26b60cd852b09b1 0x231a4dbc2bf00ed 0x32324e0c18d0336) (w 0x300445949c58336 0x289622083ae9393 0x18643494af18c1a 0x7c42f34af38c8e)) (q (w 0x2d6639c877e9603 0x17aa5e1c6f11785 0x8845004c2f8cd2 0x35de17a831a9403) (w 0x25022e5c6550b95 0x1c9a6bdc7410e72 0x205a378c6f10582 0x34726c2c6030cca)))) (q (q (q (w 0x8845354d1d8442 0x191c30c85cc94d7 0x33b667689349b1b 0x21c63ad88710e99) (w 0x363e468852b1121 0x2e5a6c8ca591251 0x19946b84d9385ee 0xbdc3994d718b66)) (q (w 0x24a46c9890e9b2b 0x366635685c49b2f 0x366e2d986030b89 0x367648e891f1412) (w 0x892178c22105e1 0x88442d42258442 0xbbe11082ee90b7 0x2972560c2211581))) (q (q (w 0x88459b4a5d8442 0x29e61108a78966f 0x2cea003c221000d 0x88452a4b3b8442) (w 0x2e110800a94ab 0x23da006c2210019 0x88460548f78442 0x96e110825a9817)) (q (w 0x3072302c2210c09 0x8843954c1d8442 0x309e1108c268e57 0x30da5a6c2211699) (w 0x88461c4c378442 0x324e1108c929873 0x17825fdc22117f5 0x8840e945e18442))))) (q (q (q (q (w 0x1e2e110878a83a7 0x343a51cc2211471 0x8846a44d0f8442 0x30961108c249a93) (w 0x3582401c2211005 0x8845684d618442 0x243c5db89288443 0x7d44db4ad19172)) (q (w 0x35d627f8d74976f 0x24a26cfc0071081 0x1d5c5e74da19b2a 0x368e6cb8926979f) (w 0x2ea26d2c00d0fc5 0xf0221bc437085a 0x2f4c06c833f129e 0x11341a0846b08ce))) (q (q (w 0xd0624e86d10d7e 0x1afc36f8c0117d9 0x24e24a7c49d0da2 0x19946154da79802) (w 0xeba615cda70c1e 0xd846154da98c2a 0x289c4f383410916 0x11344a78849108e)) (q (w 0x151c29f849d0da2 0x26f24a7c9b70a82 0x7a451389e70682 0x1b7c1568849108e) (w 0x250c3a2828b05ea 0x12044a789cf1a7e 0x26dc24e86d10d7e 0xbe21a0c5410a8e)))) (q (q (q (w 0x201c201840716ca 0x11342338bd3067e 0x253e24e86d10d7e 0xcfc2dc863f0e99) (w 0x21bc2458327100e 0x1afc226855d0f86 0xcfe2d8849d0da2 0xcfc201840705f1)) (q (w 0x209441088490dbe 0x1fa43f78a2713ce 0x127436886bf129e 0xf965d783e4867f) (w 0x2c2414583090559 0xf966d383e51176 0xcfe29f833f176e 0x654203c27f0ea1))) (q (q (w 0xa2c52685e08abb 0x654542474d81aa 0x175c0eb8b728f87 0x201e5d787350cb2) (w 0xab439a81d718b1 0xa1440388bb0612 0x11ac3f48825107e 0x1b4435f844d0e9a)) (q (w 0x138c1f285b1093a 0xa1629f8bb7067e 0x250c19fc1951401 0x26dc14289a711a6) (w 0x32d42f042858682 0x46c06443418516 0x2a0c1f886568193 0x110431386930766))))))) (q (q (q (q (q (q (w 0x66c51e43e584fe 0x138e06a82a687e3 0x1a4410886590405 0x1a5449784410c4e) (w 0x1fa441286d10b62 0x113424e86bf08d6 0x279c24583611856 0x9d4271846b0fd2)) (q (w 0x1afc22685e1037a 0x24d4145849d0da2 0x152c4db853f1802 0xd842454203850a) (w 0x1fa44bb89e707ca 0x223c235804f00ba 0x59c0ce80df15ea 0x11341f88a011392))) (q (q (w 0x250c24e86d10d7e 0xa142a58203134e 0x80e4db85b70a7e 0x2b2c45c818d1509) (w 0xadc493428581ca 0x2ebc14284e39aea 0x138a142c203136e 0x80c142890f01ca)) (q (w 0x138e37d8a38850b 0xadc45c87c31235 0xa1410189b7175e 0x1d3615b890e850b) (w 0x246a3e1c2b71251 0x201e0728acb138a 0x2dcc48f81d7171d 0x1cd435886650cb2)))) (q (q (q (w 0x209415b82f71b2a 0x152c403846b0fd2 0x80c3a687c3050a 0x127436886bf089a) (w 0x284469b42038a7e 0x201e0e287f0850b 0x80c29f83411366 0x2c6cf483f936e)) (q (w 0x2e824a7c00d10df 0x70468449c984fe 0x27243e14a118c36 0x340a41fc9b7107e) (w 0x323a542c61b0382 0x1d345db88f301aa 0x2d96101883f126e 0x1a545e9cb27125d))) (q (q (w 0x178449c82750c96 0x24d430d828b156a 0x1afc3a68b651aea 0x25045db88f30a7e) (w 0x20fc4a18203126e 0x20fe5358b1a8407 0x2c6e101853f1b25 0x120469f827f180d)) (q (w 0x37c4d688b296cb 0x2ebc5a349ad88c6 0x10dc2d44b4791a6 0x10de295819b19e6) (w 0x10dc4d080c310e1 0xdc02a805d12ee 0x2d1c0b78af50916 0x1fa44f381d3111e))))) (q (q (q (q (w 0x269c4d6846b14e2 0x2c6c4b087c316ca 0x1b64226848108c6 0x14fc24e86d10d7e) (w 0xde4db82030e02 0x1d32061cc391495 0x2edc479853f0682 0x30f201bc0371286)) (q (w 0x71c10a42038616 0xab40ad81a8886f 0x56e11282910596 0x189c2f081bd1501) (w 0xde15e80368353 0x3692304c60919c1 0x144a438c0070016 0x21ca4d6c2f90cc6))) (q (q (w 0x191c2e648738306 0x16c42de4a718c36 0x2c6e3138b269503 0x2d1e1408627042d) (w 0x83a304c1c50c11 0xfc53581bd04ea 0x26da5b2c1e7055a 0x29aa5d7c53f0682)) (q (w 0x1f1c4934a4d949a 0x14fc2a584ff1172 0x243a615cbaf006e 0x13640cd8c3d857a) (w 0x14fc36c848108c6 0x225c615891b09e6 0x13665d780370a1a 0x2ebc26c82bd1b45)))) (q (q (q (w 0x89226cc2b70a7e 0x2b0a5d7c26b04ea 0x364c4794c2b84e6 0x66c5004c599216) (w 0xc1417f822499c3 0x33ce2d88d1485ff 0x2002681c2bd1285 0x140408488b30ffa)) (q (w 0x34261458ae51a7e 0x66c6bac0cb1341 0x364468489a7147a 0xadc4a184631252) (w 0x2edc48680370902 0x305201bc2bd09b2 0x292a26cca5901aa 0x27243a64d09949a))) (q (q (w 0x26dc60a80d514b2 0x347c3a58caa9b3f 0x1b4435f81671b3e 0x32344a04cab893a) (w 0x136446f874c9a3f 0x1dfa26cccab136e 0x296226cc4d90e96 0x79c0888cab8196)) (q (w 0x22c4145818d16e6 0x26dc2408a0f1282 0x367e28084ff09e6 0x26dc6cf89c9121d) (w 0x283c68f4d9f89b2 0x13646cf84ff09e6 0x56a26cc037057a 0xbdc18c826904e6)))))) (q (q (q (q (q (w 0x136615b84d882b7 0x2e5c57d84190afd 0x347e28f8bba95f7 0x2eea6cfc64d0e29) (w 0x243a6d2c5750afa 0x272444c4da7938a 0x342449a4dab81be 0x29646d34d099236)) (q (w 0x36ac684c0d51a12 0xdc60a89b709b2 0x369e6d3891a9b57 0x28f40ad84e30631) (w 0x19c3d044e385ee 0x296407687e10096 0x201c4ec8b630c4e 0x3424236833309c6))) (q (q (w 0x1b64226848108c6 0x369c4db849d0d7e 0x56c615831889c7 0xbdc5b981e111be) (w 0x283c4a04c2b8516 0x13cc61588990a1a 0x1bcc0ad88de9a13 0x225c23089271b4f)) (q (w 0x138c684890f1596 0x12044ee87f7144e 0x36ac4db849d0da2 0xde15e84d9006e) (w 0x1a4226cc2931081 0xda271c4410c4e 0xa1c0644037856e 0x199413a868a8193)))) (q (q (q (w 0xbb411242878c1e 0x36ae18c8c051a13 0x36be65a8dad84fe 0xdc3e18bb7121a) (w 0x118606f84608f87 0xde01b87c31285 0xda3e1c5011165 0x15243bf4037857a)) (q (w 0x16ea6d8c0370e7e 0x29626d9c1af0c7a 0x1ad41564db581aa 0x36e606588409b6f) (w 0x9fc3138d1309c5 0x36f62318d749b77 0x156c52c8a011382 0x1f824e0cdb1006e))) (q (q (w 0x275e4eb81090206 0x4246dfc0cb0fc1 0x22ec4eb828b15ca 0xdc2ad89b71382) (w 0x275e2ae88b89383 0x26dc4e0891b121e 0x270601b855b1b62 0x2a3a5accb59006d)) (q (w 0x7a453e4dc180ce 0x2a3c1f28a7d83c2 0x4621f2c27f09c6 0xf926e1c04f02ce) (w 0x1744ba8627147e 0x67408c888d009e 0x269413f8a0102ce 0x89451c8c0487cb))))) (q (q (q (q (w 0x223665a87170dee 0x1ffc279878507ca 0x1b4435f89dd0846 0x26dc01b871d093a) (w 0x27046da8b591b62 0xa2c5728dbe87cb 0x36fe1658224947f 0x19c3138baf042d)) (q (w 0x28fc5b186f703ce 0x289c52c88070e2e 0x277421187f709e6 0xf946da8b591282) (w 0x127436886bf089a 0xf964e089b7006e 0x28fe48783f11595 0x138c5478a7d0f41))) (q (q (w 0x17419989150c4e 0x9fc08c846d009e 0x1ffc3fb8785144e 0x21e444b817913ba) (w 0x243c51f81d307e2 0x36c44e083e51236 0x1b64226848108c6 0x1c7424e86d10d7e)) (q (w 0x89201bc9b7006e 0x42442043e58dee 0x27060f38a8e8f43 0x85a4eec2f31a11) (w 0x3592456c20f115a 0x42441b433b8676 0x38c3ad4a3f8206 0xaf401b4a7d81b2)))) (q (q (q (w 0x19861268660806f 0x912189c22b0625 0x9164f28a270b62 0x29c25acc4310b51) (w 0xadc01b4d09838e 0x35963238d98806f 0x8426cccc8b0c36 0x164a6d8cd5b03aa)) (q (w 0x10bc33a4dc5883a 0x37266d7893a9b8f 0xaf449d4dcb8e82 0x156c4cf88cd0aba) (w 0x211c50187230a92 0x127436886bf0dbe 0x2edc482862f0c66 0x2edc4828dcb006e))) (q (q (w 0x26d2319c0371242 0x18bc0eb81e90bae 0xd044e346318c62 0x18cc5db89050a7e) (w 0x270a1a0c0371242 0x24ec535874717ea 0x267e1458b73055a 0x18c441587eb12ad)) (q (w 0x1b441a0877f133e 0x271c4908bb7120a 0xde15b80370c66 0x3a428682d91489) (w 0x4240818a5e8683 0x34dc5118b748c63 0x1dfe18689248c67 0x35452c8905806e)))))))))) (q (q (q (q (w 0x23ae31488ea933f 0x179a4e1c7971379 0x34fc4d349c78096 0x18a631486e29447) (w 0x3a522c0df1165 0x1b546924dcb8206 0x37363cb891e9a4b 0x9345e7c231179d)) (q (w 0x374631888ce9b9f 0xf842884dd38ab6 0x11b4394840909c2 0x289c435815902ae) (w 0x2e6c17281710f22 0x233c3ff87f70fd6 0x113431888231ac6 0x16246e986d512b6))) (q (q (w 0x2dc2270c133006e 0x107408c846d072e 0x1fdc5548785144e 0x12c6b188cf0ffe) (w 0x1b542268631007e 0x268c26b81870a92 0x3b40798a5f09c2 0x267c240846314b2)) (q (w 0x14046284397806e 0x18c2270c44d17ee 0x2aa6145851195ca 0xcc6ab4b71806e) (w 0x1ca4009811b0812 0x4640ab815908da 0x1e143c88a2710d6 0x13ec3ff87f70fd6)))) (q (q (w 0xb944118d630a16 0x5ec5b888cf0ab6 0x113436a8397115e 0x4e01b895b133e) (w 0x3b40798b6514bd 0x2734145803394b2 0x4e01b8013072f 0x4c5b2cdbd14b1)) (q (w 0x28fc20e86448027 0x1dac3ee88eb0766 0x7a410482071016 0x2f8c19687d9055a) (w 0x1b54226810905fe 0x207835e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,2765538797133985875617721263678510206496022580),(13,126033025614159698469126149),(14,792726454290980997),(19,792726454291046533),(25,77078171400742570256736376),(27,66527433515093),(32,1044962122310688903),(35,1035941177416278159),(47,812120101089506725772176728081),(49,178283314408939000453610389508),(59,1376296),(68,66498484023084433015996549),(69,8301958166211403686042),(71,108313439240333),(72,515044718053547161499015979150),(75,4683326650489069047411050351887272877389676561),(88,140200685854877),(89,12544240884268099248157),(94,871548477747684348346891501597),(97,140204712665257),(98,86441664369572614550757395),(100,130869245478019521155596307),(102,896324638145159302),(107,20605184100368234123130393486312914948),(116,102763306749625409194074141),(127,116560313417877),(128,1144037465621446814),(138,136903627808969),(139,1843241),(144,1139547607808778304),(146,77075920897963378869526685),(151,995397782700515474),(157,10330573038178879569937),(164,8301958157414907936913),(165,16980418780),(173,9408965495159411515553),(177,8228238736214193242252),(181,1040457422433755271),(211,8265145769249180598430),(212,77077212260124379778982024),(213,17114833101),(214,945889557894546081319138033751),(216,881489780646371248193837744196),(220,59156568563266547544185103954687098884),(221,10773348923201055662084),(233,15101075601),(236,2150190453584585897409895756611588),(238,1324083581899038726),(239,125356876406952),(245,8560329705974398263431),(252,487338849888236706186831970438570788069413),(253,1117002666804453463),(254,1116998822272155768),(255,12752167047),(256,15237542081323005026377),(257,140202632143007),(259,839222142714478326952050000774939218095314400140644707349608539004948),(262,9335097462319832539309),(269,1769972931565568044),(272,1040433780048076967),(274,12483674284),(276,114852675792889671651303469),(277,107598678058756990325727277),(279,901327947572963502295234478148),(286,8744747577974843482260),(289,10551960975468025610271),(290,8458052038247732569181269674049613),(291,115457138711704186634248239),(292,108203214755541699262930991),(295,16711950549),(296,124825649438156246720233486),(298,1031442526463664276),(300,106114818891945),(301,1139538264577507526),(306,144294679032498808326202026140991415001134),(307,1031445275377049801),(315,12544348975606958465053),(322,12581143377415884128329),(323,1148547662855119017),(324,1769946542883889170),(331,8458066897759923964227587458506773),(333,1031423832416821381),(343,11274821685),(354,140202632241307),(355,1144052860663316671),(356,9408852906269245431953),(360,810733703222796349),(366,2393596711475411674350242604179526),(368,14905541226988472623148),(375,106115691282591),(376,140200686117036),(380,108203214782563847118823494),(383,12819202207),(390,2039977),(392,38388006895679902000398401),(393,3969968228038110670021325696417984933622292512),(401,80273342496835),(405,108311694327940),(406,109411205955716),(407,116008275722372),(408,124804368744580),(413,2150158272886700121074969509773318),(415,15101075615),(416,2535603292888878097688151082835997),(417,28110329535436439895031814),(418,247610980104290664207699984388),(429,954875284611965060),(430,1026932878649892996),(431,125359158239381),(437,8052963399303364421297108674953220),(441,12027664488512367419431),(442,2150187984958800258232302042628102),(451,963883583378350214),(452,1035941177416278150),(453,1035945575462789254),(454,1035945575865442438),(459,9150400305011761332344),(468,99135754527527676485861417),(475,8560262142083443769477),(477,140204712976574),(478,1513259508011958288),(479,990910129817329812),(480,15053020595190753755202),(482,112709740839044),(484,3671433088694405910588113956806729),(485,113809252466820),(487,38388007003775089955758153),(488,120406322233476),(489,3449191),(490,14093884498192089227295),(492,316950433490394291414177030221),(493,106390194929471083827011616),(497,139654620700759),(498,139105066664108),(504,123708011520157),(505,1540284404713701407),(515,106114214789279),(517,130568047225458517709733902),(529,314471832295657679477908611092),(531,10810269458237556883522),(533,14093889002893308944478),(539,8560320667435773526149),(551,102762974748767778006278212),(560,12544348986602209058845),(562,990910129817288852),(564,12544200349672429617172),(567,38689906309189132674957341),(570,314474552895283167754157989920),(579,1540282755513507910),(582,9408812373322977894598),(612,102762421346446116274118676),(613,16711868617),(620,810746348211044404),(624,2576153251072574496536709065580564),(625,1071980419862626473),(626,126941712488478997090025498),(638,123314344747336099095494722),(644,940937193274485733610467500109),(647,2150173130585465956269840052797468),(648,1116992225336877176),(649,13208413748962578186278),(667,9335115473968623616156),(668,1135030266232471708),(670,21270102396309607776060446783033704480),(682,103367511418528140333039647),(686,123708011520159),(692,8302007728900270194847),(697,1139531116677685405),(700,1040449725315408017),(704,11275280449),(706,8412688192242479177875),(712,115154907121677145612091424),(730,15436906723),(737,576945348160505239364827390100),(741,9335083949869669654692),(749,108205022599515166208704582),(751,123708011577501),(752,140202632167596),(770,140203706032305),(772,1040457421158785193),(776,2596440612436604691931938643697696),(783,1067469673342738564),(788,16711753897),(792,136350113235064),(793,31133566493744192046047270),(794,945824880326280696911385862223),(795,106390195055573523063570461),(796,8449599696438547423365),(797,547207885038978857831649419284),(801,12953567377),(811,1135037413527748780),(814,314470321470415540720478142508),(816,1648378493358686271),(817,1648386740299874343),(826,1144045712428351662),(834,37480722203628425615786021),(842,35062649212482430412857364),(853,129359564235807841105625138),(880,136904768676053),(888,115457138711701986000478267),(894,1017933926738911410),(895,1144052860663316666),(916,14093889002892771967038),(917,140202632290476),(934,105565196853312),(935,1751936540138848260),(936,106114684551327),(937,1787965337157812228),(938,765085634516693075998571724820),(939,1751958533056086060),(940,1823994134176776196),(941,1842008532686258180),(942,9924825742699498405954),(943,32038858743756181790359570),(944,126035128849273411341033549),(945,12953444519),(946,99135643847059385736527913),(947,3547445),(948,1139534965237235890),(949,19275915564526236647572706930163220500),(950,257518127491198472072242298888),(951,16980222149),(952,3318031),(953,3969701444668460683721371039789678994821513282),(954,14352044320389790793794),(955,3252501),(956,871548477969045275582340005917),(959,98967388880948),(960,16711999704),(961,9335065929974743187604),(962,3547417),(963,3350811),(964,3416349),(965,106115691356337),(966,3547421),(967,38388007003775639510253630),(968,3547423),(970,31133566520766339901628454),(971,2040039),(973,1535775853592608776),(974,310372082434174708282176697775766365151372),(975,14499618272979467206722),(976,810735353900073012),(977,138552894587004),(978,1819512527466643500),(979,33551602663459632861003820),(980,14942340130748496445506),(981,76472970783321136131539093),(982,126035018231867610875183154),(983,3252551),(984,3416373),(985,8412616116498780954676),(986,940873120095352198416701169733),(987,62871263824369476659413128),(988,139104060407987),(991,14093884498193632993367),(992,3547457),(993,9371648620262064889941),(994,103372566222737596700352597),(995,140204712902815),(996,80273342496875),(997,252563344724350999821138575364),(1000,1008926177124515936),(1001,1116978477548609557),(1002,1144006670839177256),(1003,756685010740740136),(1004,1026900988382969956),(1005,14610298737421724516418),(1006,900800198816596040),(1007,954843394345042004),(1008,864771401797632064),(1009,1134987379439861884),(1010,262470492148165809933201719312),(1013,3514711),(1014,995412079304810661),(1016,1482916),(1018,3800484190580992712740),(1020,27808540860936797768810504),(1022,12147990675),(1024,1143994578694602878),(1025,1148555359906676908),(1026,9408852908465047462033),(1027,15369412777),(1028,963850593599782998),(1029,1035908187637710950),(1034,3514721),(1035,1071984270167023814),(1037,1044962122512515238),(1038,12147990661),(1039,3449189),(1040,3481957),(1041,292188911588520834529724375060),(1042,3383655),(1043,846786653983331405525146026057),(1044,3481959),(1047,269902968788186869195566759980),(1048,1540287703248609299),(1051,1008886589873487968),(1053,954875284611965077),(1054,972894623742074901),(1055,17114579116),(1056,810728206269186100),(1057,657604719426961424),(1058,1139531116745236680),(1061,38388007003775639376035900),(1062,314474552120375782775898505247),(1065,314473646569853334957396074527),(1066,38690090862208159234842697),(1068,3416445),(1069,4422080338314117699579800034803847),(1073,16644472873),(1074,9408979012007151444116),(1079,8043708269822869651508),(1080,1135026966690889852),(1081,702640711069343772),(1083,708130115659372115452030607389),(1086,9335065928324669931654),(1092,792726452276879397),(1094,1139531664957284521),(1097,959366238378991749),(1102,1031448024021803144),(1110,54408155911284314405404804),(1114,841837009926003066741935742996),(1119,711649014467035166),(1130,106390194929469984315465759),(1131,1148545462221480112),(1132,881448370657337257603008897060),(1133,1117012568181407864),(1134,70126147164364328548991108),(1135,140200685936800),(1136,968391031363379333),(1137,574474002033391393987513073798),(1138,8449599694789079015572),(1139,8560081978854747472005),(1140,8707908163811694420101),(1141,136904298799273),(1142,881448370657337264749968695332),(1143,117661570236615),(1146,2576158208575276859684587399536660),(1147,1148541615004549255),(1154,6641589032052908007476),(1155,871548477969045276132096270416),(1161,8523422693281852891271),(1169,19275996696640531701773554442528407620),(1174,16980475997),(1182,140204712927391),(1186,125358553636981),(1188,8486403092793753395252),(1190,1148547662855143593),(1191,981897982156111924),(1192,8412616104406569263134),(1194,1144052852475240513),(1195,1540297599323136085),(1196,12618144960200697258015),(1198,140203236532383),(1199,138553766912117),(1201,1013431976714764495),(1208,940873120095352198417305010221),(1217,115457101809208290205089886),(1225,8302030241949530955840),(1231,6235467919109535465493),(1232,116560380526738),(1238,60819442221795472743220150319228502086),(1243,1376377),(1248,905329639316062343),(1249,139654687866982),(1250,140202833617053),(1251,1044962122310926471),(1252,17114341545),(1256,954873080286290009),(1257,314474552969101674194794111049),(1258,99517413433477),(1259,8301904126864769056798),(1260,99517144998021),(1261,115457138711705835902058558),(1262,12953575596),(1263,316951037731911640797694902301),(1264,14093889002891698135102),(1265,1116990574055825493),(1266,3416421),(1267,3383639),(1268,1481735960357691462),(1269,255044061096568090692025655304),(1270,12618126954048994869335),(1271,21270183535851542844599138460688384032),(1272,2596457951153199336783898911285280),(1273,1071984270166614182),(1274,1148541614803321039),(1275,140203706269907),(1276,125356406153333),(1277,1544783052847349768),(1278,8412616116501197168692),(1279,1148557009039925461),(1280,1581216),(1281,3383679),(1282,314474553190408551085539557407),(1283,7969952822025367494789),(1284,1067452076055625780),(1285,8006751685094735937577),(1286,115759370139584047006679128),(1287,17114833116),(1288,125909249401001),(1289,9150310206077084893214),(1290,274854729019115366590001463342),(1291,1013431976714764489),(1292,2892119),(1293,21270224100671354684636769964616515616),(1294,103669669072943054303297556),(1295,130853695758417),(1296,136351589646456),(1297,9371954913419331616863),(1298,8560302678878136615108),(1299,3416405),(1300,2892117),(1301,21270041497080665636292930020198367264),(1302,1044962122311188649),(1303,3449173),(1304,1139538264174731440),(1305,8117540287063797637321),(1306,17114833132),(1307,16711876809),(1308,106115355779241),(1309,7969952819276588228756),(1310,12953395360),(1311,123155973701728),(1312,262470492037476332793191841836),(1313,118760678555720),(1314,1144000075715485717),(1315,14295670931),(1316,8560302678878136598664),(1317,12953567401),(1318,1148522920488018068),(1319,990910679707459732),(1320,316950433342788808128879845408),(1321,8523409190730717003911),(1322,139102986313902),(1323,9335025395928627650708),(1324,1482900),(1325,574473094970082794893888102536),(1326,105015844151461),(1327,1116972980930379896),(1328,16980222109),(1329,2924885),(1330,1035925232349929606),(1331,3514709),(1332,117110136520861),(1333,17114325164),(1334,16980344941),(1335,3449209),(1336,1139536612960837796),(1337,115457138711701986202050622),(1338,1013431976379097248),(1339,9335052421375286984858),(1340,140203236073608),(1341,139104999973021),(1342,1842018981268070406),(1343,1071984268623323333),(1344,107598678058758090038738980),(1345,8560158544446727987336),(1346,125907236135081),(1347,1139538263033618601),(1348,7748727258272121534195175791452222),(1349,12618117935304868028486),(1350,1044941227764793480),(1351,905329639316308104),(1352,2596448046424512667976128891904082),(1353,14020097521897922011165),(1354,7822320306140880773172),(1355,8560320698775009566884),(1356,16711852233),(1357,2535603289261842429467073706270749),(1358,3449175),(1359,3137879),(1360,21269757543346214512906990909785669640),(1361,21269757543346214365297005674597974024),(1362,140204713033950),(1363,262468981064678267941168398340),(1364,136351589851256),(1365,21270183535851542438757256940415844384),(1366,1139529467276435661),(1367,8560081976655388745861),(1368,115759370031484460199510048),(1369,21270224100671354205007912149505785888),(1370,140203236565161),(1371,8412616123095850721344),(1372,8781695134059420057773),(1373,127005338443912),(1374,130857454665901),(1375,103670111835338168452448288),(1376,9298230997419579539660),(1377,140204578291884),(1378,3514697),(1379,106114684543133),(1380,102762421323925919114084425),(1381,98966516178965),(1382,703177750965524787600768081940),(1383,6641476438213530296372),(1384,76472749255711228795715614),(1385,115461234177122225445879926),(1386,15369412781),(1387,21270183535851542254262790756862754836),(1388,1032496700494722392713417367620),(1389,75566055071195379098968221),(1390,9408830389920510238877),(1391,1139538264443338916),(1392,106114684526737),(1393,900805693085909013),(1394,12148162693),(1395,3481929),(1396,9335097462319832473764),(1397,105563586043937),(1398,14362591365),(1399,1035950524204638342),(1400,8523409190730717511876),(1401,1139536613766406320),(1402,287229897655069168270947024904),(1403,3449113),(1404,137451705688218),(1405,77078356061860084581908638),(1406,8560320698775009263749),(1407,316941969976567255590391824416),(1408,1044962122311188615),(1409,1126026915805282482),(1410,137454121795731),(1411,137454121820307),(1412,1040437078246555688),(1413,38388006895680449608409117),(1414,972895731307806868),(1415,139104060448981),(1416,1117009263874285657),(1417,103065612158155590640083004),(1418,130857454641328),(1419,1031442526463713481),(1420,16711950537),(1421,1062973220607885481),(1422,136904768757975),(1423,1013428677844263072),(1424,1130533264211607716),(1425,116558702747780),(1426,2040037),(1427,1062977070509400240),(1428,16711950551),(1429,139100369068205),(1430,1855564965998755848),(1431,106114818818207),(1432,77077544414117043620905126),(1433,12752167078),(1434,102763306749625409193877524),(1435,1148539962448511135),(1436,1121524414547656776),(1437,9335079428127093751968),(1438,1040453574143418569),(1439,2150128559605231334346751075393563),(1440,107901352330105554903859260),(1441,8302007728900404797638),(1442,115457138711705833821421599),(1443,905316444975276168),(1444,47522051017481406482645614444041871364),(1445,1482885),(1446,12953313425),(1447,8523409192380991725769),(1448,12148162581),(1449,10330573013988818427912),(1450,136353871331448),(1451,1148555359034204353),(1452,1013431976714690720),(1453,1950107019310694408),(1454,1035932379846656168),(1455,16845807764),(1456,102762421305909871135719444),(1457,6896583826352857004366684597256212),(1458,12147982421),(1459,139102516584605),(1460,841875697950393032850553847876),(1461,1032480683002407281767987511332),(1462,125355601207437),(1463,990910679573217413),(1465,140200686010534),(1466,13208332683068834390054),(1467,12147826821),(1468,1035937876733272169),(1469,16980590821),(1470,140204712829085),(1471,9408911461310067622054),(1472,15235195044),(1473,140204511650014),(1474,124806717800596),(1475,115457138711704184554004511),(1476,1031423832416747653),(1477,16040476847),(1478,140204712542383),(1479,108203214782563847118823462),(1480,1148555359436939483),(1481,16711868629),(1482,99135754527527676485877801),(1483,140204712902846),(1484,14130737436900499054674),(1485,38388006855147505152696351),(1486,1139536064815734952),(1487,106114684551231),(1488,17114341552),(1489,64079746868077093224218708),(1490,871548476862213607912533917727),(1491,136353871233054),(1492,1144034165945630846),(1493,1139528917520589001),(1494,871548477969045275582340440096),(1495,12483698857),(1496,2040009),(1497,77078171589914098054824056),(1498,16980345019),(1499,991273),(1500,1823994134915096582),(1501,981897982156210240),(1502,12101519022650443767849),(1503,1531277205324726301),(1504,1148524019664027807),(1505,115457138711701986000461855),(1506,118210385412126),(1507,1144032512651067518),(1508,3137817),(1509,14130629332913497563162),(1510,871548477895258297638033424416),(1511,269902967459890680502558244892),(1512,63477776523861256272513163484692340768),(1513,71335183659928803625992256),(1514,129756332163183),(1515,999917878962176135),(1516,136354877857879),(1517,12953452607),(1518,487342838059039030530517150028707184369696),(1519,1148545463832150192),(1520,107598678076773038438522948),(1521,108312969494662),(1522,12101532540045925842961),(1523,1148555359436914878),(1524,76170185763930494244798588),(1525,8117535783463230546077),(1526,1135012667871666273),(1527,13134604256868827963460),(1528,623989487689483388551901184148),(1529,140204712902863),(1530,17114833069),(1532,7637744768021773295756),(1533,8043748802220925706372),(1534,8560262138234951237713),(1535,127558852821167),(1536,17114579137),(1537,981902380337037398),(1538,12953452719),(1539,12953452703),(1540,21269757543346214365297005674463756296),(1541,17114833118),(1542,812120101569158100485777981445),(1543,14295670941),(1544,1117012568382709880),(1545,68916741670855888258367620),(1546,4464535454786058362900),(1547,16980418747),(1548,9372080983420290474079),(1549,125356473680040),(1550,139104999653550),(1551,21270224108098389977810386484313161760),(1552,2576175539736011340464119670374431),(1553,16711934167),(1554,981897982156251301),(1555,8412697195593711812805),(1556,122408425186410819356295234),(1557,1148535565677142185),(1558,119688342092277903713206338),(1559,1040455772025512102),(1560,106390195055573523063545888),(1561,21104030021517404974869058380454166548),(1562,871548477895258300936769511453),(1563,12953534641),(1564,140204712665279),(1565,8154415732221310812292),(1566,105565196853300),(1567,959366236432547868),(1568,12953321617),(1569,564555368375268550273622294676),(1570,7674633752568625479820),(1571,959376134184804486),(1572,12987084341976450539537),(1573,70125667467949770584162437),(1574,574473094970082798742581878982),(1575,7969952822025031950483),(1577,21270000932261458332952081026183856148),(1578,124826313813717562738720830),(1579,1013431976714756297),(1580,9408839369076446330920),(1581,115457138711705835902189662),(1582,9408974512256620175567),(1583,140204511314095),(1584,140204712829133),(1585,1148557008502694056),(1586,8117540287063193264261),(1587,9187528010580400718036),(1588,12544348968460132958237),(1589,107599010100150317097787465),(1590,136352864411737),(1591,1067478469435760772),(1592,108203214755541699263078479),(1593,7674638256168252850309),(1594,874024357973937155575280009304),(1595,1148538315999994054),(1596,8560104498502151766149),(1597,1035953266741813289),(1598,14966915271),(1599,119859250970779),(1600,1013431976714305681),(1601,8781695141208057831625),(1602,74960817064825511073480744),(1603,1139548159779528865),(1604,930969599633477189230060568649),(1605,139105000005852),(1606,17114341536),(1607,125906229469332),(1608,113643749955258445145481289),(1609,140203236270257),(1610,812120101569158107083049582600),(1611,1044962122512015495),(1612,12618036868861905264713),(1613,15237474527328661594185),(1614,13023932792477925957714),(1615,2596440612436604691930289309106208),(1616,140202833731774),(1617,70126147096801536703266948),(1618,15237542081323072151634),(1619,140204712665278),(1620,16980345005),(1621,1482899),(1622,2596462895357311828775237493342240),(1623,8449581680390569533588),(1624,140201625632927),(1625,174244678830568306901487189053811697385501),(1626,12148121769),(1627,1139538263033618577),(1628,174245343444566197243692767160099404218400),(1629,21270102391354220583183144566752149535),(1630,1071984270166704294),(1631,995412076687171719),(1632,1044961022799421613),(1633,17115859209289541455071325853751853129),(1634,1062977070912282788),(1635,115457138711705834291388478),(1636,140204712960173),(1637,8302034751047723122833),(1638,972894631594926228),(1639,140202632405182),(1640,108207678930658481849253958),(1641,1013430876934611104),(1642,1139541011276013700),(1643,8560262141533687939208),(1644,106390194929471084095537183),(1645,1148541614467653792),(1646,1062977069368484009),(1647,990910679572709523),(1648,15101075613),(1649,9408852908469007302810),(1650,139103590686877),(1651,16711876777),(1652,999919528296767623),(1653,17114833125),(1654,9335047902374241239068),(1655,1062977069435707568),(1656,129757943029936),(1657,7261830582517546880699940540317702),(1658,1062977070777794597),(1659,1062977069301235887),(1660,9150634525732254580777),(1661,886400735498763035597200875593),(1662,569519521424225367597751271558),(1663,1062977070777917636),(1664,1044962118485704840),(1665,139650862661753),(1666,1139534415213011140),(1667,140204712927439),(1668,1139536612960837765),(1669,8523301078498788278405),(1670,981901280825409620),(1671,9408654726441876037777),(1672,255046176864326375480163336233),(1673,591805464962424588981524570308),(1674,7261830582517546880698291272876038),(1675,127008962560169),(1676,117110136406173),(1677,21270224108098994920349051613742800928),(1678,140204713033900),(1679,76472712479359561232523328),(1680,871548476862227118710610714641),(1681,16980476131),(1682,15827878424078424137813),(1683,21270183535851542438757254739848855581),(1684,127006345150633),(1685,846822926517796851447824580695),(1686,886400735498763035597402202185),(1687,9371972933313453039716),(1688,1148557008368713906),(1689,1013431976714739913),(1690,9371702663459204046949),(1691,12618036865563303231561),(1692,117110136447109),(1693,174244678830568306901487180046611637338129),(1694,564567156693471053444235296900),(1695,1144031963700273247),(1696,1589822351414583366),(1697,1013431975707672733),(1698,115457138711701987074465879),(1699,945889557894546081318735372319),(1700,1013429776952729733),(1701,1022438075987951764),(1702,16712015912),(1703,19948973304261589441044484),(1704,130857387729065),(1705,1071984268623061157),(1706,1139541563179376841),(1707,262470492037476332790507159556),(1708,869299193499590801),(1709,1044931881915957381),(1710,16644473000),(1711,136353669652553),(1712,71939646596761015184359593),(1713,1540295950055694421),(1714,1139548710005153988),(1715,65289669010057028514783365),(1716,8117526774614708363397),(1717,12618144951954360123423),(1718,1071983720075411625),(1719,963883583378350217),(1720,140203236565158),(1721,114852638899400975483502684),(1722,116560380526741),(1723,12953321631),(1724,1035932380047982760),(1725,1135012667871715449),(1726,1843368),(1727,9335065929974877429893),(1728,114852675801898521180602428),(1729,2251609936497372893390938420232236),(1730,140203236565190),(1731,15237474524030059561033),(1732,1328598175166021636),(1733,487303957653347351237809703411875531767812),(1734,1139536613296603300),(1735,8302030215556687446044),(1736,139647909871668),(1737,140204712902849),(1738,140204511576257),(1739,9335052399378812108852),(1740,1139536614571671721),(1741,129757876101316),(1742,7231934393003637768244),(1743,16980590797),(1744,9224371942087004766260),(1745,8191165085937522180148),(1746,9408843892471847182400),(1747,1148557007563268265),(1748,69823436013043914066395305),(1749,12953452716),(1750,12953419945),(1751,12953493673),(1752,70126110063690805182537894),(1753,107603142445550652047007842),(1754,1482773),(1755,15235268774),(1756,810729855536627764),(1757,4665511347147453021144332090482857),(1759,9224227818652189425818),(1760,905329639316308103),(1761,1261096415544410132),(1762,106393183441624262893043744),(1763,9372022476213258363054),(1764,99517144588352),(1765,716158111652544540),(1766,136901278089268),(1767,2251617368972795316747496375877660),(1768,136348301197342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756097,get4 s2756097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab435c81e107c9 0xbfc19887e3065e 0x78456142098212 0xcc419782ad0d72) (w 0xf9608482ff1002 0x19163b5862912ed 0x26f4309c6130dc5 0x29ac4d986450ed7)) (q (w 0x6f41f2811103fe 0x12043f88807035e 0x3cc076828b089a 0x4e186801287cb) (w 0x3f6065800301f9 0x191615682df1689 0x11b419c8a8f12e5 0x156c6b187f7144e))) (q (q (w 0xfc5b983e3139a 0x29640768a5f03ce 0xa2c2268631119e 0xdc40389af13b2) (w 0x2d8a5b8c037127e 0x358c3fb8a270c52 0x1f8408488bb0ab6 0x822314c6d5089a)) (q (w 0x27740ff8111040e 0x6f414584810c52 0x3b43f8880707ca 0x267c5b88a5901e6) (w 0x35d452c40138026 0x4e0098b64840f 0x2412104c4ff1045 0x2b4c34540138026)))) (q (q (q (w 0x127c00943e58632 0x18a640389ae8027 0x241601b86c9061a 0x2ba24cfc38d0765) (w 0x24143bf4ad38382 0x2d1a009c0370026 0x19a42f2490580de 0x10cc21e88da95d3)) (q (w 0x4960928224887b 0x18ca5a3c56d11b5 0x2aec4dc87f51112 0x236a319c26b089a) (w 0xa1456448898aea 0x186c2e34285889a 0x28a45644b638c8e 0x171c016861e9453))) (q (q (w 0x6f4112461f8b92 0xa3615082a7051a 0x32564c173193d 0x2b225b8c5190a52) (w 0x19bc2714ac98a96 0x19345d7822511b6 0x1c5c38d86f70dea 0x2fde3138441150e)) (q (w 0x2732628c1c706b5 0xfc449f873d0066 0xa2c01b850d115e 0x35d62ad84228067) (w 0xfc450087d31426 0x1b144d1873d127e 0xe5e01b83969b7b 0x1a5429f81a912e5))))) (q (q (q (q (w 0x29e45ec89b91046 0x1f4c0bd8af5009e 0x30ac49f8397115e 0x1b140198dbd139a) (w 0xdc4d1844d0902 0xfc31940338516 0x1bdc4d78973044a 0x29ec6728a5f17ee)) (q (w 0x81c654881d0ffa 0x6a601b89cb08c6 0x272c0d4852b16c9 0xc3401b89a30066) (w 0x1fa441282f88067 0x127c01980128353 0x24fc61589cc8067 0x2bea1cbc7490e76))) (q (q (w 0x2d942738a6b024a 0x1bcc6058bf50e2e 0x16243a189cd171a 0x12041cb89cb0516) (w 0x36bc49f4397806e 0xcc1868037072e 0x15f444440138026 0x323c5c0861e8067)) (q (w 0xdc009877e872f 0x14645b8886e8027 0x145c293894e8a57 0xee4206838c8c67) (w 0xdbc16e486f876a 0x4a444c6d50ab2 0x19c41c34a7b8562 0x71c1a885cc96cb)))) (q (q (q (w 0x1a6c5554b818c42 0x30ae025832c8d37 0x32f2661c44d1985 0x29ec49f4cbd83d2) (w 0x10c46b74ce5806e 0x143467088ae9b7b 0x1574467855b0846 0x3943658037139a)) (q (w 0x375602e8af49ba7 0x674457888b0a1a 0x374c46f81670336 0x3943658037089a) (w 0x162c32c8a1e9ba7 0x1bb42a487bf0e12 0x4ec4454a1f8e76 0x1e1420381670322))) (q (q (w 0x1134072846b0fe6 0x1b2c6e989a309fe 0x163209dc0370026 0x5cc1f98af5072a) (w 0x203c09d88cf0a96 0x11ac3f48a2713ce 0x11346e989a309fe 0x4c07286cb006e)) (q (w 0x22bc0cd84068277 0x18f44e686ed0682 0x1cb21cac44d0d96 0x358c3f5886b173e) (w 0x66c1ca88cf0ab6 0x27343768341115e 0x9fc365844d07c6 0x14fc6ca43958c7a)))))) (q (q (q (q (q (w 0x14341a088230dd6 0x2f6446f819b115e 0x196431e83950cca 0x1b2c22684e3164e) (w 0xe56313827f01ca 0xc62203c4390d25 0x287c4e68b9f85fa 0x289c4078a6710be)) (q (w 0x39423587e91406 0xe544d184ff089a 0x287e13f86cb1396 0x16341b0804f17f9) (w 0x152c0b983f315ea 0x279c4078a1f119e 0x13fc23587e9144e 0x189c1ca89a309ae))) (q (q (w 0x1204231813b12e6 0xdc4e586cb089a 0x127c00980e519ca 0x8043f4413b861a) (w 0xdc41b78d568403 0xe5632988da86df 0x287e2a487c71399 0x1c6c5fec64f0449)) (q (w 0x15ac2b0839499cb 0x4e443b43958e26 0x21de5358afa8273 0x273250fc53f143d) (w 0x14fc2ad8dd39b26 0x1a9c53685ba9baf 0x4dc3d281b5053a 0x5640aa82e705d2)))) (q (q (q (w 0x1d6c3ac83c10132 0x279408c805100aa 0x1e143c887670192 0x142c27d87ff0fee) (w 0x113436a84231ac6 0x4c072895b0d96 0x74c44583f1115e 0x233c6eb8a3d02ce)) (q (w 0x4ec53d893f0aba 0x1bcc0ad4099806e 0x28f42408099139a 0x4ec01b8a7b127e) (w 0x15402e83448133 0x289c08c846d00a2 0x1ffc3fb87850192 0x1b542118d630a16))) (q (q (w 0x14607286cb089a 0x273437983951b25 0x4c04c89af00a2 0x222c1f888af12b6) (w 0x375c51e816703a6 0x29ec49f855d119e 0x374a04cc0370276 0x32627985970846)) (q (w 0x28f44678dd70132 0x39409d86cb0aba 0xdc53d893f0026 0x233a04cc0371346) (w 0x36aa09bc54b143e 0x1c6c0adc27f0c9e 0x208c1cac4f3068b 0x4dc2408da707c6))))) (q (q (q (q (w 0x13ee6d389cc8847 0x108e07286cb0845 0xdc53d893f0132 0x347a04cc13b0026) (w 0x1ab45bd413b8a66 0x118c2c48c668a17 0x14ce24086e30dca 0xbc202fc42900bd)) (q (w 0x1d9e39986a79992 0x2e5a50fc67f0c09 0x29b637987310832 0x243a664c60b123d) (w 0xacc03b4d1f8242 0x1b9463386e29ba7 0x2c8a633c48108c6 0x2cec5a58b9d0286))) (q (q (w 0xc9419d4dd994b2 0x135430e8dd8864b 0x35f437186e51236 0x120423185331ba6) (w 0xc346e9433b861a 0xab43b18b5c8a67 0x1d8e17b8ca68c3b 0xcec68fc5331a3d)) (q (w 0x33ee36b8cfa8677 0xbc26ecc6670bd1 0x1bd438b4ddb8c9e 0x4ee09d8bbb1bbb) (w 0x1c5418c864f05dd 0x37860fa8dd29bbf 0x1a426f1cc390775 0x139c46d4de58cce)))) (q (q (q (w 0xd6e3b7835a9bcf 0x37a62e285c7005e 0x37ae2d986470c06 0x19941dd8ddb0d15) (w 0x7342e44ddb9926 0x10bc349435186a2 0x1bd461b8349184a 0x266a612c5c70b8a)) (q (w 0x1da6f6c8ff0bfa 0x1ab461242b5856a 0x30963238b7b182e 0x179269acd351365) (w 0x2dec63d4def8ce6 0x17f44784c7b8de6 0x17f44d94df1923a 0x376c4bb890d184a))) (q (q (w 0x31ec4814df38bda 0x37ac4804c7b937a 0xd6c2e24b7996f2 0x16cc5b18647038e) (w 0x2d8e0f48a8e86b7 0x240647c8c251201 0x37ae4e6860d1bb5 0x284c2ad80c90689)) (q (w 0xcec2118a3d1346 0x13ec064c0e50d96 0xcec24082b31212 0x2e74364863a8d97) (w 0x124510463b935e 0x18ec0e589dd055a 0x268c14587f10a92 0x1b2c4928db51afa))))))) (q (q (q (q (q (q (w 0x37ac6fac1f50676 0x37ae19d89b912e6 0x32d46fbc9dd0559 0x37ee14581e91bf3) (w 0x1b2c4928deb1212 0x218a365c33b1372 0x18646124deb8676 0x268c2a4863b184b)) (q (w 0xcec0fa8d7d1b6a 0x2e346bc463b9bd6 0x27345c6c28b05ee 0xcec0fa8deb0c76) (w 0x32d44ee463b8b9e 0x24926fec319196b 0x18ec48480c91b5e 0x18ec48484fb0676))) (q (q (w 0xcec4b9833b0902 0x110457940c98d96 0x44c1ca8c9e89f7 0x1b4422680e511e2) (w 0x24b462941138e7e 0x9fc190816702b6 0x1cfc08982b711e2 0x1ca089c6bf089a)) (q (w 0x85c6ad8395807e 0x56c593463b83a6 0x23c448a891b04fe 0xdc2f68113056e) (w 0x36bc4db4113857e 0x17bc63d41138226 0x1b2e2f689011be6 0xadc48f8ddb1251)))) (q (q (q (w 0x240601b85ed0bde 0x369c4d98c2512ed 0x9fc6fe84811202 0xafc08980370d96) (w 0xbd42d188c68227 0x280418c871b0d26 0x17b403b827f02b6 0x15242ad82bf006e)) (q (w 0x316448646cb8226 0x44c29f82bf0e02 0x288a480c0c90d96 0x56c17a8977164e) (w 0x120413f8a4b1b4e 0x1b2c08980370bda 0x36c2064c9010192 0x18ec4d1411383c2))) (q (q (w 0x26e413f842303d2 0x2642f6838f0be2 0x375c028463b937e 0x59c50988af1116) (w 0x268c51e83f103a6 0x37ac484863b0846 0x32419d895b124a 0x27f41ad891e80a3)) (q (w 0x17d45bc82b70bda 0xd6e01b86010bf6 0x3241c7846300a2 0x108e60b8c3680a3) (w 0xe5a31dc9dd0632 0x37ec4dc4397838a 0x17b41cb89af0be2 0x118c6fa89090132))))) (q (q (q (q (w 0x26fc02880c9071e 0x37ec4d440998676 0xe3c2318b79072e 0x17d42f685fb0c02) (w 0x3240288099006e 0x218c6d3890880a3 0x32fc51040998902 0x2645078a59191a)) (q (w 0x14419d8463139a 0x3241c7835b0133 0x30c4d9435b88c6 0x17b45bc835b072e) (w 0x26401b86010bf6 0x118c064838f00a2 0x2661bc8dd880a3 0xa1a064c2b7127d))) (q (q (w 0x1d3449f42878c9e 0x37ba1adc0510676 0x3792110c2250442 0x19343494397885e) (w 0x2ebc1cb8bbb0872 0xf42365c6f50dee 0x2eec09d80cb01fa 0xa2c52c809915ca)) (q (w 0x1b2c6cf84631612 0x17f447985ef1272 0x17ec497835b0bda 0x14419d893f006e) (w 0x19a4217868881fb 0x305c37a82251776 0x17141a4864716f6 0x24bc49c85b3041a)))) (q (q (q (w 0x191c2f686010bee 0x71428585c68277 0x24dc323813b11e6 0x24fc01b85ed01fa) (w 0x1461ad833b00a2 0x1c4446d837904b5 0x2ffc67240fd8dea 0x4ee38b86ad0dee)) (q (w 0x96e305860d12e5 0x253a19dc6671905 0x379c399435b885e 0x193468e8a6b0cd6) (w 0x1bcc51a87170c9e 0x182e01987c68b8f 0x229233bc6771a39 0x193c33b46cb82f6))) (q (q (w 0x18f41b089228cef 0x2ffc11247c7883a 0x2dec3568de890c7 0x3312480c6170c8e) (w 0x1b5c41349238c06 0x284e2638b4e904f 0x262511c4c11afd 0xf841a140998c1a)) (q (w 0x2bce36a8d448687 0x35ca4c1c6cd1305 0x64c4024b4f8d76 0xcee306833a900b) (w 0x2352553c329154d 0x114c2aa48d5894a 0x2de636b8d2c8aab 0x367261ac7491869)))))) (q (q (q (q (q (w 0xc9c3e54c598e02 0x18d636986348f97 0xdd2142c49b0509 0x12642704375864e) (w 0xd06363834089c3 0xdba63dc4991985 0x1cec68d436f864e 0xb7636b82dc9907)) (q (w 0xf22548c6d11521 0x129456443c98e8a 0x7e62f881f89593 0x34425bcc5f116f1) (w 0xce45b04cbf8672 0x330e15c805096c3 0x13543724cc580ee 0x2ff2688c48119cb))) (q (q (w 0x2ff638b871b0dee 0x331268dc2b100a1 0x2d1a662c49f061a 0x127c68d45638ac6) (w 0x2d825a3ccc5124a 0x8061f1844d0402 0x354468b841511dd 0x297c0258a5a96c3)) (q (w 0x29644ec87fd190a 0x16dc36484e1115e 0x17b45a384630c52 0x26fc028890914f6) (w 0x80431444e1998a 0x33144e6854912e6 0x330c48484e1168e 0x118c24089a309ae)))) (q (q (q (w 0x35f426bccc5139a 0x208c2798bf689c3 0x135c1f184e1198a 0x233a314ccc50d92) (w 0x2734314855b1552 0x832314cb47198a 0x305c5bd82250d5a 0x191c30c868904ae)) (q (w 0x110431489af09f6 0x83626b8b47198a 0x8042ad8511119d 0x2d1c1458cc5139a) (w 0x806662820d12e6 0x8044d7880709c1 0x171a100ccc5168e 0x80624f8201198a))) (q (q (w 0x318a106c2b91211 0x36d41004257964a 0x17f44644201968e 0x29ac1dd44d7916e) (w 0x17dc4de44e197ea 0xe0419644fb921a 0xeec1438a6a8a23 0x2ebc55c8220850f)) (q (w 0x26cc2f789bc8c53 0x24742f7891e94b7 0x2aa62a48ca494f7 0x80424e82bd00a1) (w 0x2d1e2e884848403 0x89260bc1091001 0x3445f4bb5976a 0x2aec6b78d6098c7))))) (q (q (q (q (w 0xcc255dc2230cd2 0x3296005800d000e 0x882661c6ad0e2d 0x29ac15686b50522) (w 0x17fc48e422183d2 0xae403b4cc591e2 0x3bc22d8a569a37 0x15242a58ad09a5b)) (q (w 0x93c48d4ad18a7e 0x1dc43cc4d45922e 0x3586298871a8ee3 0x11fa6b7c6690d21) (w 0xd6457e8d738056 0xc741368a549aff 0x36763cb8d5c84db 0x2e26c1c4051b05))) (q (q (w 0x49e09381611a92 0x352628b85271a19 0x367e2d98607152d 0x8446ad823b03a9) (w 0x146c29688da9b63 0x280c32c81ac9b6b 0xd8440685e913ce 0x375e2a48aff0b26)) (q (w 0x24926ecc30d127d 0x173c6ec82b11b9a 0xac449f4dd99b3a 0x238a6f2c9251bb7) (w 0x2dbc28848e383d2 0x1ad435b8293145a 0x8c5f1820e8a23 0x9c30a84db08f6)))) (q (q (q (w 0x1adc1488a391ab6 0xbd415681030c62 0x1a4a6f3c1e90212 0x10746f4c27f02b6) (w 0x12046d389cd1bae 0x238a6f5c61303d2 0x37ac4d14def8b66 0x233c0b9860f0c26)) (q (w 0x12044d184a51bce 0x37ae1008613130a 0x183c09dc5230275 0x80430989851bd6) (w 0x1d326eccd9d1bb2 0x71c57e4deb857a 0x37ac6ec4df38b66 0x1c8c32c8d2a9beb))) (q (q (w 0x279c2a48aa90d42 0xcb45164aa99406 0x6fc6804d2b8662 0x4240818d2b05fe) (w 0x2040c781269bfb 0x114c37784e4824f 0x4ec48b418f8aa6 0x2a3a272c201056e)) (q (w 0x370e4fe8a011b86 0x2774156804b09b1 0x16cc68b8ad31be6 0x7a46e144d983d2) (w 0x370c4fc86de9b87 0x2aa43bd884709b2 0xadc48b891b1252 0x37d430784e51b4e)))))))) (q (q (q (q (q (q (q (w 0x3674100848103d2 0x13966ec84ab0da2 0x27b65c3855b13d9 0x196416f8db70bd5) (w 0x121c0d689e106c2 0x6b64f38a030912 0x7ea5c3c0ef1081 0x3419541fb8956)) (q (w 0xd4e1ac83530016 0x309c006832f08f9 0x376a613c00b000e 0x7a45544d9d856e) (w 0x370e3078db78daa 0x8f404789dd04d9 0xcec26d408f829e 0x1dbc46d808f0336))) (q (q (w 0x1abc37a847d14ae 0x14c46b08cc30e2e 0x120415b8985115e 0x139406e80d50402) (w 0x30f4492408f9b3a 0x246a136c08f047b 0xc3c568855b13ae 0x275e0b988b88edf)) (q (w 0x370c349880d1b89 0x13640b3891b1b62 0x9fc3b78a3d0276 0x80448b81e90c1e) (w 0x2494255826d1aba 0x374c186813b811e 0x136636a8a8884db 0x37323b7c4cf0f01)))) (q (q (q (w 0x4ee136813b0b9e 0x2612136c561184d 0x184c6e94781856e 0x15f4552408f811e) (w 0x295e296894e8c27 0x2e0c38b85750afa 0x24a410089170de6 0x9b22bac08f0276)) (q (w 0x341c645864d099a 0x27fc29188651706 0x80448b84e501aa 0x23c09d89290de6) (w 0x23c507892884db 0x17ec3e548658276 0xfcc36f891d0076 0x279c5378d8502b2))) (q (q (w 0x36c1fc84130f22 0x2034408869908aa 0x2b2444b857f1032 0x13cc298851b11aa) (w 0xeec5c182df10ca 0x9b448d81730a96 0x1b4425585751172 0x13942e78481124a)) (q (w 0x24a43798201122e 0x295a09dc13b011e 0x373409d426d8a36 0x2e209dc5cf011e) (w 0x277205cc0290046 0xc6434983bb8c9e 0x186467f8cae8827 0x24a2272c647069a))))) (q (q (q (q (w 0x116423b45758e86 0x1d8c6ce457f8a36 0x31846d287328f97 0xccc5f048658de6) (w 0xda46a049ff8c7a 0x2a2614a8d5c94af 0x26bc43483d316f1 0x189c30d872d12e6)) (q (w 0xf4e3478a870cb2 0x10bc2c68a5712e5 0xb7c4ee83d3083a 0xc642798db50dd6) (w 0x28f438d871502ce 0xf4e2a4827f02b6 0x29c1bd8c110835 0x236c1958c6f0cde))) (q (q (w 0x1abc37a847716de 0x34b45fe87170296 0x29e2988a610e36 0xf8c1e9c3d31511) (w 0x1f2c25289b9139a 0x16242408de694af 0x2d410b4ad19512 0x7a451e8de90342)) (q (w 0x29c307827f0b12 0x2a242c484810202 0xadc3e58a5715a2 0x27343a1893e814f) (w 0x1d2c39f8942816b 0x1f2c05380b5816a 0x1c5c32680fc814f 0x9fc1cb8db50e36)))) (q (q (q (w 0x26e426d860d1512 0xf8c2c4848107a6 0x12943b182b7139a 0x19ac68e40a7814e) (w 0x1c5c327851b1776 0x1d2c63086f3146a 0x182a07ec0a7016a 0x3f42e3410198c2)) (q (w 0x2bea053c0a7016a 0x1204507851b05ee 0x30bc5da40fd8b12 0x24321e9cca91986) (w 0xa0c18c8cb5057e 0x24a45b38a010342 0x1cfc053858901fa 0x19b428d8bb481fb))) (q (q (w 0x2fd45358d1d15f6 0x162424080fd016a 0x253c0618b8c81fb 0x378c6588a0f0a36) (w 0xa7a061c2fd18c2 0xbbc358860b837a 0xbbe13f8a4b1bbe 0x1f2e595842303a1)) (q (w 0x36443f88c0701f2 0x29c061892905de 0x32c2061c0fd0e7e 0x146c60e8bbb0606) (w 0x31846d28a0f0406 0x3f406180b50de6 0x1744b940c38e96 0x30c2e340fd9116)))))) (q (q (q (q (q (w 0x2ec032862a8607 0x36d421a809f0826 0x277465481cb0472 0x68452f82830632) (w 0x1fc450080f101f2 0x27e5b385cf14b2 0x193c21a86670d1d 0xc641e989dd1b6a)) (q (w 0x297c14181f10096 0x280407880f90342 0x162404f89b914b2 0x10c42d409f96ce) (w 0x2d46d7809e87a7 0x29c06189250606 0x301c57287ca90b7 0x1f2e17787f10516))) (q (q (w 0x249442d8303016a 0x21da053c0a70186 0x28d438b864f0a36 0x30e37985890902) (w 0xfca181ca1907e5 0x329a42dc77b13ce 0xabc432487785fa 0x184e3358612855f)) (q (w 0x253c184830d055d 0x21dc507851b0c26 0x30e06180a718c2 0x2c19780fb08f9) (w 0x194c1a9800d000e 0xab40eb8794855f 0x408f8d568c27 0x1e4408c8157018a)))) (q (q (q (w 0x196c19b833d0f0a 0x27ac3ff81db0e42 0x1844ac879505ba 0x24544a485b10be6) (w 0x5cc3cb8a991b9a 0x248405384a50402 0x30c49485491222 0x10a44f48b948003)) (q (w 0x24544a485f310f2 0x1e5c54c8dcd169a 0x24a42a480011172 0x2c946e988f1123a) (w 0x606180a7094a 0x46e98575121d 0x6053830d0186 0x322c6cc86f506a5))) (q (q (w 0x185c3d58d908187 0xa5412b86e30dca 0x68212bc0a70002 0x307432786830f3a) (w 0x1ac45b687151bbe 0x11cc18c82a1054e 0x77c5ce86e3186e 0x2c943728b671676)) (q (w 0x95c3a181218242 0xc3400080a70b12 0xafc4d14001814e 0x29e6be800111fe) (w 0x6ce0d9833d0b79 0x412bc2b71235 0x44d180a71b5e 0x194e15e89348aeb))))) (q (q (q (q (w 0x15d600085751346 0x30c28d852d0fa1 0x2ebc67b82248d07 0x191c35686f715a6) (w 0xe5445647438c36 0x44c0f0862715da 0x87413f855d03a6 0xd123d5cbfd0f3b)) (q (w 0x29c2ba83458a46 0x140788d3c90cb 0x148c50740058256 0x377243bcd030257) (w 0x2e2c34748ad8a46 0x193421d87b913d3 0x2ed413588ad1776 0x1d043dcc5231952))) (q (q (w 0xf4c1c54a1990ee 0x9ac52a43d38836 0x34cc20c84e314ab 0x47c08d8d568833) (w 0x55c19e83370072 0x279439085b902b2 0x1fdc3ca82dd0f22 0x156c4ac81690ffe)) (q (w 0x98219bc3690b62 0x106c1c581e305fe 0xcdc45d856d0152 0x1a4431e860f1272) (w 0x2264135866f0d1e 0x1d345b38ca9176a 0x120449784a70bf6 0x24ec21883f90a46)))) (q (q (q (w 0x1d0449b86bd1256 0x286420c8a1910ee 0x2ee408c43378a46 0x774445879900ba) (w 0x56404980390122 0x1e543ff87850f22 0x7d430789b912b2 0xb94457817b12b6)) (q (w 0x24e1b482dc8123 0x19a44dc85b10be2 0x166404886910cb2 0x161c1e388450b36) (w 0x25cc49f89af119e 0x120409581fb139a 0x2ed4135824116ce 0x219419b8de51952))) (q (q (w 0x14fc05385750a46 0x26e42d880928833 0x1a3c2f6860f0cb2 0x24e326843b1462) (w 0x26bc29f84190ac6 0x2ed413581fb12e6 0x148c43283371952 0x13c220cc0a70aea)) (q (w 0x236c37a8459000a 0x26bc467855b0126 0x88c5b381fb12e6 0x148c6548bb504d6) (w 0xfdc6b4808c800b 0x20ac562839f0666 0x16c41b48cfb00ba 0x19640c989b91116))))))) (q (q (q (q (q (q (w 0x16a42f6860f0d5e 0x10ec51887130d1e 0x1445688db0c9a 0x32a45da826b0832) (w 0x27340fd8de516ce 0x26bc29189730256 0x21940538575066e 0x219419b852317ee)) (q (w 0x3792002c0a70aea 0x29c2ba8865066e 0x2743b88d14811b 0x20a405781590072) (w 0x1ffc3fd819f0f22 0xb944ac80910f2a 0x7d429f856d119e 0x5ec21883f90786))) (q (q (w 0x2f642f6893f115e 0x183c4dc83690b62 0xf0c05283d28123 0x12c1c54093879a) (w 0x24c0cf80a90836 0x283c4e6809116b2 0x19bc0fd86910c1e 0x32a45da824104d6)) (q (w 0x12044b9808d16ce 0x29c19b89af0a46 0x15d4002843110ca 0x29c432833717ee) (w 0x30a002c5750a46 0x14046cc8b0e86 0x1605385750a46 0x3ea048c42d0b49)))) (q (q (q (w 0xae447f40938196 0xacc48d40a5861a 0x1418688ff0242 0x400280a50002) (w 0x29633a868e8003 0x6002824f0001 0x378c15a8b8d122d 0x26244e480010402)) (q (w 0x43a5873f1262 0x34444c240058402 0x804000897b000a 0x283a053cd7d000b) (w 0x804095cd071a92 0x36bc48b41938002 0x26243a08931056e 0x29c10080010326))) (q (q (w 0x141008001130a 0x1418680a6800b 0x1cfc3b18988800b 0x29e100800112f6) (w 0x140538bb11309 0x1b8a053c0010402 0x1d2c4c281939672 0x141c780a71262)) (q (w 0x29e000820112f6 0x4ac05343379afa 0x104a095c0010402 0x24c413f86270882) (w 0xcdc09589890e82 0x8040008005014e 0xe2e15b89168257 0x80409588eb1309))))) (q (q (q (q (w 0xcdc05380050002 0x109428285948003 0x29e0b38a00800b 0xe5a095c17d1121) (w 0x9c411243378c1a 0xc9c194848484e3 0xca60f882ac864f 0x209a1cbc6610e45)) (q (w 0xba439443d393c2 0x1b7c34c84888827 0x203440889e714de 0x14f4360894e8833) (w 0x30c279851b0a5a 0x3374345841d0822 0x30e323861b04fe 0xf4e4f38a0307a5))) (q (q (w 0x189c5fe8a870225 0xeca089c0c304fe 0xab2278c621069a 0x120c2ea450594d6) (w 0x44c48a44838d4a 0x163c20e84f31936 0x211c42788150b26 0x406189f90dbe)) (q (w 0x243c4db84a30da2 0xadc48f40c3856e 0xaf406180010276 0x1c0415b8da28187) (w 0x30e06185490a7e 0x44e24186630bb1 0x34c2061c2bd0185 0x201c38b84710b6a)))) (q (q (q (w 0x11c6379828b0542 0x120e2e780c3136e 0xdbc02780db0231 0x279c3138487042e) (w 0x211c49784550f0a 0x1b7c42a8a9110a2 0x79c52a84a30da2 0x3c449b87e10d7a)) (q (w 0x22643bc8a59100e 0x2d9c69c8daf1286 0x13cc1ed89b70186 0x106400084a30b1e) (w 0x120c25186d10002 0xaf406189b71b92 0x424078880081b7 0x11c469f8d3914b2))) (q (q (w 0x120e3108a968833 0x173c06d85490831 0x36e24089b70186 0x11c228dc103182d) (w 0x36bc49c44e189c2 0x1a645cc87268ac7 0x6b442386df0d2e 0x37ec156894305be)) (q (w 0x4270856303d2 0x26dc06d84a30da2 0x1412270c0c30516 0x1fc449c8b09037a) (w 0x141614581f51b4e 0x250a270c2bd09c1 0xaf420c85051bf6 0x26dc24084e10a92)))))) (q (q (q (q (q (w 0x37aa061c0db0186 0x30fa06dc0c3014e 0x2d9c52c88910212 0x30c0be817301b6) (w 0xfb41f485c48187 0x279c50184d881b7 0x24e42f7893687d3 0x24e42fa892e87db)) (q (w 0x36bc15b8a7a8833 0x136606189b707da 0x1c00583310b89 0x2ab4208800d06a6) (w 0x9fc66e868b108a 0x136c20c84e18c8e 0x2bca20cc5ed0db2 0x1d32282c453168e))) (q (q (w 0x136420c8807184a 0x30c4db85890902 0x2ff41358d6e8833 0x10742c784f309b3) (w 0x15246db8dd7101a 0x36bc44c894302fa 0x128c000813b16ce 0xa1c0f480c30bda)) (q (w 0x30e15e89b70832 0xa1e48f85f51229 0x2b7209dc0010275 0x10c1d7441988b2) (w 0x36bc12b40438772 0x95e06189b7126a 0x2ff42408daf0f39 0x158e12b8523136e)))) (q (q (q (w 0x22ec054830504c1 0x11c44a189590f72 0x75c3a68bfd04d6 0x24bc5bc8b750cb2) (w 0x279c12b8523136e 0xfb436f8847104a 0x158c49b86bd0956 0x344a054c0010da2)) (q (w 0x9ac271869313fe 0x189c266844117fa 0x1b7c42489e50152 0x158c49b83ed0d7a) (w 0x424082570a46 0x2a625589b70da2 0x11c62178439000d 0x2a22b1c0591819))) (q (q (w 0xdc424340a9857a 0x15d622a84888adb 0x16661b488311b15 0x1a0a046c5230119) (w 0x191c13f8cdd19de 0xaf406189350c36 0x2a64db80a9011a 0x26dc15b888d123d)) (q (w 0x2a4061899d0a46 0x30c15e89388187 0xaf412b40a98152 0x136212bcd7d0187) (w 0x2aea2cdc6150882 0x183c5fe84d90862 0x2a424085231952 0x2cca26cc2570186))))) (q (q (q (q (w 0x148c2cd45b983d2 0x30c054825709b2 0x23543bc80d68153 0x20340ed833d0232) (w 0x279c3ca89eb0f0a 0x22e444b83f30ffe 0x21e41418b4d15c2 0x2a8c20f84250852)) (q (w 0x59c3b189290a92 0x17e425280611402 0x244448a890f1292 0x247c48e891b1242) (w 0x438080771ba6 0x20942cc40c39a36 0x35f406140d793ce 0x76e15c893e8187))) (q (q (w 0x10a44458cb71835 0x5f409b8aa3083a 0x18ac45785f300c2 0x44d189af1212) (w 0x30c5b383690152 0x346c09041378952 0x48209bc0c3026e 0x2a44dc81218572)) (q (w 0x4de09b80c31206 0x2a44b9812111f1 0x30e6be81370186 0x76c48441218276) (w 0x1f2c04f41378152 0x268c0548121026e 0x27e06187970152 0x30e04f876f0185)))) (q (q (q (w 0x6a04fcd7d013d 0xcf4073807900ae 0x2ae4112401b836e 0x1be437d8bff0bc6) (w 0x199464987310d5a 0x3e45c4405785ee 0xadc5a5892080f3 0x2644083810f0f92)) (q (w 0x4865318be081cf 0x4de37186771469 0x6de22b84c10929 0x2fba0edc6271af9) (w 0x199c40b42578672 0x41c08787c8867b 0x816102831889b3 0x13664c88b4b09b1))) (q (q (w 0x26fc1868dd31241 0x2aaa073c4d901ce 0x13660be850705b2 0x24c203fc3e700fd) (w 0xaf449943e7857a 0x1c6c0ad8d7c8b33 0x145c6ee459b8a2e 0x19866ad8d7c8c57)) (q (w 0x198e0c1817110e9 0x246218ec9dd0639 0x265233bc9170402 0x15846ca4683856e) (w 0x351405489248e47 0x36bc3d54743922e 0x2346be476f8a46 0x12043b78d7c811b))))))))) (q (q (q (q (q (q (q (q (w 0x28e418c408d811a 0x1e766d78d7c8edf 0x1d0c6be830d0f01 0x23604685890f3a) (w 0x2423a1c3770929 0xd146be40918aca 0x2ca41c58984868b 0x1e0608389a08717)) (q (w 0xd144bc83f10716 0x25ca046c08d1afa 0x1dba1a2c4b71abe 0x28e2154c2910552) (w 0x16d2165c3190596 0xe2e24a86b90bba 0xcbc57a806d0689 0x83c027838b0896))) (q (q (w 0xaac32a823b0422 0x168416589dd062a 0x1c54643871709e6 0x28f40b38b2908c6) (w 0x166c2ae83f1025a 0x8fa096c2a9021e 0x125419681bf003a 0x1abc2cb85a10e22)) (q (w 0xbcc4ee82ab17fa 0x4b437b8a390632 0x43c1f88acb147a 0x41c59482a913c6) (w 0x356c0398216825b 0xb2e19c8be08553 0xfc43c080ff0259 0x1a3a07fc08d08c6)))) (q (q (q (w 0x1a0c48c412d882a 0x234100830d1b5e 0x1d0a07fcd7d01fe 0xcba1a2c565098e) (w 0xd140878107076e 0xe2e263842d06ee 0x166e60182011a19 0x332a2d0c43b129d)) (q (w 0x1b0448b45dd8aca 0x1cec4e546558d7e 0x147420c46838002 0x19c41c185e28833) (w 0x43c083832a8d5f 0x111413d80c08d83 0x1d0e25e8b108e23 0x35c23b7c567172d))) (q (q (w 0x2bf2026cd85009a 0x12523c0c1cd170a 0x32523cec32d065e 0x2fac00747ab8966) (w 0x13cc27f85070fbe 0x1f2e01b89328f73 0x2d72413c291186d 0x35f2101c56f0406)) (q (w 0x66c18d482b861a 0x211606581108637 0x12041c7858919c9 0x219408b897a90cb) (w 0x219418688fa90cb 0x804054897a90cb 0x23c466283a890eb 0xea648b87b3122a))))) (q (q (q (q (w 0x21de2bb8571129d 0x223648c80a90ced 0x2a92456c6471245 0xd941cd48eb8ace) (w 0x100c520490398e2 0x264614183169247 0x17524d0c40d0711 0x169a1b9c5d706e6)) (q (w 0x6c22ebc55f0a2a 0x11ea0d8c6a509e6 0x131423d49e18982 0xab410287f093c7) (w 0x1ebc1b942058516 0x1ebe14586b886e7 0x178a4f5c55f17ad 0x1ab437c86fb0c52))) (q (q (w 0x18a65c186650c1e 0x27fe10086c51395 0x2dca50cc1e7041d 0x2b5a51ac28b0092) (w 0x1d5414e86a30d52 0x13fc4e746a38d8a 0x279446c84668eab 0x35a46cc6c9144e)) (q (w 0x35e02c80530dae 0x1740ee87710139 0x3146c4409d80a6 0xe408c856303ba) (w 0x102404e878515ce 0xb7c125879102b2 0x1e5416e87ff0ff6 0x34fc0b983f30c26)))) (q (q (q (w 0xda4145851b11a6 0x7d44b085b10be2 0x25dc24b89b31252 0x266426789a709a2) (w 0x339c3b58989098a 0x273449481c50386 0x46442d88d28073 0x3dc459817d0a36)) (q (w 0xa2c5a582a101aa 0x133c4d3849706d2 0x25dc03084c51332 0x2764e1890d09a2) (w 0x1b92062c3830679 0x27344948039013a 0x170c23d40399312 0x7760178d72813b))) (q (q (w 0xb76657834d1945 0x2bfa19ec4710771 0x2732204c547083e 0xac4f1451b8a66) (w 0xe2017c457005e 0x41c5e340398a36 0x14bc28e80068a37 0x1dae1c18b428b87)) (q (w 0x14f23b8c52119a5 0x79c400485b8e8a 0x277414582ad148e 0x243449481bd0386) (w 0x51a459c2bf056e 0x4c2469c0cb01a2 0x22cc4c4413189da 0x116c62744ed8072)))))) (q (q (q (q (q (w 0xe42768d029167 0x1aec2838d3a8073 0x30da276c74502fe 0x31446cd41df83be) (w 0x9fc1084961915a 0x278e1be8af09387 0x12ec4c48a9912ed 0x28e425e89cc9473)) (q (w 0x147423c4a398962 0x116c078847894af 0x24066128900950f 0x33e01580cf0659) (w 0x11e4556cb6f0125 0x2ae622e85150982 0x1a4a55dc651080d 0x14ea568c6490c36))) (q (q (w 0x307a569c3c3079a 0x2f3256bc73b0a92 0xddc0034add8962 0xfac4a74ae197f6) (w 0x253a273c4e7081e 0xc0c45c4af18a2a 0x2fcc29f857d0b1e 0x14c4136889702fa)) (q (w 0x4ec4a48a0f09e6 0x125c26784d11236 0x249c5c989190002 0x28dc31280c28607) (w 0x246449383030dd2 0x33ac49343039726 0xae448743038606 0x30e4312c30d11e2)))) (q (q (q (w 0x6ac43b4afb924e 0xc0c33b8afb172e 0x132c33b4303924e 0x2bee48a892708c6) (w 0x2bec48b8a991229 0x30e18680c295f7 0x2bec1c78b11964a 0x19de49384810cee)) (q (w 0x2ca595c435129d 0x1ecc36485f10242 0x249c31e86471412 0x4143ce4121871e) (w 0xccc62c4a098216 0x2cce2808bbf0166 0x21e45c7828317a9 0x23b45f2841d03ee))) (q (q (w 0x1ecc1d486c90b62 0xae4592890f123a 0x1fbc4128ae71042 0x118c25d838f0fd2) (w 0x17e418189290da6 0xea657d830d11e2 0xea45df8b250f65 0x2bec1c78dcd0242)) (q (w 0x3ea090c8970a02 0x24c60943a98006 0x4845c989169673 0x249a090c6771232) (w 0x17046b049019202 0x115c29884770dc2 0x24644938901098a 0x170631281210cee))))) (q (q (q (q (w 0x22e2480c1971881 0x30dc2c68ac70aa2 0x1c5438d86f709e6 0x279440982cb0c7a) (w 0x10a402f87cf15ce 0x243c4808879030a 0x48425d83031252 0x23c43cb891f0bf2)) (q (w 0xe3c3d98927061a 0x131448b86c915f6 0x170448e86771232 0x486372830d1a36) (w 0x2c7c3198cd3129d 0x10c42d043038c56 0x48408b891a8b43 0x170608388408243))) (q (q (w 0x486090830d11e1 0x2c7c6a1852b0b4d 0x16b42af85a08a57 0x1741d045a78b4e) (w 0x35f233bc84f158a 0x2f6c09c4813947a 0x1e4442c870b0e12 0x19644c1886d10ce)) (q (w 0x9fc58d84e30c7a 0x22e42ad8855122a 0x204c0cd8195112e 0x1aec376891f1afa) (w 0x120444689270e72 0x2bc209cc82b124a 0x13042d38b1f0ee2 0xc54148861c8b4f)))) (q (q (q (w 0x11be567846e862b 0x190a409c27d155d 0xa445ae464385ee 0xbdc5d08c3704de) (w 0x59c55848678f2e 0x9e42a883210e52 0xb7c17a89dd1172 0x28a2394c4ff0e76)) (q (w 0x1cec641858f0d3a 0x29e2a880a709fe 0x2b1c0c8846f112d 0x29c33f88b9063e) (w 0x1cec1c787b30e52 0x29e36185b70cb2 0x131448c89d31991 0x20ac48d80a7122e))) (q (q (w 0x125c2f686590242 0x29c592891c814f 0x219c49486e30dca 0x21e4141868e814f) (w 0x11d420e84290c7a 0x1cec2a881731542 0x245c27f838f152a 0x11d608688b888df)) (q (w 0x29c3d9806108de 0x245c415891b071e 0x219c49481211726 0x2c94478891f0bf2) (w 0x12843ca40a78f2e 0x59c141875088df 0x23542c788791172 0x76233fc4a11892))))))) (q (q (q (q (q (q (w 0x1c3432088310de2 0x2dac4f38a030366 0x203c40689e510b2 0x244423781f70cfe) (w 0x152439d86ed1242 0x16c436185f90daa 0x65c5678aa28367 0x141c44b8a0102ce)) (q (w 0x2c9448e80610366 0x24a42a481210e76 0x24644a484a110ce 0x247c2fc838f014e) (w 0x23c4415891b0f2e 0x314a053c9250efe 0x6ce27f86c5089a 0x24940538bb11229))) (q (q (w 0x19b455d8ac2814f 0x30dc46b8691129e 0xc620ecc6fb0df2 0x1a8462941f7904e) (w 0x141c56584b113de 0x11d2237c6c5112e 0x6346bb467f8aa2 0x1dfe3a28c308e53)) (q (w 0x29c0fa86d91ab9 0x11e42758b04904f 0x219e2d984570196 0xd4c4a4c6491b35) (w 0x210443380c5129e 0x16cc47881eb1be6 0x17b448a82870c02 0xdf427383ae818b)))) (q (q (q (w 0x19c6dc4867967a 0x862514c3b500da 0x71c5c08a3d8d0e 0xe944a7810707a2) (w 0x28a41bf8b170872 0x170254ac34d04aa 0xdfc54a83b900da 0x23c41a682551452)) (q (w 0x99c433891f0bee 0x3162f680c5069a 0xdf46d483b70d81 0x41c6ad83d084cf) (w 0x219e6f5827f03d2 0x10e4207894f1226 0x29ec6f88b3d04ce 0x3162f680c513fa))) (q (q (w 0x17b40f58df30b81 0x16cc48a860111e2 0x31426189fd050e 0x13cc015847c818b) (w 0x18f43258b4f039e 0x31646cd85c9124e 0x180c2d985cf0b6e 0x31dc674838884cf)) (q (w 0x1640298752881f 0x28a622082868ea7 0x1d144948aa5124d 0x6244874a958e7e) (w 0x167c2d183029543 0x205c4fe4303911a 0x214240bc5ed050e 0x2802557c05d16b6))))) (q (q (q (q (w 0x214c48784350342 0x1b7c48b86970a62 0x162c4088a6f1922 0x12fc279841d0aa2) (w 0x10342178817122a 0xc0c48d8a9502a2 0x24a2181c4e70822 0x139c2088303154a)) (q (w 0x1a5e15e8d968607 0x11d427383030d9a 0xce462c4303911a 0x26841cd85cf0666) (w 0x205e1b0841d122a 0x23c2429c1c714f5 0x27f4300864712c2 0x205a4b0c915050e))) (q (q (w 0x12545eb87ef15ce 0x13a427385cf1666 0x225c48d826d122e 0xfac48a894f0a3e) (w 0x2f5c4d048178c66 0x14f439f892918ee 0x258440b891f0d9e 0x139c279841d09ba)) (q (w 0x1954274888d0db2 0x5f41368917095e 0x147c44b86331236 0x205e1f58303129e) (w 0x258639f874b1b2d 0x37ac500810d0341 0x18cc28f8817088a 0xfac4468303129e)))) (q (q (q (w 0x17b44338a7a8607 0x1b410c4817821e 0x71c409844904fe 0x41c08783d1102e) (w 0xfac29a83cd0bda 0x37ac36c8d5d0606 0x205e05889288893 0x358c56485491172)) (q (w 0x37ac2248919089a 0x10742ca880d13ce 0x249c3a2853909e6 0xc0c48b891b095e) (w 0x357413e87508893 0x243c0b988b90db2 0x59c0c28879030e 0x1b6c48d84490a73))) (q (q (w 0x361402683868893 0x3752026c28713fa 0x146444b8acb02f2 0x1aec27989150b42) (w 0x111c43c8303124e 0x2464226849d0892 0xe1e2248441122e 0x284e2168a13129d)) (q (w 0x23c40f588670b41 0x24544fe86010b66 0x112451483871426 0x16820f5c5ed07d6) (w 0x11260f583878a2a 0xfac4a784111aa1 0xa1c48a860111e2 0x36dc406486793fa)))))) (q (q (q (q (q (w 0x13449485490b16 0x18044788867079a 0x13cc20e8915050e 0xc0c49387450bda) (w 0x2464224891b0946 0x24a2026c1eb018a 0x17b46f58db700ae 0x21e40bf8595101a)) (q (w 0x147444b804d088a 0x249c3a2841d09e6 0x112448d84a30606 0x18060f580c51232) (w 0x243c02b82671251 0x18046f88581069a 0x5fc2ca880f10b2 0x13cc20e844510f2))) (q (q (w 0xc0c49387450bda 0x2464224891b0946 0x225c22c804d018a 0x2bfa133c1eb0a3a) (w 0x24a42a487bf0ba2 0x17dc4788a850e56 0x1d142ca880d1406 0x246448d834d0946)) (q (w 0x21e40bf8c3d018a 0x99c48f8a7b088a 0x13cc20e851d112e 0x246c181892709ce) (w 0xd6c02681eb0892 0x19da026c3eb009a 0x1ce424a86df06c2 0x12cc49489190d9a)))) (q (q (q (w 0x13a448b8b83006e 0x245443c851509d6 0x167c22084470b42 0x249c35d84e7083a) (w 0x23a20bfc04d0606 0xccc3d988f10c06 0xe6c5ca8a090c7a 0x216456288b9169e)) (q (w 0x14f4424884f02e6 0x2e0c49486cd0dbe 0x1d1435d849506c2 0x13cc20e84dd122a) (w 0x13449386d909ce 0x13a427589171236 0xc0c1f5817f0a6a 0x1b345c1892883d7))) (q (q (w 0x111443c81850a7a 0x107429a84eb03d6 0x1aec1f584e709e6 0x5fc48d8745009a) (w 0x225a0f5c303124e 0xd6e28e826782fa 0x253c2bc818510f1 0x162c2a888b906b6)) (q (w 0x1b7c29e884f102a 0xfac279841d0d9a 0x246c3a2804d0d76 0x7ac181892702fe) (w 0x1ab46b68d5c83d7 0x1b64273840d1706 0xd6e0f589290cca 0x253c1cdc4eb1705))))) (q (q (q (q (w 0x139c0f5892906b6 0x2a8443c41eb87d6 0x253c29d84350162 0x162c2a489290736) (w 0x14f445c884f102a 0x24643688cbb0dbe 0x139c279841d03d6 0x1d1402686bb07d6)) (q (w 0xc0c493817f1236 0x245459e891683d7 0x128c25c84af1232 0x139c0bf891b03d6) (w 0x7ae1c3891a82ff 0x29d448a435b897a 0x245c01b84b31232 0x12f448d85a306b6))) (q (q (w 0x216a1adc04d09ce 0x110443c891b030a 0x1aec279841d088a 0x1b3c0268303124e) (w 0xe6e1ad817f123e 0x247c36785390a79 0x249c35d804d02fe 0xd6c279841d0606)) (q (w 0xdb41b28324886b 0x11ac23483a108a2 0x137c48b8acb00ba 0x16842d3852b10f2) (w 0x246c2cf85a3088e 0x213c5138ac5086a 0x107449086df1092 0x249c35d84e709e6)))) (q (q (q (w 0x247c367804d0606 0xe6c48a835b02fe 0x13a44f589a0864b 0x24a42cf85a118ee) (w 0xc943a287391236 0xe6c0bf8303124e 0xe6e4fb848c864b 0x21e444b84191655)) (q (w 0x32ec0c481811172 0xfac279841d0a7a 0x5fc48f86cf0d76 0x246401b891706b6) (w 0x249c3a3804d064a 0x1a0418f41898606 0x22e448782fd0e6a 0x14f465d818902ce))) (q (q (w 0x10741c3891b0e8a 0x249c35d84e709e6 0x5fc48f86cf0606 0x246401b891706b6) (w 0x7aa0c4c04d064a 0x1b7c4278815120e 0x245c0c489290e72 0xd6c1928919006e)) (q (w 0x1340bf891f0d9e 0x107418189270d76 0x10341cd404d89e6 0xc3468d417f8822) (w 0x29c48789250313 0x8d411041eb809a 0x7a46808929042e 0x348c51642fd9b6e)))))))) (q (q (q (q (q (q (w 0x29ec1be8deb02b6 0x249444685ed1be2 0x30f461287010242 0xc0e3808121124a) (w 0x484492810d1119 0x414420431f8e02 0x4842c08924820b 0xaf449243258e02)) (q (w 0xe1e380812106b7 0xe6e1c38c25121d 0x164a21ac6a714d9 0xb22224c55102e6) (w 0x18cc2d242c98886 0x223448d8441098e 0x110e3808121124a 0x2492066c0cd14ed))) (q (q (w 0x11463808121097a 0x2eac23b80cd15c1 0x22341bf891708ae 0xefc3808121124a) (w 0x163c48b84f30986 0x48c0aa40cd817a 0x124c4464095812a 0x48e3808121124a)) (q (w 0x29cc32e82650625 0xb945e183db0b26 0x92c55289290aa2 0xbe45ee85d90cb2) (w 0x27944128a03102a 0x2124423884f0f82 0x24443a586df10a2 0x27e4181838f1242)))) (q (q (q (w 0x247c2d886cf06c2 0x11441cd891d06fa 0xddc091844302ea 0x1c040908925111a) (w 0x55643c831f1172 0x19640eb89dd04c1 0x211c41282f90bb2 0x1cac494873f0dbe)) (q (w 0x4a43278c37044a 0x117428f8a770e36 0x27e41818a6115c2 0x247c2d886cf06c2) (w 0x2ac1cd891d06fa 0x110c228837f063e 0x249444683770246 0x55448787010242))) (q (q (w 0x24a42a880cc8157 0x205417c8659154a 0x1b7c423884f104a 0xe6c4fc891d0606) (w 0xdf448f86cf06c2 0x48c221817508a2 0x484492888d06ee 0x21e418f88b90e02)) (q (w 0x3372055c0ab112e 0x365a066c8f10c4e 0x110c0aa80ab0e7e 0x249444683770246) (w 0x110a055c7010242 0x2494446837712c2 0x3572091c7010242 0xa0c34881298c4e))))) (q (q (q (q (w 0xbe432c80ab088a 0x48c36f8847104a 0xddc221845113f2 0x1b3c1b0839b123a) (w 0x22341be891f0606 0x5563808121124a 0x5560aa8325121d 0x1bc3468db30425)) (q (w 0x75c0aa86270502 0x209417c85d90cb2 0x1b7c424884713ca 0xc0c22184510246) (w 0x1b3c1bb836113f2 0x22341be891f0b62 0x24743808121124a 0x124c05584450736))) (q (q (w 0x1c040908925111a 0x246c07f8c3c8157 0x48e3808121124a 0x1c0409086971249) (w 0x33641380cc82ab 0x213c40a892d0b1d 0x199448f86cf0dbe 0xe6c4fc83031aaa)) (q (w 0x2eac48b84af0c9a 0x4844928123111a 0x189c2c041758e02 0x243c3a5817702ea) (w 0x22e421c864d019a 0x55429f857b10ee 0x484492888d1252 0x412066c1230e02)))) (q (q (q (w 0x8bc23641058216 0x19c53e83b30666 0x1144091410b8062 0x5d609483b682ab) (w 0x225c2b98a61129d 0x22340b9817d1172 0x48c3808121124a 0x1c6c0ad8d5c8427)) (q (w 0x243c109858f09e6 0x1b7c4278815070e 0xc0c091873f02aa 0x334366839b13f2) (w 0x19fc3808121124a 0x24944468123019a 0x48a066c7010242 0x3345f989290cfe))) (q (q (w 0x1c040908925111a 0x36404a8a7c82ab 0xecc199822f08da 0x20b46ae862700da) (w 0x13f43f287750f0e 0x164c1ed80bd175a 0x280c40a8bc30b1e 0x213c3c88a2713ca)) (q (w 0x21044288849108e 0x43c0b986df122e 0x125424b84c3020e 0x1cfc0aa831f1172) (w 0x24445f989290d9a 0xc0c1c7888d1242 0x24941cd89f9123a 0x48c05587010242)))))) (q (q (q (q (w 0x256066842f07f2 0x484492848f1119 0x5d442040bd8e02 0x2ac05e8107021e) (w 0x3344468095085e 0x2563808121124a 0xecc199877317c1 0x20b4085884100da)) (q (w 0x248448887750782 0x1f9c1de410b8b62 0x61416180c70512 0x2eb43d6858b08d6) (w 0x1bbc27a854314e6 0x42c6ae40c7944e 0x9145018815018e 0x211c4278a2713ca))) (q (q (w 0x24a439f86df1092 0xe3c62680bd17e6 0xf0c05589f90606 0x117c225842f07f2) (w 0x223422b8917095e 0x48449286cf0246 0xcec48f85b10e02 0x247404a80cd0d66)) (q (w 0x1c0409081290736 0x19ac2bb8aa4812b 0x2f61cb87268157 0x260a063c5a10b49) (w 0x216450187091b9e 0x212c42488470582 0x1b3437686df0f1e 0x196416f8cbc819b)))) (q (q (q (w 0x2034501898313b6 0x13b4493410b8d9a 0x12e448c888d0da2 0x48e05589288243) (w 0x38e0718aa708cd 0x186c15e84e1121d 0x1404232891682ab 0x3045f18197112e)) (q (w 0x1a4013801d041e 0x7627981071082 0x13cc2838bfd124d 0x9c4808896804f) (w 0x1b646ae801d03c2 0x16f448e401d8506 0xd0c00b802791ca 0x154420811901de))) (w 0x247c2b6836f0022 0x4c48b81e703d2 0x245427984871242 0x2f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979599447),(2,871548476862200091065532547101),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,6235476935654773530676),(11,5403681534144712447973040620236335943445742880788723763836931267905096208116418232337),(13,126034243265919892595023877),(14,35727221605816435807936770450026897460),(19,32520864802539901227316514852070109881292185567268),(23,1121514519010779269),(25,9408956492908697215096),(27,66527433515093),(28,139649050722388),(32,1044962122310688903),(33,8560262142083443753095),(35,1035941177416278159),(38,995410428694569012),(40,1139459090075525184),(43,140203303690433),(47,812120101421584147895967621137),(49,178283314408939000453610389508),(59,1376296),(60,1031441424804364421),(63,9887945740058032709636),(68,66498484023084433015996549),(69,8301958166211403686042),(70,139103321989204),(71,9335092931775592849461),(72,8302025743849005637833),(73,98966516703364),(74,139101711269940),(75,4683326650489069047411050351887272877389676561),(76,127007486189734),(78,70427898945374174726889620),(79,9335079439123485098071),(82,76775497444674020832575662),(83,106114952658996),(84,139102516093015),(85,140204712845519),(88,140200685854877),(89,12544240884268099248157),(90,1144050657679908961),(92,7674732831760427630725),(94,7748786679394007250475964538011726),(97,9335174022962869764183),(98,7933059317379904643124),(99,68010268698603397404065844),(100,136352327270453),(102,11693429366128620427126433511567533167798162718748),(103,896314743211597958),(107,8376892688969767052955846304923657),(109,1044961022799651021),(113,462803294968578417144156475555498315390982),(115,876630),(116,102763306749625409194074141),(126,1117002668415320073),(127,16980385985),(128,9408979024651333394552),(130,968372886602547252),(133,7160265064088969734873261246718046),(137,4081523676618269334249033518881381549005717574),(138,136903627808969),(139,1843241),(144,4340881350169443610622839100776465),(145,9335020889028451876916),(146,9408654724793481027741),(147,68007944125088694094856325),(148,136355079856308),(149,711654509541335070),(150,1062963875161890992),(151,995397782700515474),(152,995397782834733202),(155,17114833145),(156,69521536531968039496376372),(157,139103724535895),(164,8301958157414907936913),(165,16980418780),(170,5132016671551718794408826940366900),(177,8228238736214193242252),(181,1040457422433755271),(191,9408839395470833492175),(196,2039873),(199,15495837029652341907482),(201,136903425425480),(211,8265145769249180598430),(212,103065280049201673126322246),(213,17114833101),(214,8377207144781434183289228743082071),(216,881489776809394436016918126660),(217,2596457943597154669239189496922132),(219,1013431976379195590),(220,59156568563266547544185103954687098884),(221,10773348923201055662084),(233,15101075601),(236,631425288690950867616863256628),(237,15638208713),(238,990910679572848773),(239,1026926830060708008),(245,121510062096436),(251,12953567411),(252,59489605696771159777096836939048624165),(253,136352864346199),(254,1116998822272155768),(255,12752167047),(256,16979255381),(257,77077507516120897991016607),(258,106115624247465),(259,14228562076),(260,2535593389368158013299577647177748),(262,136350717116481),(269,1769972931565568044),(272,1148545463831855273),(274,12483674284),(276,114852675792889671651303469),(277,107598678058756990325727277),(286,136352328220724),(289,10551960975468025610271),(291,115457138711704186634248239),(292,108203214755541699262930991),(295,16711950549),(296,124825649438156246720233486),(298,1031442526463664276),(299,107598678072269438676803657),(300,106114818891945),(301,128108607766600),(307,810733701343641633),(310,9335047913926496256052),(312,102266461061265),(315,12544348975606958465053),(322,3800484193329906098249),(323,8486403092796035375156),(326,99517480640660),(331,8458066897759923964227587458506773),(333,1031423832416821381),(340,70125077028004430244610182),(343,5132036482521614609740739795910812),(346,11275280437),(354,140202632241307),(355,1144052860663316671),(356,9408852906268775669905),(357,881448370804924730888380129353),(360,810733703222796349),(366,4706086069875033720009534223843460),(368,14905541226988472623148),(375,1139516820744904863),(376,140200686117036),(380,108203214782563847118823494),(382,562185022450950432141621636333024100147252),(383,12819202207),(390,2039977),(392,38388006895679902000398401),(394,8486371571450693091489),(397,123708011692189),(398,106114684649632),(401,80273342496835),(403,12618104422856315822147),(404,127006345150599),(405,108311694327940),(406,109411205955716),(407,116008275722372),(408,124804368744580),(411,127007486189744),(414,70125741290952663082532997),(415,15101075615),(416,309521886043736398337828888605),(418,1013428127752904905),(424,8560320698774204096645),(425,1031444175731146949),(429,136351521972276),(430,1026932878649892996),(431,125359158239381),(437,8052963399303364421297108674953220),(439,262474421489161483201370275844),(441,65970200685651656059639037635917889608),(442,262474119257666047147497807878),(452,1035941177416278150),(453,1044958823038181577),(454,1035945575865442438),(458,109960827576452),(468,810733704834072711),(475,8560262142083443769477),(477,139104127295679),(480,15053020595190753755202),(482,112709740839044),(484,448172077617814162800781205577),(485,113809252466820),(487,38388007003775089955758153),(488,120406322233476),(489,8376952117345392167870998744997950),(490,14093884498192089227295),(492,316950433490394291414177030221),(493,106390194929471083827011616),(497,139654620700759),(498,7748464846418299575002458082984054),(499,116561118437460),(500,124826313813702167562477630),(502,8486529200182671515712),(504,123708011520157),(505,1540284404713701407),(515,1062977069167222960),(516,316941969755201818707733561376),(517,130568047225458517709733902),(519,631418941461512557183219908808),(521,115457138711697587953852447),(524,1148538315798208669),(529,139103590424753),(531,10810269458237556883522),(533,14093889002893308944478),(538,1148557008570015937),(539,8560320667435773526149),(542,9150598490336890331256),(548,106390195064580721915592735),(551,102762974748767778006278212),(560,12544348986602209058845),(562,990910129817288852),(564,12544200349672429617172),(567,29910794278009209774775722931263012896),(568,119860794826885),(570,118209580007454),(577,8449626716386238996644),(579,1540282755513507910),(612,102762421346446116274118676),(613,16711868617),(619,8412471989218493407262),(620,2596457951153752739106110197637149),(625,1071980419862626473),(626,9335083944373252595860),(632,69218862422772157221511304),(637,9371981909726180876393),(642,520008283748476679030181297572125786964055),(644,940937193274485733610467500109),(645,16980418787),(647,2150173130585465956269840052797468),(648,574474001812039479451226366121),(649,13208413748962578186278),(653,139652406214782),(665,2039861),(667,9335115473968623616156),(670,21270102396309607776060446783033704480),(682,12618104421207048380447),(686,123708011520159),(689,99135754586078869688205317),(692,8302007728900270194847),(694,12618036868861905264647),(698,12618104422856315822099),(703,1139531116745236676),(706,8412688192242479177875),(712,115154907121677145612091424),(716,117660630065238),(717,9335034403677772824780),(720,1013429776953016372),(723,8302003224199252148276),(730,15436906723),(732,127006345175209),(736,968372884924825652),(737,995412629462950021),(739,140204713115768),(741,9335083949869669654692),(747,8302021240249378316448),(749,108205022599515166208704582),(750,8302007728900203085969),(751,123708011577501),(752,140202632167596),(770,140203706032305),(772,1040457421158785193),(773,99517749108905),(776,2596440612436604691931938643697696),(777,470471015927901549889426481225),(782,1035934029919436968),(783,70126147164364328548991125),(786,136902084034612),(788,140203236507817),(789,16980386011),(792,136350113235064),(794,115457138711704185628008527),(795,106390195055573523063570461),(796,8449599696438547423365),(797,139103590424748),(801,17114341521),(802,945839993337898944072457576479),(809,123158188204128),(810,116560313131125),(811,1135037413527748780),(814,314470321470415540720478142508),(816,1044958820420599941),(817,86871082803233),(826,1144045712428351662),(831,7932910669453532586036),(833,9150166094738910617687),(834,37480722203628425615786021),(842,35062649212482430412857364),(845,21270183528423902203044975291021099040),(849,2596457942085776020266374077382676),(853,129359564235807841105625138),(855,9408884439714182652111),(864,14430019716),(869,1008892084880941089),(880,136904768676053),(888,115457138711701986000478267),(894,1017933926738911410),(895,1144052860663316666),(904,7416370328337436999816),(913,1148555359034237121),(916,12953313437),(917,140202632290476),(929,136353669718105),(934,105565196853312),(935,1751936540138848260),(936,106114684551327),(937,1787969188669833225),(938,9372080965826292457557),(939,1751958533056086060),(940,1823994134176776196),(941,1842008532686258180),(942,9924825742699498405954),(943,32038858743756181790359570),(944,126035128849273411341033549),(945,17114833089),(946,99135643847059385736527913),(947,9408979025751919280321),(948,1139534965237235890),(949,8523409190731657134287),(950,257518127491198472072242298888),(951,1148557008301646014),(952,1013428677710028960),(954,14352044320389790793794),(955,3252501),(956,871548477969045275582340005917),(959,106390084357094682296754208),(960,8560320691626036068485),(961,9335065929974743187604),(962,3547417),(964,3416349),(965,106115691356337),(966,3547421),(967,38388007003775639510253630),(968,3547423),(970,31133566520766339901628454),(971,2040039),(973,1535775853592608776),(974,8191327264453851922564),(975,14499618272979467206722),(976,810735353900073012),(977,138552894587004),(978,1819512527466643500),(979,33551602663459632861003820),(980,14942340130748496445506),(981,812125239614630480494455209992),(983,137454121795765),(984,3416373),(986,940873120095352198416701169733),(987,62871263824369476659413128),(988,4361203391989789400602839052197981),(991,14093884498193632993367),(993,9371648620262064889941),(994,103372566222737596700352597),(995,39382618891470494255621747568169001028),(996,80273342496875),(997,7896071221203576725568),(1000,1008926177124515936),(1001,1116978477548609557),(1002,1144006670839177256),(1003,756685010740740136),(1004,1026900988382969956),(1005,14610298737421724516418),(1006,900800198816596040),(1007,954843394345042004),(1008,864771401797632064),(1009,1134987379439861884),(1010,262470492148165809933201719312),(1013,3514711),(1014,995412079304810661),(1016,1482916),(1018,3800484190580992712740),(1020,27808540860936797768810504),(1022,12147990675),(1024,1143994578694602878),(1025,1148555359906676908),(1026,1148541614802854033),(1027,15369412777),(1028,963850593599782998),(1029,1035908187637710950),(1033,8560158537849054044293),(1034,3514721),(1035,7121253947806525145140),(1037,1044962122512515238),(1038,12147990661),(1039,3449189),(1040,3481957),(1041,292188911588520834529724375060),(1042,3383655),(1043,106114952101929),(1044,3481959),(1045,2040033),(1047,269902968788186869195566759980),(1048,1540287703248609299),(1051,1008886589873487968),(1053,954875284611965077),(1054,972894623742074901),(1055,17114579116),(1056,810728206269186100),(1057,657604719426961424),(1058,117658348593286),(1061,38388007003775639376035900),(1062,314474552120375782775898505247),(1065,569506825968900248744447778868),(1066,38690090862208159234842697),(1068,3416445),(1073,1044962122311090348),(1074,1121512861286957129),(1079,574473699433001609407595872390),(1080,1135026966690889852),(1081,702640711069343772),(1082,1139533859148005463),(1083,9408843898519966613556),(1086,9335065928324669931654),(1092,314470019275912684101863923791),(1094,1139528365549494324),(1097,959366238378991749),(1102,1031448024021803144),(1110,139103724937380),(1113,972894630655205523),(1114,841837009926003066741935742996),(1119,711649014467035166),(1129,87971467518092),(1130,12987084341976316436511),(1131,1148545462221480112),(1132,8458022326779689468425633375223844),(1133,1117012568181407864),(1134,70126147164364328548991108),(1135,140200685936800),(1136,968391031363379333),(1137,70126220951341722898866310),(1138,8449599694789079015572),(1139,8560081978854747472005),(1141,1148557009174143191),(1142,881448370657337264749968695332),(1143,117661570236615),(1146,2576158208575276859684587399536660),(1147,1148541615004549255),(1152,12953297041),(1153,59489605733910268203474826212166672452),(1154,110512261349521),(1161,8523422693281852891271),(1169,2150170653798176453410861072367660),(1182,140204712927391),(1186,125358553636981),(1188,127008962617540),(1190,1148547662855143593),(1191,981897982156111924),(1192,8412616104406569263134),(1194,1144052852475240513),(1195,1540297599323136085),(1196,12618144960200697258015),(1198,140203236532383),(1199,138553766912117),(1201,1013431976714764495),(1208,940873120095352198417305010221),(1217,14093884498194371297374),(1224,106115624075409),(1225,8302030241949530955840),(1231,4706088545150464936051577227116678),(1232,1035942826683719814),(1238,60819442221795472743220150319228502086),(1243,1376377),(1248,905329639316062343),(1249,1044941227764793508),(1250,140202833617053),(1251,1044962122310926471),(1252,17114341545),(1256,954873080286290009),(1257,314474552969101674194794111049),(1258,99517413433477),(1259,810734800855269409),(1260,99517144998021),(1261,115457138711705835902058558),(1262,12953575596),(1263,316951037731911640797694902301),(1264,8302003224201265709204),(1265,8523409190731657060548),(1266,3416421),(1267,3383639),(1268,1062963873215545519),(1270,7748727258272121534191877189279775),(1271,21270183535851542844599138460688384032),(1272,2596457951153199336783898911285280),(1273,1071984270166614182),(1274,1148541614803321039),(1276,125356406153333),(1277,1544783052847349768),(1278,8412616116501197168692),(1279,1116958686137999445),(1280,1581216),(1281,3383679),(1282,314474553190408551085539557407),(1283,7969952822025367494789),(1285,8006751685094735937577),(1286,115759370139584047006679128),(1287,17114833116),(1288,125909249401001),(1290,274854729019115366590001463342),(1291,1013431976714764489),(1292,792726454156722311),(1293,21270224100671354684636769964616515616),(1294,103669669072943054303297556),(1295,140203370487985),(1296,136351589646456),(1297,1139534415213011077),(1298,8560302678878136615108),(1299,3416405),(1300,69521536604025633131798580),(1301,21270041497080665636292930020198367264),(1303,3449173),(1304,1139538264174731440),(1305,8117540287063797637321),(1306,140200686035079),(1307,16711876809),(1308,139646433239129),(1309,7969952819276588228756),(1310,8744801640962185265288),(1311,123155973701728),(1312,262470492037476332793191841836),(1313,118760678555720),(1314,1144000075715485717),(1315,14295670931),(1316,8560302678878136598664),(1317,12953567401),(1318,1148522920488018068),(1319,990910679707459732),(1320,316950433342788808128879845408),(1321,8523409190730717003911),(1322,139102986313897),(1323,8080646798916378140820),(1324,1482900),(1325,9371981942711529709673),(1326,105015844151461),(1327,1116972980930379896),(1329,2924885),(1330,1035925232349929606),(1331,3514709),(1332,117110136520861),(1333,17114325164),(1335,3449209),(1336,1139536612960837796),(1340,140203236073608),(1341,8486529193585601749044),(1343,1071984268623323333),(1344,107598678058758090038738980),(1345,8560158544446727987336),(1346,125907236135081),(1347,990910679572979859),(1348,16644374581),(1349,12618117935304868028486),(1350,1044941227764793480),(1351,905329639316308104),(1352,316949224343213745701196062802),(1353,14020097521897922011165),(1355,8560320698775009566884),(1356,16711852233),(1357,2535603289261842429467073706270749),(1358,3449175),(1359,3137879),(1361,21269757543346214365297005674597974024),(1364,68626101373402802420495594263434428503),(1365,21270183535851542438757256940415844384),(1366,66498890031626628566843541),(1367,13909241388478532583441),(1369,21270224100671354205007912149505785888),(1370,140203236565161),(1371,8412616123095850721344),(1372,8302021239699488014492),(1373,1044947826982125741),(1374,130857454665901),(1375,103670111835338168452448288),(1376,9298230997419579539660),(1377,140204578291884),(1378,3514697),(1379,106114684543133),(1380,38689980096169276273737759),(1382,703177750965524787600768081940),(1384,1031438677635891369),(1385,1135030266232430748),(1386,15369412781),(1387,2576175539736011340464121482543136),(1388,1032496700494722392713417367620),(1389,75566055071195379098968221),(1390,106390195055573522459525152),(1391,1139538264443338916),(1392,981902929958609095),(1393,900805693085909013),(1394,12148162693),(1395,3481929),(1396,1044962122311000230),(1397,105563586043937),(1398,14362591365),(1399,1035950524204638342),(1401,14093889002892771942487),(1402,287229897655069168270947024904),(1403,3449113),(1404,137451705688218),(1406,8560320698775009263749),(1407,316941969976567255590391824416),(1408,1044962122311188615),(1409,1126026915805282482),(1411,137454121820307),(1412,1040437078246555688),(1413,38388006895680449608409117),(1414,972895731307806868),(1415,139104060448981),(1416,1139547609218220119),(1417,103065612158155590640083004),(1418,130857454641328),(1419,1031442526463713481),(1420,16711950537),(1421,1062973220607885481),(1422,136904768757975),(1423,1013428677844263072),(1424,1130533264211607716),(1425,116558702747780),(1426,2040037),(1427,1062977070509400240),(1428,16711950551),(1430,1855564965998755848),(1431,106114818818207),(1432,77077544414117043620905126),(1434,102763306749625409193877524),(1435,1148539962448511135),(1436,564565947767651436614695223428),(1438,1040453574143418569),(1439,2150128559605231334346751075393563),(1440,107901352330105554903859260),(1442,115457138711705833821421599),(1444,47522051017481406482645614444041871364),(1445,1482885),(1447,14020097521899533074524),(1448,12148162581),(1449,10330573013988818427912),(1450,136353871331448),(1451,1148555359034204353),(1453,1950107019310694408),(1454,1035932379846656168),(1455,16845807764),(1456,1040457422366900393),(1457,1040442027794571400),(1458,77077839584549018143350918),(1459,139102516584605),(1460,841875697950393032850553847876),(1462,125355601207437),(1463,990910679573217413),(1464,1013431426018943123),(1465,140200686010534),(1466,13208332683068834390054),(1467,12147826821),(1468,13208364209366677250121),(1469,16980590821),(1470,140204712829085),(1471,9408911461310067622054),(1473,140204511650014),(1475,64381941429492603098791988),(1476,1031423832416747653),(1477,16040476847),(1480,1148555359436939483),(1481,16711868629),(1485,38388006855147505152696351),(1486,1139536064815734952),(1487,140200685994143),(1488,17114341552),(1489,64079746868077093224218708),(1490,871548476862213607912533917727),(1491,136353871233054),(1492,1144034165945630846),(1493,1139528917520589001),(1496,2040009),(1497,77078171589914098054824056),(1499,991273),(1501,981897982156210240),(1502,12101519022650443767849),(1504,1148524019664027807),(1505,115457138711701986000461855),(1506,118210385412126),(1508,3137817),(1509,14130629332913497563162),(1511,269902967459890680502558244892),(1512,63477776523861256272513163484692340768),(1513,71335183659928803625992256),(1515,999917878962176135),(1516,136354877857879),(1517,12953452607),(1519,1148545463832150192),(1520,107598678076773038438522948),(1521,108312969494662),(1522,12101532540045925842961),(1523,1148555359436914878),(1524,76170185763930494244798588),(1526,1135012667871666273),(1528,623989487689483388551901184148),(1532,7637744768021773295756),(1534,16980345006),(1536,17114579137),(1538,12953452719),(1539,12953452703),(1540,21269757543346214365297005674463756296),(1541,17114833118),(1543,14295670941),(1544,1117012568382709880),(1545,68916741670855888258367620),(1546,4464535454786058362900),(1548,9372080983420290474079),(1552,2576175539736011340464119670374431),(1553,16711934167),(1554,139103590490305),(1556,122408425186410819356295234),(1557,13355860100),(1558,119688342092277903713206338),(1560,106390195055573523063545888),(1561,21104030021517404974869058380454166548),(1562,106390084249006641569603613),(1563,12953534641),(1565,8154415732221310812292),(1566,105565196853300),(1567,959366236432547868),(1569,564555368375268550273622294676),(1570,7674633752568625479820),(1571,959376134184804486),(1572,12987084341976450539537),(1573,70125667467949770584162437),(1574,574473094970082798742581878982),(1578,124826313813717562738720830),(1579,1013431976714756297),(1581,115457138711705835902189662),(1582,9408974512256620175567),(1583,140204511314095),(1585,65894058146376852752597022),(1586,8117540287063193264261),(1587,136904230756437),(1588,12544348968460132958237),(1589,107599010100150317097787465),(1590,136352864411737),(1593,7674638256168252850309),(1594,874024357973937155575280009304),(1596,8560104498502151766149),(1597,255046177048825345263880806473),(1598,14966915271),(1599,119859250970779),(1600,1013431976714305681),(1601,2576175540340953888138649257287712),(1602,74960817064825511073480744),(1604,930969599633477189230060568649),(1605,139105000005852),(1606,17114341536),(1607,125906229469332),(1609,140203236270257),(1611,1044962122512015495),(1612,12618036868861905264713),(1613,15237474527328661594185),(1614,13023932792477925957714),(1615,2596440612436604691930289309106208),(1616,140202833731774),(1617,70126147096801536703266948),(1618,124809201172684),(1620,16980345005),(1621,1482899),(1622,2596462895357311828775237493342240),(1623,8449581680390569533588),(1625,174244678830568306901487189053811697385501),(1627,1139538263033618577),(1628,174245343444566197243692767160099404218400),(1631,31133566511758590756855849),(1632,1044961022799421613),(1635,115457138711705834291388478),(1638,972894631594926228),(1639,140202632405182),(1640,108207678930658481849253958),(1642,1139541011276013700),(1643,8560262141533687939208),(1644,106390194929471084095537183),(1645,1148541614467653792),(1647,990910679572709523),(1648,15101075613),(1649,9408852908469007302810),(1650,1121519466880598216),(1651,16711876777),(1653,17114833125),(1654,9335047902374241239068),(1656,129757943029936),(1657,7261830582517546880699940540317702),(1658,1062977070777794597),(1660,9150634525732254580777),(1662,569519521424225367597751271558),(1666,1139534415213011140),(1668,1139536612960837765),(1669,8523301078498788278405),(1671,9408654726441876037777),(1672,1121519466746282071),(1673,591805464962424588981524570308),(1674,7261830582517546880698291272876038),(1675,127008962560169),(1676,117110136406173),(1677,1376321),(1679,139104932593728),(1680,871548476862227118710610714641),(1681,16980476131),(1682,15827878424078424137813),(1683,21270183535851542438757254739848855581),(1684,127006345150633),(1685,8560329674633686073476),(1687,9371972933313453039716),(1689,1013431976714739913),(1690,9371972902526926135401),(1691,12618036865563303231561),(1695,1144031963700273247),(1699,945889557894546081318735372319),(1701,1022438075987951764),(1702,16712015912),(1703,19948973304261589441044484),(1704,130857387729065),(1705,1071984268623061157),(1707,262470492037476332790507159556),(1708,869299193499590801),(1709,1044931881915957381),(1710,16644473000),(1711,136353669652553),(1714,1139548710005153988),(1715,65289669010057028514783365),(1717,12618144951954360123423),(1722,314471832221852688234670448660),(1724,1035932380047982760),(1725,1135012667871715449),(1726,1843368),(1727,70126147164368727669645445),(1728,114852675801898521180602428),(1729,2251609936497299083896645445173292),(1731,15237474524030059561033),(1734,1139536613296603300),(1735,8302030215556687446044),(1736,139647909871668),(1737,140204712902849),(1738,140204511576257),(1741,129757876101316),(1742,16644571189),(1743,1040457422299799716),(1744,9224371942087004766260),(1745,8191165085937522180148),(1749,12953452716),(1750,12953419945),(1751,12953493673),(1752,71637415128336662732808358),(1754,9335169515514951745656),(1755,8377209640308069960310094444560471),(1757,4665511347147453021144332090482857),(1758,8301998718401944019081),(1759,9224227818652189425818),(1760,905329639316308103),(1763,9372022476213258363054),(1765,716158111652544540),(1768,136348301197342),(1776,434217),(1777,140204712976577),(1780,1139538263033782441),(1781,12886376569),(1782,8412724196295184293984),(1783,70126220964852521780977798),(1787,106114818867366),(1788,869294245831581862),(1790,8560329686729857687688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc0758019004d 0x19c0d788410232 0x2a3c1088d5b009e 0x1f6c3138777002e) (w 0x34841fd84f3122a 0x121c2c9858f07b6 0x1e144f289e7102a 0x245c22586a508aa)) (q (w 0x21444248847109e 0x244436f80131522 0x29c368827f1242 0x5e670891b0266) (w 0x239400ccdb10d25 0x19c420845b01de 0x348420e84f3122a 0x246c0b385930b1e))) (q (q (w 0x85c0c688b919c2 0x9e2f6827f1ab6 0x36dc49482f70349 0x23940818a7b1a52) (w 0x17b4149845b01de 0x3ae2c480c51232 0x1b410a82fd10a5 0x24642f680eb1082)) (q (w 0x37bc4fe40eb818a 0x3142f680eb050e 0x56e64b82fc81d7 0xa1c0338a8f1879) (w 0x31448c85ed02b6 0x29ec48989fc82b7 0x13c2075c0eb02b6 0x24a20adc06706f6)))) (q (q (q (w 0x9fc3468d470cd6 0x27bc48f863d0ba2 0x2b241b086a11036 0x63445c83f30a96) (w 0x17b40b386bb1bd6 0x31448c87450da2 0x29ec04c89fc82eb 0x14bc28e894f02ea)) (q (w 0x280c07584f3009a 0x1363a2880d13ce 0x245a075c06d086d 0x2b2446a844d009a) (w 0x3bc23e404d897a 0x13fc48b834d08b6 0x41c48c804d09e6 0x249c2f680eb1082))) (q (q (w 0x9c48b404d812a 0x24a42a8810b0efe 0x22e40b38a7b00ae 0x66c48d84bd031a) (w 0x370402640278bda 0x66c48d80af004e 0x254493818d1172 0x13fc2268ac8804f)) (q (w 0x3ae0e08dac809b 0x50435689dd1b7d 0x3bc4728483150a 0x506149834d08b6) (w 0x245c02681071231 0x86403688410282 0x7a453d827f01d6 0x249c01381e703c2))))) (q (q (q (q (w 0x246c0c688b9012a 0xaa2013c5ed0336 0x7a413f8b6102d6 0x1b6c013828713fa) (w 0x357405785ed0dba 0x5a075cdeb0db2 0x249c35d874514a2 0x246444686d10a96)) (q (w 0x15446d14141897a 0x1cfc091416b8a7e 0x243c6738d1a8247 0x2e1a0bac6d9014e) (w 0x14844a741a581ea 0x8be1ac86c08427 0x115c36f89f908f6 0x5544934245818a))) (q (q (w 0x41445c4155869a 0x1a3432c89830aa2 0x246c49282810c36 0x21e40aa8b4f0c7a) (w 0x245415f8be511e2 0x2494062834d06b2 0x7ac279833302ea 0xb4448741059236)) (q (w 0x154445c81910316 0x37aa0aac1670b1e 0xa40aa80c10506 0x2f941ae88790046) (w 0x212c199873f071e 0xd3c2e04029897a 0x37aa060c915021e 0x22e405180b90322)))) (q (q (q (w 0x225c0be858f0aa2 0xa4493853104da 0xe3c5f2835d10f2 0x13cc0f581050182) (w 0x280c4248859018a 0x213c40a8ac5108e 0x246c25e873f048a 0xccc0ba89250d9a)) (q (w 0x5f40664029949e 0x2e62a88cd88147 0x11fc27980c188ea 0x91442788150052) (w 0x1b3448d84bd0e7e 0x15a2014c175124a 0x8bc4f04105832a 0x924392415588ae))) (q (q (w 0x16c431f865d1482 0x24844888155123a 0x211c50188250dda 0x1ce436686bb0dbe) (w 0x31422b8783124e 0x30da0aac175124a 0x169c347827f062a 0x5542ab8c5b0cb2)) (q (w 0x2d3c31e81051172 0xb6c42c8a03121e 0x212442382d1059e 0x1b3406286df1096) (w 0x1e0c49387390d76 0xfe444b8175124a 0x41622b876b123e 0x41425f83451229)))))) (q (q (q (q (q (w 0x7ac2928515129e 0xa40ba892509e6 0x333422b847908ae 0x2054060402988ae) (w 0x1b3435d86df109e 0x246c49384bd0e7e 0x31427985210a5a 0x28a060c175124a)) (q (w 0x213c40a858f030e 0x1b3425e86bb0dbe 0xb4c17540a38e7e 0x316c12686f11482) (w 0x1ea43de86ed0e4e 0x5560ce87b6820b 0x2ab20c5c10f0349 0xa422b818b0182))) (q (q (w 0x7ae28380a28183 0x29bc36f8a7113f1 0x11dc27980b91022 0x24c45c802d0056) (w 0xa43668457021a 0x4cc6ae873f097a 0x31433f81eb124e 0x8be4908175124a)) (q (w 0xa4117818b112d 0x91628e8ada845f 0x253a004c0090751 0x21e2125c55f0aca) (w 0x1aec0aa86df155e 0x9400f840d122a 0x1e7424a8345124e 0x35746f5808d020e)))) (q (q (q (w 0x31422b846302d2 0x4cc00480d5124a 0x148c063408d88ea 0x359a063c739124e) (w 0x2b842168093005a 0x31c04684bf122a 0x5d449286cd129e 0x8bc48d824b0052)) (q (w 0x4cc55c81330182 0x692046c22f1236 0x92c046889717ae 0xa4060822f1236) (w 0xd64684402988ae 0x204453786df13f2 0x1cfc36680c5092e 0x131449284c11236))) (q (q (w 0x107400e408d8052 0x37ac39f84490172 0x249c35d86de803b 0x236408808d14de) (w 0x41c0878841003a 0x1cfc36680c5092e 0x246c26289251aba 0x7645c80290982)) (q (w 0x3122060cb5b1031 0x742a88879011a 0x43c08688411172 0x245424b8d5d020e) (w 0x1cfc36680c50986 0x131449284c11236 0x1aec6c0401d8052 0x22e400e88168053))))) (q (q (q (q (w 0x59c2d3891b02e6 0x169c48d817d112e 0x283c493408d82ce 0x13cc00e89290a0e) (w 0x18a46ae40c7912e 0x169422086d91342 0x13042b381b717ae 0x29c00e892908ae)) (q (w 0x5d61ac846482ab 0x333a117c01d1b41 0x24a437c894f05ee 0x1caa117c22f003a) (w 0x43408388410112 0x24a4117810f034a 0x21c0a74089803a 0x123c23f4087832e))) (q (q (w 0x10a402e8c090666 0x1d1425e808710f2 0x14fc43b8b7d124e 0x31404681551236) (w 0x62c053801d1252 0xd1c0d2847e810f 0x21c48a810f0986 0x246c063808910ee)) (q (w 0x13cc00e892902aa 0x22628a8212810f 0xd3c36040c782aa 0x86433d85cc82ab) (w 0x323c30d801f005a 0x17bc36f418b8386 0x696367897d128a 0x1b7a109c1811a4d)))) (q (q (q (w 0xe04580422f8bf6 0x181c2d98cc08497 0x9862d981cb11ba 0x2e22132c1cb0549) (w 0xa260e683510c3e 0x1f8c4008311106d 0x2c043ef88090fc2 0xa2c2d982891856)) (q (w 0x7c44e342a99956 0xcac2e242c38b66 0x16cc14482c30c8e 0xaa417eccab0516) (w 0x1f5c15d8a5e8553 0x7c414483038fc2 0xaa41b085e71a2e 0xaa6655828b0b66))) (q (q (w 0x9843f189dd0651 0x16cc14582891956 0x156c27f8c1484c3 0x200441b88bf01aa) (w 0x29643ef880914be 0x32ac61585e703e2 0x9842d9828b0512 0x3052130c2a905fa)) (q (w 0x21c42a484ff16a2 0x200441b849f00a2 0xf1440483d114be 0xca414483cb0fbe) (w 0xa2c2d9830f05ea 0x7c418140519956 0xa2461585e71a2e 0x144655828b0b66))))))) (q (q (q (q (q (q (w 0xa24196405184c2 0x16cc2f285e303e2 0x9863328cab0516 0xb430f824b0655) (w 0x16cc0e582650b92 0x142132ccab0516 0xb0c69586e31afa 0x16cc14482611956)) (q (w 0x199c47740518516 0x172457e832a84c3 0x1b8c15f8a5e8553 0x73468b82c38fae) (w 0x9842f381f10552 0x98602885b31956 0x7c419681cd0551 0x32ac2d985e50bc6))) (q (q (w 0x34ac161405180a2 0x144130824b06a2 0xb0a028ccab0b66 0xaa40e2824b839a) (w 0x2c02130c5b31956 0x199c00342a9870a 0x1722161c32b06ae 0x89437e82c30496)) (q (w 0x345c2f181ef04ca 0x984655828b0bce 0x7be2d980510552 0xd5c00386fd10c5) (w 0x99419681cd0b92 0xaa41308cab0516 0x1440f783830b66 0x7be22e876880a3)))) (q (q (q (w 0x259a028c60300a1 0x7ec4ca84ab097e 0x98656a89dc8497 0x172a132c1711121) (w 0xd4c2e242a98396 0x261410089948587 0x245c230889685fb 0x14740044303924e)) (q (w 0xc4e22c847b08ee 0x177218ac2c1179d 0x1fb4456431f833a 0x23ca192c6471b36) (w 0x1b3c4d643298c52 0x159c0cc8c808677 0xd0e02888ca8333 0x1cda071c0e308d1))) (q (q (w 0xd5e375869f19a2 0xd66663824d18b5 0xd7628a852111b5 0x1fa1bec6bf13fd) (w 0x3e43c0407f8466 0x95e36482568467 0x2421c0c6f90e45 0x131c4f14091898e)) (q (w 0x5fe2bb817e870b 0xa2122c4590489 0x404740298e72 0xe1e2fd87aa811f) (w 0x23b2165c6c90595 0x18b418a43978d92 0xe6e31787a6862b 0x6ca1d4c65b1111))))) (q (q (q (q (w 0xd8c20441b38932 0xefe19c88d8877b 0xdaa109c7490425 0x1b544f64327864e) (w 0xfee36384d886d7 0x2aa2204c4991a49 0x1b5c282442d8daa 0x35e03080d6886f)) (q (w 0x4120d6c6d50359 0x17bc46441058856 0x17bc4d8442b9196 0x2c4c59a44439376) (w 0x201c6be44498a1a 0x27740de89c28897 0x110c228ca4b03d2 0x2a7c4ab44438bda))) (q (q (w 0xb7c22ac55b168a 0x11442ae8a4b0856 0x35f42f682010886 0x118622580370dba) (w 0x4246fe806d1a55 0x24bc22a88bb0206 0x24dc2dc85fb05be 0x112c230894107da)) (q (w 0x1b746be85ed0402 0x200a225c2bd006e 0xb40c586ad150a 0x1f841f68b890512) (w 0xc2408181090b72 0x62e14585ed0ade 0xfb40f38845191d 0xa2614585b9055a)))) (q (q (q (w 0xfb42fa864b17a5 0x9d41088b091272 0x62c1448a6b037a 0x35f408b85ed1286) (w 0xbdc1308a5a8317 0x62c144c5ed08a2 0x120423182bd0896 0x62c1028d7d006e)) (q (w 0xdc23184810896 0x253a0c5c2bd1afa 0x28a413f88d715a2 0x34a2102c5ed050e) (w 0x29ea225c2f70f8a 0x1fa44f3844b040a 0x24a44e283030702 0xdc23186d1056e))) (q (q (w 0x62c6be849d0402 0x62c15b8138840b 0x351c45c444b840a 0x1fa44f38a030aba) (w 0x118c1f882b70606 0x62c36e849d0402 0x8161028d7d006e 0x812181c2931a51)) (q (w 0x35f42258d510cb2 0x110413f8018840b 0x666be85ed13fa 0x112c10281e9056e) (w 0x1d340c580371afa 0x34a20c5c2bd0316 0xd244a4420593ba 0x115637c8b908897)))))) (q (q (q (q (q (w 0x2c9a21bc553086d 0x242a230c64b04ea 0x2b02232c9b10bfa 0x25544a1446794fe) (w 0x11b66498bde88d7 0x1ab456182530bc9 0x24c40c5893288f7 0x159c5eb4483927e)) (q (w 0x12760778cde891b 0x258a25cc4471889 0x10144c144d98aca 0xff44c144038806) (w 0x284411243ff87fe 0x2c72270c6b50522 0x5fc2d544e78c46 0x113450e8d3682ff))) (q (q (w 0x45c186890a89d3 0xebc1f78c4c89db 0xb2626982c889eb 0x1c42269c06d11cd) (w 0x62c4e544fd810a 0x201c221450589da 0x1dc4a089270887 0xdc15f82bd056e)) (q (w 0xad4493451f9396 0x14b60e382188a57 0x141628f850518cd 0x14aa28fc2bf1215) (w 0x11942fb89bb00a2 0x11c41d844659216 0xe3c6be84d488e3 0x2652295c1f508c6)))) (q (q (q (w 0x14ae29582bf0dca 0xa229ac1e91519 0x21644f286410456 0x212c09a80cc8457) (w 0x29bc27b818f0b1e 0x1524251884f102a 0x63e2a48358826b 0x357448f827f1299)) (q (w 0x29bc31e86df0d9e 0x1aec36c881118ea 0x275c2c74539814e 0x21e22abc53f0af6) (w 0x7449484290c86 0x21c3a2808d0b2a 0x20ba2b4c0a7097a 0xf743d488390676))) (q (q (w 0x248438687090462 0x1aec062801d1222 0x8c417b83568463 0x209408688b90a8a) (w 0x1b7c424884710b2 0x125448f83610d9e 0x15a448a84c3167a 0x155c2c7859507fa)) (q (w 0x31422b8087097a 0x1aec046801d1252 0x1d1429c80a70e8a 0x29c0628087097a) (w 0x24a2046c01d1252 0x234493801d1bc6 0x20542ab8d928463 0x247c36786df109e))))) (q (q (q (q (w 0x31404384bd0462 0x249c00e8929014e 0xabc3894087811a 0x1d9c21a857104da) (w 0x7449486f316fa 0x48c1368a0e818b 0x249c06289f9010e 0x29c00e8929011a)) (q (w 0x1b5c3528112810f 0x32246c38846811b 0x1aec36784bf0e8a 0x316240888d124e) (w 0x1e7c3a984250741 0x3140468833106a 0x24842a485470a82 0x20941b485f51222))) (q (q (w 0x279c418884f158a 0x12fc3a28c89108e 0x223449386bb0d9e 0x211c4f38a8b0902) (w 0x12fc36787451912 0x223449386bb06d2 0xd5423f408d8902 0x44e5c58b5c818b)) (q (w 0x312a091c27b04e1 0x8454b423180da 0x2a8a136c6b31946 0x28aa138c41f06c6) (w 0x189213dc54108a6 0x342a053c6d9014e 0x1b3405e42af837e 0xd5e2a487390dda)))) (q (q (q (w 0x1ad4471806d1081 0x17b469481090a6a 0x1aec24086df1aba 0x29c492813b124e) (w 0x1ea441c83568743 0x213c501881517a2 0x22e408183a1108e 0x1b342e789111242)) (q (w 0x29c49287390dda 0x4ec493850309ee 0x1ea441c80bc86af 0x213c501881517a2) (w 0x4421fec549108e 0x14d435a82930082 0x1b7c6ae85ed1a52 0xb7c1ab815107fa))) (q (q (w 0x12ac24086cd0b9e 0x243c39c86ed0d76 0x24440538925057a 0x249c28184f71242) (w 0xe4c1ba40418276 0x5641f984010076 0x22e417a83568077 0x2a7440a85930076)) (q (w 0x21b4434886b0f22 0x140c02087270f1e 0x12ac36685cf09ee 0x243c2a487390dda) (w 0x249409d8927057a 0x357201dc921014e 0x28c2c785ed0216 0x1ce425589210076)))))))) (q (q (q (q (q (q (q (w 0x29c492813b124e 0xc0c6ae403b8a92 0x10617a80a70742 0x1aec5a783150e19) (w 0x121a085c7390dda 0x140c50a83038806 0x63c663810b09ee 0x21644f38a030f7e)) (q (w 0x22e40208849108e 0x243c01d817d02e6 0x24444908549057a 0x1ce425586cd0b9e) (w 0x29c492813b124e 0x280c181403b9252 0x249c255884713ce 0x29c49285590276))) (q (q (w 0xe9c28882048083 0x6440d81c116c2 0x37ac0f485351386 0x10436f85ed1afa) (w 0x120436683f90112 0x249c39c86bb0956 0x24940c589170276 0x2ba42704041814e)) (q (w 0x640e085b3040a 0x1b3436f8deb1386 0x29c49287390d76 0xb4200cc1e90c1e) (w 0x18fc4a78029048a 0x243c17087a907ae 0x247429f88b90aba 0x2bcc6a38725044e)))) (q (q (q (w 0x199c11284e11306 0xa444f98ae90cb2 0x244449086b10d6a 0x10439c86ed0d9a) (w 0x212442c81e90c1e 0x644238a0313ce 0x4ec493818b122e 0xa605389250956)) (q (w 0x22e2020c0a70479 0xa4020855d0c8a 0x7a400c88471406 0x4ec49387390956) (w 0x246c6be80a7124a 0x210200cc9290076 0x9fc0838d5b021e 0x24646f5860f03d2))) (q (q (w 0x357405389250032 0x183c1084019814e 0x37aa014c1e904ea 0xee420829316e6) (w 0x29e40538925007e 0x640f48029037e 0x19cc63e87368053 0x1ad414882251662)) (q (w 0xa45358d290d62 0xea014c1e90032 0x18544898221055e 0x29c4928ab50052) (w 0x29c6ae81e90032 0x1b3c2598c888033 0x107c2c940298d7e 0x106053835a8077))))) (q (q (q (q (w 0x140c2c583dd0e11 0x7841fc80ac8113 0x24143f280bf03ce 0x2b620e80af00de) (w 0x29ec1a68a850639 0x9fc0568879002e 0x10448789111242 0x247c42a891502a2)) (q (w 0x223449386bb0032 0x357405389250902 0x13448b8a5107b6 0x12f40b985930d9e) (w 0x225c2a58019123e 0x223449388d50a0e 0x5e05389250902 0x65c43c80270281))) (q (q (w 0x141c48a8897002e 0x35740b988d510aa 0x243c00c891f0d9e 0x249c35d854b0082) (w 0x29c4928481111a 0x249407581a0802f 0x13c2013c879014e 0x24a2037c44500de)) (q (w 0x1bc3df802711be 0xfcc48b83610ba2 0x17dc53d88f1009a 0x29bc64486df122a) (w 0x203440889e71406 0x223449386bb002e 0x6448f86cf0902 0x12f42c48041121e)))) (q (q (q (w 0x5e0a880a7124a 0x5ac04a8d211229 0x249425e8041124e 0x2804487406f814e) (w 0x29bc64440ad8082 0x2542c789151022 0x247c367892702d6 0x21c32a84bd0032)) (q (w 0x10448780171232 0x2b40b380a7124a 0x17b4222869281d7 0x322436f8283122a) (w 0x11bc408863d14de 0x6448f86cf0b1e 0x29c4928655097a 0x225c28080eb02ce))) (q (q (w 0x21c48b80ad032e 0x10448780171232 0x1544321892881d7 0x3ac020890f10f2) (w 0x9c36f40eb90f2 0x162400c891f0d9e 0x21c32a8151097a 0x10448780171232)) (q (w 0x2bc05680a7124a 0x7646ca402781d6 0x245449486270217 0x10a429f855111e2) (w 0x16542c78827083a 0x213c40a806f09fe 0x2b40b380eb004e 0x5c48c8087122e)))))) (q (q (q (q (q (w 0x249425e8041121e 0x9e23a8017814e 0x24642a4810b1251 0x10742c7853f004e) (w 0x141c25e81670b2a 0x63444b8095124e 0x10448780171172 0x29c492884f102a)) (q (w 0x245a013c0a70252 0x4842ca80870a02 0x9c48a82870852 0x6440c68879112e) (w 0x104487801902ce 0x22e40538925097a 0x9e4278815002e 0x2492037c549102d))) (q (q (w 0x6448f80a7011a 0x2b60868918811b 0x23600b88b9011a 0x3ae08180110f41) (w 0x18d449488df1ab9 0xdbc1e084850d42 0x15b42ba80eb0eb6 0x247c36789111242)) (q (w 0x12f4020890f0032 0x280c4f380a7124a 0x13dc2818027108e 0x25449380171172) (w 0x225c037808d122a 0x22e4020890f0a0e 0x245404a8927002e 0x9e45e0406f811a)))) (q (q (q (w 0x14fc2a489290e56 0x5c45c8041121e 0x2c41334027804e 0x4d2058c041121e) (w 0x2243868105086e 0x244449083ff0dda 0x10400c891f0d9e 0x279c4248859002e)) (q (w 0x249c35d88471406 0x162c0468915012a 0x249425e884f102a 0x2c4494408d814e) (w 0x1bc013858f011a 0x22e40538925097a 0x2b44278815002e 0x245a013c0171172))) (q (q (w 0x223448a80870052 0x247c0538925012a 0x9c020890f0032 0x21e036852c80df) (w 0x9fc04381031081 0x29ec2f68c89122a 0x1b7c2fb88f10212 0x12f403789270d76)) (q (w 0x6448f80270d9e 0x5c45c80a7124a 0x36aa00bc041121e 0x9fc2f6828708c2) (w 0x23c453d8041121e 0x249400c891f0bee 0x2e844944027814e 0x243c00c827f0272))))) (q (q (q (q (w 0x35f400b891b0082 0xf92037c0171236 0x225c28687090c7a 0x1b3c6be827f07e2) (w 0x249435d8019123e 0x3fc49386ed014e 0x10448780171236 0x1bc48c801d122e)) (q (w 0x211c501884910b2 0x186c059891c811b 0x3224424808d144e 0x6448f86cf0966) (w 0x35f405389250d76 0x249c67088970a1a 0x243c00b891b01fe 0x246400e89170082))) (q (q (w 0x12dc36f409580de 0x25448a8627011a 0x1b3c00e89171afa 0x249c35d8019123e) (w 0x2494020890f01fe 0x5c48d8027014e 0x1a4a00ec06f1232 0x19ac4a7865103b6)) (q (w 0x159c41f82f70e6a 0x24645ab86fb186e 0x24a41c085a100de 0x246c020890f003a) (w 0x9dc48e4027802e 0x23c41f88a11112e 0x243c07f8927104e 0x31c48b408d8082)))) (q (q (q (w 0x32244248a27011a 0x19ac0138915097e 0x159c3568735107e 0x7449482f716ae) (w 0x247c367806f1232 0x3fc49386bb0032 0x10448780171236 0x23c200bc0a7124a)) (q (w 0x27244944019904e 0x5c07f89270e72 0x10448780a7124a 0x272400c401d9afa) (w 0x7448d873f1252 0x2494020890f002e 0x105c0234017814e 0x9fc21181de8033))) (q (q (w 0x9e0a58b9c803b 0x265a020c2b7002d 0x11e499898b01fe 0x1cc43368d791ab9) (w 0x1bcc6f182f71392 0x3fc4c5873f1332 0x1834236406f8db2 0x11046dd408d8882)) (q (w 0x26644e48d7c812b 0x265c3a2898b0e72 0x1ed2053c59900de 0x14ac4bc40ad87c2) (w 0x31e5238be88163 0xa2c6fc40eb851a 0x7840f380ea820b 0x25d2082c0a9020a))))))) (q (q (q (q (q (q (w 0x15244d887951532 0x7c44e782611376 0x29640638a3503fe 0x13b44d284a503ae) (w 0x10743b6410b9396 0x25d405d806106d2 0x1b9419084d10342 0x22c40be84a50be6)) (q (w 0x48627689a505ea 0xfc09087971375 0x31c4d88b6d008a 0x9843c587f101aa) (w 0x272c08582ad0542 0x303c145890b0a3e 0x31c5c98996818f 0x31c15f89ca818f))) (q (q (w 0x13042eb40c79216 0x48628089868217 0x312094c5771765 0x2d7c00b40c58a42) (w 0x2a1c5b787e0826b 0x265c28289868273 0x50600e83208277 0x6ca0b5c73b0099)) (q (w 0x1a2a0c8c73b0a92 0x32b20e0c6931b8e 0x13fc226873b0a92 0x7c634c8c9e83b3) (w 0x152464f86a11565 0x2acc16f861c840b 0x25d4376873b0a0e 0x2c94186889f013e)))) (q (q (q (w 0x25a42a4828b181e 0x1b5c0b38497099e 0x35d204fc79712da 0x227c57188c10a1a) (w 0x1414362819b032a 0x27c4b284d50402 0x27e24086e5092e 0x28d408880f10541)) (q (w 0xc346be84d50516 0x27c372848112ee 0x14cc00b8a011762 0x25dc3718a1f173e) (w 0x14cc00b8bb1013e 0x308c600409f9402 0x9c6198974832b 0x187406a814305be))) (q (q (w 0x81c145816714b2 0x23040ca89770aa2 0x25944b586c9021a 0x125c1868b2512d2) (w 0x259c5218b291726 0x27c5d887970db2 0x27e5008533002e 0x32ca110c37b075d)) (q (w 0x204c0d0423d895e 0x195a122c1c313b2 0x2c9c043823109a6 0x11046be827f0c4e) (w 0x99e2b3883e8463 0x195a0fbc1f70c39 0x131c118427787ea 0x1b3c4c7428781fe))))) (q (q (q (q (w 0x9e455d428d8da2 0x1b45b1899e855f 0xd2c1e180030c4e 0x12ac25b897885a3) (w 0x11041688d7c85c3 0x3fc1184287850e 0x26640c589888463 0x134c043865685a3)) (q (w 0x3fc13f86271636 0x33d2043c2871afa 0x2282143c63d0666 0x252181c8a30316) (w 0x182c2288657069a 0x2c6c31380ff0516 0x35f402084cd04fe 0x1c945ad886c863b))) (q (q (w 0xb4416f86ed0e72 0x2e84525804f01aa 0x9fc11d8a83054e 0x59c17080ff0276) (w 0xa36228828d1402 0x5c14688070cad 0x2c6c32c831d056e 0x35f413f862709c6)) (q (w 0xcb41d7428d81fe 0x131c08781070d82 0x21c146844103b6 0x30dc32880a4810f) (w 0xf0c17689dd05e6 0x189c1578daa814b 0x21e0438d7d04fe 0x1066be8daf0081)))) (q (q (q (w 0x5a0fbca4b03ed 0x36bc00b428d981e 0xabe15f82b711f2 0x682013cdaf004d) (w 0x9fc18b868d088a 0xafc175807702a2 0x28c10d85ed0f76 0xb3c31e82df049a)) (q (w 0x2acc32c862f05b6 0xc3c50d8aab13de 0x1aec25e873f0d9a 0x5460be81330dda) (w 0x1974616882506e5 0xf6416d82cf108e 0x17bc29e884b0dbe 0x252c4c7898d0b62))) (q (q (w 0x1bb435d873f0d9a 0xb462a685430a92 0x41c45f8245062d 0x3152122c10f021a) (w 0xb3c42382df0cba 0x16c412283d905b6 0x232429e884b0dbe 0x43421588bd1196)) (q (w 0x189c228880705a2 0x12f439f86cd04fe 0x15440be86ed0d76 0x9162a480e70a86) (w 0x914168c2bf0fa9 0x5c157804102a2 0x1c7416841518e3a 0x276408388be848b)))))) (q (q (q (q (q (w 0xb4669f8891021e 0x4343a8818d1145 0x1524122827f05a2 0x28a0c6c71d0aa2) (w 0x22a445588a70bde 0x2acc1268314848b 0x5cc6108a1b13de 0x233406642d18dda)) (q (w 0x201c1228ac70856 0x5c13f862708a2 0x1cfc25e86bb05a2 0xd0a122c30f0d9a) (w 0x233405184d70bee 0x35e2170c017116e 0xc5617a8ac704de 0x22542fb88ab0199))) (q (q (w 0xc3c02883151152 0x2b1a066c6bb002e 0x17f405141df83be 0x77c4558895114e) (w 0xb4412282e1019a 0xabc1878151031a 0x12f439f86cd002e 0xafc44a40a38d76)) (q (w 0x77c0518507019b 0x224c6e54151802e 0x9fc0848ac71142 0xc54066418d8516) (w 0x141c0c6815100a2 0x33600b80a309fe 0x54640382bf11f5 0x8ac17382e91481)))) (q (q (q (w 0x17bc1d488490f1e 0x11444bf85b1034a 0x25f415f88fb0c4e 0x1aec25e873f02a2) (w 0x5462a889471302 0x276408781070fbd 0x303c4bc82bf11f6 0x54660788c302a2)) (q (w 0x141c1458c3f0541 0x225403389c0831b 0x544450818d057e 0x13fc28384f7019a) (w 0x5c15780a30a06 0x4ec08280c68147 0x110c23240cd932e 0x3ac11e8986820b))) (q (q (w 0x201c087825912be 0x3ae08280cd0516 0x261c0a8c6bf0479 0x4140be80eb018e) (w 0x242c4ec87a2818f 0x306406388b1057e 0x5c05180cd021a 0x28e39f86cd0e3a)) (q (w 0x31e27f85071141 0x20da075c2bf11fd 0x37dc0248b4b1956 0x189c63c41058516) (w 0x32c41b418d84fe 0x6f42698067054e 0x3ac13c86271506 0x1040518017020a))))) (q (q (q (q (w 0x324c53240a3855e 0x34d2075c3191496 0x1fc2082c2610512 0x201c27d41a58072) (w 0x14469a41df94b6 0x41608281df0b72 0x2ddc15f818d1219 0x41401b89990a36)) (q (w 0x2dca082c2af034a 0x41417b8a3501d6 0x28e00b828b0146 0x10e455d860d0149) (w 0xf2c33a40a585ee 0x32dc1d8860d00ca 0x68461584450d1e 0x29429b8a4708e6))) (q (q (w 0xd7c0e882f70c9e 0xc646028c070286 0x740138ae5184a 0x36bc3f88a590282) (w 0x10400b828b0146 0x403740a3855e 0x29615a80a280df 0x7a41d28d230bcd)) (q (w 0x189c6f481c10a6a 0x277461b864f014a 0x29617982ed055e 0xad2075c8751315) (w 0x29605280a31496 0x41610d87bb05d5 0x129436380e51169 0x63627689a48283)))) (q (q (q (w 0x25920d2c2011315 0x2afc24341c190ca 0x86e098814683bf 0x1a0e0c1c112f1) (w 0x23f211ec5290a32 0x128413842459bc2 0x9c6202839a84b3 0x9e645080f31745)) (q (w 0xa92144c38f013d 0x25ea147c28f01e2 0xefc3e741a5834a 0x116452b405f80be) (w 0xabe27f8ad8854b 0x596050830b02c9 0x5940a380850249 0x8f45b8832c856b))) (q (q (w 0x2c003832e85a3 0x150427c861085c3 0xbb604f892e85d7 0x31ca179c17b10e5) (w 0xd4c23b430b8246 0xc5e0e5829e862b 0x1d218ecae5002d 0x5a03ac0bf18e6)) (q (w 0x109c0dc40f781ee 0x9ee27b827a8373 0x103a1a1c5470075 0x5a1a5c3cd0ae2) (w 0x72400b43579696 0x6f60de80168393 0x5a14fc29f002d 0x275400b42a38546))))))))) (q (q (q (q (q (q (q (q (w 0xa86150801686b7 0x3ea153c2a7002d 0x3cc00b40fb852a 0x3b6076801681e7) (w 0x5a078c0f1002d 0x70c00b40f981f2 0xa2e14580168387 0x5a0e2c1c5002d)) (q (w 0x73400b41cb8396 0x73e14a81ce839b 0x5a0eac29503a9 0x207400b435f8fe2) (w 0xdd65bb801686e7 0x5a1bdcb69002d 0x2e2400b43819442 0xe8656c80168727))) (q (q (w 0x5a1d2ca59002d 0x281c00b43a78b0a 0xec653480168753 0x5a1e0cc3f002d) (w 0x310c00b41ff83fe 0xf763c5801687b3 0x328a14dc29b002d 0x238400b43e1852a)) (q (w 0xfc6647801687cb 0x5a1fccd19002d 0x2d9c00b43fd9a1e 0x1006623801687ff) (w 0x5a202cd79002d 0x182400b43c98792 0x4960928016881f 0x5a20bc807002d)))) (q (q (q (w 0x1ff400b4427949a 0x81e10380168857 0x23a1a8c351002d 0xa546f5408f852a) (w 0x10de2dc8016886b 0x5a177c2ef002d 0x1ee400b42338466 0x24e14a80928887)) (q (w 0x5a228ca87002d 0x22cc00b44618f5e 0x11b6523801688cb 0x5a237c2951671) (w 0x14400b4475946a 0x986130801680a3 0xc4a242ccc1002d 0xa540044313852a))) (q (q (w 0x1e603c80168013 0x9b2154c2a9002d 0x4e400b426d852a 0x33606680168273) (w 0x5a147c28f002d 0x7400b427984f2 0x9e0138016803b 0x5a14ac29505b9)) (q (w 0xabc00b42dd973a 0xad615a8016855f 0x32e200bc317002d 0x35945bd4317894a) (w 0x298c05944958c2e 0x1c5c31e84f30596 0x1c63144cf8e2a 0x283462d44d38016))))) (q (q (q (q (w 0x10da26bc7390d9a 0x11346344427884e 0x115c18a44e1893e 0x15941ae43158982) (w 0x141c2c88a9289c7 0x1a6456444ed8e76 0x272c16a8749062e 0x84a18bc17b0b8e)) (q (w 0x30d2278c6990d42 0x13c625284f1193a 0x13c44e5810105f9 0x4062408317119e) (w 0x279c318836b119d 0x115c51943179406 0x8c452f436b898e 0x93c263810f010e))) (q (q (w 0x157c50b4087820e 0x115c1a284c7000e 0xaf452f423186d6 0x8c43f084e706d7) (w 0x21e0838087021e 0xeba118c4570689 0x1c196832b03b6 0x41c22082310016)) (q (w 0x131c04385150a42 0x8be35e822e810f 0x8c637c85710e5d 0x2c3c5118cd51a09) (w 0x8042824345810e 0x3263cb80c889cf 0x1484064810f0271 0x13043b5855f1776)))) (q (q (q (w 0x14545dd44f188ae 0x10d409c44f98a42 0x1dac2788bd709f2 0x1e5c49f84570982) (w 0x24dc2fd84d68273 0xe142078659125e 0xfd41f789410d12 0x24c425b86bf0a4e)) (q (w 0x14fc3cb893f0272 0x10ec30785671286 0x3242b2855f1776 0xfbe16f8436870b) (w 0x34ac2fd83b7125d 0x24dc0878493091e 0x14fc3c78051020e 0x28c21dbc797127e))) (q (q (w 0xfbc1db894114aa 0x183c21d80c9070a 0x24fc09c8931096e 0x2eec2b389430f2e) (w 0x3266be85650abe 0xa8a09cc56702fd 0xc0c457417f81aa 0x86e10d814e8607)) (q (w 0x171203ac44700e9 0xd261a486490c32 0x2a0219ec6190679 0x6bc0bf43859042) (w 0x12b451383bf0992 0x272415f88fc82ff 0x287c5d043b79266 0x24cc1db89950dc6)))))) (q (q (q (q (q (w 0x329432382c2876f 0x7c04942c38a76 0x10bc1618459195e 0xed41d783eb0882) (w 0x2c0a1dfc619069a 0x11642758caf019e 0x2eac2bf82c2819f 0xfbe58b8619069a)) (q (w 0x674657801f00e1 0x2bbc04a85ab04da 0x22742208619069a 0x2566bd846a80e3) (w 0x1b400f826d195d 0x82c0e7426d869a 0x82e2a88ba6839f 0x22bc4e6817d09da))) (q (q (w 0x1b8411889cb1346 0xee42e6841d0cf2 0xd3400f802b067a 0x95604382550c32) (w 0xfbc12a81070659 0x95615b83bf010e 0xee61e1844b0719 0xe3456980711b39)) (q (w 0xfbe12a83bf00e3 0xde41ae80cf0585 0xefc1dc861907de 0x1a32067c255056e) (w 0x10544378d53039e 0x36d40478c110056 0x33c2bf84e50c8e 0x26541df8619069a)))) (q (q (q (w 0x1c2067c255056e 0xd340678d9f1b1a 0x1c654c8255077e 0x19c1a4889d0a75) (w 0x32bc27282950d66 0x1c400180090626 0x3ea004c619069a 0x11fc359845b1afe)) (q (w 0x18641a6800908ee 0x19c66b800a8013 0x11641f0832f0692 0x11dc31c849d0d66) (w 0x1c60048619069a 0xf84197842f02b5 0x18641a6845b05c2 0x2c2178220819f))) (q (q (w 0x2a6415b8a5e81f7 0x3ec0678caf01de 0x24038852f0a3a 0xcf2067c34d0c32) (w 0x1c428e80cf04da 0x2630c834d0012 0xb8407d83510795 0x28ec65782a50d66)) (q (w 0x24232861901ee 0x11041614071869a 0xf2c19783af08ee 0x119430c832d078a) (w 0x1c6038834d0012 0x10e07d84390085 0x33e1a886b30751 0x33c1a6804300e1))))) (q (q (q (q (w 0x30aa038c6190012 0x242328619019e 0x1ce44d340fb869a 0x1d144e7415b934a) (w 0xed20adc15b0e7e 0x1c41e880fb007e 0x18640048465019e 0xbc439a4009869a)) (q (w 0x1a0c3a48039127e 0x1c4060859480e3 0x26540be805b094a 0x272c4d1888b1212) (w 0xadc0e24071915e 0x28f42e640cf936e 0x26dc1d68619019e 0xb8207dc009069a))) (q (q (w 0xeca0e7c45b08b2 0x72c2e64221807e 0x3dc6a542558c96 0xa561f889b684db) (w 0xd34110c04b0441 0x34fc4ed42a58c32 0xa5615b82948587 0x29ac17f82c30071)) (q (w 0x88419842c385be 0x3c407c80cf152e 0xd3407d82b7052a 0x18c442240cf8c32) (w 0xa8a07dc2a70466 0x297a110c6b501e2 0x33c15282210466 0x186454b800909a2)))) (q (q (q (w 0x46406a82a68443 0x15242c988190f0a 0x16e02d8185092e 0x2422119ca6b0e61) (w 0x3ec3418a1900b6 0x19e44458233139a 0x107422283ad0d0e 0x2a5c2e686ad0442)) (q (w 0x33c4ca84cd1346 0x95400484c309a2 0x297a02dc34d0c32 0x134402d81cd08da) (w 0x37da07dc009019e 0x282c145840503da 0x203450182c301f6 0x125c34185490b26))) (q (q (w 0x2f641a6861904aa 0x1074261899500a2 0x222c26689a3030a 0x16c0e28909088a) (w 0xe3c00480cf09a2 0x147413640fb88c6 0x684646893e83db 0x20fc29f80330202)) (q (w 0x27340f688af0a0e 0x95426689a301f6 0x1445ec834d0c32 0x10e422284c3132a) (w 0x2426880cf1822 0x1c427784608067 0x35407b88af0a0e 0xe944d184630e02))))))) (q (q (q (q (q (q (w 0x73c01985c50cf2 0x111421c842f1822 0x134406784cd083a 0x186412a80090986) (w 0xce02d81c5069a 0x33c02d81c50419 0x27ba038c00909a2 0x1a0c376854903e2)) (q (w 0x1a4207dc50702fa 0x3ec4e681130c0a 0x24fc1468261115e 0xd342e2863d00e2) (w 0x13344d184970c32 0x2f64145805b038a 0x130c067899500a2 0x1c6019800909a2))) (q (q (w 0x1014089826f0d19 0x282c145805104c2 0xe3c01980710b7e 0x714484861908c6) (w 0x33c00484d100b6 0x1c6423982a08067 0x191c2e286ad0d6a 0x18641a680331396)) (q (w 0xce00484d1019e 0xcc00484d11b39 0xd345428daa80b7 0x1344544805b04fe) (w 0x2fe2004c0330012 0x2f0a019c3fd0102 0x3cc0a7405b8aa2 0x1b1422440718102)))) (q (q (q (w 0x25cc64c8994819f 0x4062af88da81f7 0x2592089c6d91abd 0x26aa089c113096e) (w 0x26520a7c96f04ae 0x6c41bd41cf8082 0x279451383390742 0xd401e83868363)) (q (w 0x17c41c287ee806b 0xf636484c90672 0x2c320f6c79919e5 0x129c11741f1803e) (w 0x88620b8076841b 0x22c212bc5f10595 0x179a063c0c70242 0xc82090c5e516ca))) (q (q (w 0x74411a82070286 0xb741d2835f0056 0x81e186807683a3 0x2ff41378ca91b55) (w 0x9b60c48933046b 0x1b9426a84730749 0x24cc04f838f048a 0xc34136882b0312)) (q (w 0x9b65e58726848b 0x1da137c3b71331 0x9fc03b42198432 0x7160e2807684ff) (w 0x17a14ac38f0145 0x17e2ff84ad0672 0xa96376873b1565 0x1da161c5f7006d))))) (q (q (q (q (w 0xe445f04215842a 0x1ab45c142cb8bb2 0xc6216ec5770d5e 0x263a170c2f71926) (w 0x170c0b142f18f2e 0x234c10d41638afa 0x184a10dc21f010a 0xdcc51f43138a7e)) (q (w 0xd7a196c8a5118e 0xab40f08125037a 0x80a092c3090516 0xcb409283090516) (w 0x4960c3817102f6 0x134c2b584330b51 0x344069814919c6 0x34e57688bf108a))) (q (q (w 0x29741af414983fe 0x29ac1808085016e 0x34c0a48045007e 0x86c06a8694816f) (w 0x233c58c85e11182 0x230c2b586c50316 0x1464294852509a6 0x2dc14584f31b1e)) (q (w 0x8f205bc8cb118a 0x86c53581991942 0x41c08788bf01e6 0xcb40928663016e) (w 0x59c0c3817102f6 0x34e2b78b36816f 0x592092c1c9054d 0x227a097c223025e)))) (q (q (q (w 0xc0c36282c90d2a 0x49406a83c104f2 0x22a4279812f01a6 0x228c49e88b10ade) (w 0x4240818805001e 0x2dc1798891021a 0x61c0b8817b065a 0x34e4ae80b782ce)) (q (w 0x1cbc63f808b11ed 0x2dfc3568a6b0602 0x444024804b0bd6 0x2dc0b3866508aa) (w 0x109c1ec404981a6 0xa2c02480cb01a2 0x12605b805102ce 0x124045c17b04c9))) (q (q (w 0x1bec39b404981a6 0x51c11e81310ce2 0x86c535808100e2 0x5c445f866301e6) (w 0x159c083810f0116 0x2dc0b380d30092 0x61c0b888c68093 0x1f42065c10d00e3)) (q (w 0x584019830b087e 0x58c5f382b50df6 0x3cc01b897b0832 0x262c51f80811bda) (w 0x60c0c388831346 0x32c028879702ce 0x1240388309086e 0x5dc4484033816e)))))) (q (q (q (q (q (w 0x61c36540b78302 0x33a019c0490066 0x49c0a3404985aa 0xa82065c08106ea) (w 0x1c40c38a3f01e6 0x20425c40718516 0x2c6403a40818142 0x78412980810c62)) (q (w 0xc1415680a10212 0x3cc06540758516 0x166c1638b5c8103 0xcc43cb830d0d72) (w 0xf4419783c50796 0xa2c1d880810c62 0x1d40818109021a 0x5c441588ce80eb))) (q (q (w 0x1c403a8071057a 0xce15e81670066 0x21fc12787f50381 0xa9c44281af1632) (w 0x210c44380f30726 0x42408187971102 0x60c331888b021a 0x1c415e828b0066)) (q (w 0xcc084808a8067 0x5ec1ab8dca80e3 0xce019808b00e2 0x26da038c7630fc5) (w 0x11cc3ce407585de 0x1d42c183a5004e 0x3fc1e883cb056e 0x1f8c054880900e2)))) (q (q (q (w 0x2e4c061880880e3 0x236c04f838f092a 0xf441e5832b00e2 0x2c42038c7e3078a) (w 0xf4405488db09a2 0x1b943f183c50796 0xf143f180a911b6 0xdaa03ac3cb07a2)) (q (w 0x202403887e11726 0x189c03b407180ea 0xadc29988da80eb 0x2061e583c507a2) (w 0x1dc15c81d10fc1 0x1f8c0408071061a 0x28600082448117 0x139a061c73f0d05))) (q (q (w 0xc4427340cb89c2 0x34e0a084e6819f 0x832092c19109cd 0xbec62f41278da2) (w 0x4c60d984e6825f 0xd620a0c4a10779 0x13427341478daa 0x52636a818e809b)) (q (w 0x135a0b0c4a10685 0xcac22141638d76 0x5c624d84e882cb 0x28520bbc6bd0455) (w 0x151c12c417b8c5e 0x63e2a484088307 0xcea0c8c2b703d5 0x76427341998bde))))) (q (q (q (q (w 0x72636a82048367 0xa1412b8703052d 0x1dc00985b10dae 0x1fec4148ae703f2) (w 0x5c41c785b7029e 0x34dc3fb89e51502 0x1b142f8844d0936 0x1da009c33909ce)) (q (w 0x9d403b414f84e6 0x6fe0df807682e3 0x1da0dec1bd00ed 0x9f403b41d184d2) (w 0x7e630d807683d7 0x1da101c62100ed 0x185403b42058c1e 0x86e1408076841b))) (q (q (w 0x1da111c26b00ed 0x19c03b406980d2 0x70e0e1807680cf 0x1da0f0c1e100ed) (w 0x79403b41e383c6 0x7a60f4807683cb 0x1da0e3c1c700ed 0x79c03b406d80da)) (q (w 0x846108807683cf 0x1da107c20f00ed 0x7d40f94077842e 0x7d62f884ce83e7) (w 0xdaa0d8c6c90361 0x30ec013408b8116 0x22c3f083a51402 0x9e04080710fc6)))) (q (q (q (w 0xcc419582a90c75 0x1f82038c0810fc6 0x7e452f80710576 0x9c32385c50c2e) (w 0x9e3f1832b0662 0x1da038c1c50b91 0x2c9452f408b84fe 0x8ae0f485e6842f)) (q (w 0xaf415b80a30fc1 0x94e0f387e0847b 0x7da12cc2bd0fc1 0x7e403841f785ee) (w 0x9966a686e880e3 0x1f62134c20714bd 0x2c643ee8b250026 0x992135c7971016))) (q (q (w 0x118c240838f09aa 0x185c373426584d6 0x13541328cbf0fb2 0x12043cb880b071e) (w 0x9ac41b84ff08c6 0x2ec43ee4265804e 0xb0432e426584ca 0x2b5c13d89f1054a)) (q (w 0x1b5c39d854913a6 0x442135c6c306d2 0x2004600815f82be 0x1ae43758a9b04d6) (w 0xcbc500817d0a0e 0x6243f0828d001e 0x35343ee87d90b62 0x1b8c54c8b250bda)))))))) (q (q (q (q (q (q (w 0x202c19880270646 0x129414584810f2e 0x1f7c040824f106e 0x22fa132ca5f04ca) (w 0x6bc1af426b821a 0x38c3f78821072e 0x1d9420f842506da 0xce40bf87cf177a)) (q (w 0x1f243ef86c50962 0x202c3ec85b10be6 0x9c0b2828b0f2e 0x20dc15c87e1013e) (w 0x99404088091652 0x2e4c52f821704d2 0x596132880914be 0x12fc3ef80870fb9))) (q (q (w 0x28020bfc165096e 0x130423b879d0b2e 0xaf43f0832b08ae 0x14343fc421782ca) (w 0x210c007805d01be 0x1f84013819d0336 0x85c3ef8339057a 0xafc03887d9047a)) (q (w 0xcc4040816502fe 0x1f8413f83210656 0x9e0b282bf057a 0x5bc00789011085) (w 0x964013826b02d2 0xaf40b2400f82ca 0xa7c0de8daa804f 0x204038c28b04fe)))) (q (q (q (w 0x59401387e1057e 0xe342668a24804f 0x3344a0408198ba 0x9a0b7c2b7057a) (w 0x6fc4ee417f820e 0x2b3210bc215055a 0x89212cc8af0fa6 0x3262132c1710446)) (q (w 0x9a64b989950496 0x2dca080c5650201 0x7e4349426b83d2 0x9ce21d864904fe) (w 0x83a13ac1e90359 0x119441b4279837e 0x25a408782b707ca 0x262c25b897b097e))) (q (q (w 0x55424b84ab097a 0x12ac4c584bf12d2 0x55625e84b712f6 0x1da13dc5c318c9) (w 0x86c10c427d83ce 0x12fc5c989a28503 0x125c51b428592d2 0x268a142c285052f)) (q (w 0x24a0aac28502aa 0xa5c4b4409396de 0x262c25589a30952 0x28dc4b4415582aa) (w 0x25ec25b84b51346 0x85a0aac49702aa 0x7440ea82250522 0x7a403b8215029e))))) (q (q (q (q (w 0x43c0b241d1841a 0x3e401782a682cb 0x8e01181f0805f 0x1da0f8c1710421) (w 0x83a106c1e9040a 0x6244d14217807e 0x1a41404189857a 0x316c12489228503)) (q (w 0x16c432e872505f2 0x16ea124c6ed0da6 0x2d043638641036a 0x6d636382d70c82) (w 0x6f2096c40d0259 0x7418c89dd057e 0x7da142c2b706be 0xa140ad829185c2))) (q (q (w 0x1f442b88c0a850b 0x269c07580ab0356 0x24d43a38741134a 0x13741a54285850a) (w 0x1bcc15b8460852f 0x15c45c185b508be 0x2eea154cceb0de6 0x9c05582a90356)) (q (w 0x342b88d928553 0x2ac01382a90356 0x2a0448186848553 0x7ba15ac5b104ae) (w 0x6ac00382c78516 0x33ac05585b5056e 0x1d2c00080a70552 0x6ac00342c9850a)))) (q (q (q (w 0xaa416486650462 0x1d2c00080a70156 0x4053810f050a 0x1d40f3808a8553) (w 0x123c5f8408b80ce 0x9fc5d042c98ae2 0xbbe0de821085c3 0x2fb4179c2bf05c1)) (q (w 0xc92154c2850552 0x9a17dc14b184a 0xa9c07c8305821e 0xe44c482b7051e) (w 0x56c3a5894300de 0x1be142873f0552 0xc2e10281e515d1 0x892186c075080d))) (q (q (w 0x1c5413f86f7180a 0x1d2c4a1815b0c9a 0xc46142873f0552 0x1a4c34782050ce9) (w 0xc4410e8ca907d6 0x1cfc3a5894304fe 0x56c32683c3050a 0x1c52188c2bf0552)) (q (w 0x1a4c2088ba90dea 0x9fc32381f90d16 0xd7c0158b228647 0x2f9444789011b22) (w 0x28e40d883390f9e 0x296c15b80a508c6 0x1bc0ad83231a5e 0xaa44a182bf0622)))))) (q (q (q (q (w 0xae142873f0e96 0x223c48083bb0a6d 0x17ec0d887cf17ca 0x28e418c80a50672) (w 0x34bc15b846304fe 0xc4415f802b05f6 0x250c0ad806f08c6 0xa143a5873f0552)) (q (w 0x2c006800e8057 0x3e2938517000e 0x16bc34587c70d21 0x19a418582230bd2) (w 0x19d2037c20503ca 0x1d418686890446 0x3fc49840a5822e 0x2ac0078bfc82b7))) (q (q (w 0x6c63b788eb04be 0x7960158001014e 0x193415f822313d1 0x29c14581ef1776) (w 0x7be5fe82bd0002 0x18f43e789e504ad 0x1bd402e87130746 0x10ec2238bbb10f6)) (q (w 0xaf40ad81ef083a 0x9920f7c5f50056 0x95e344868f19f2 0xab4248825d0835) (w 0x19bc08b81e10516 0x7bc2b2843109b2 0x52c2da8937156e 0x24bc49c82b717fa)))) (q (q (q (w 0xaf40ad8001014e 0xac07f81130056 0x7142858ade8227 0x6bc14f414b83f2) (w 0x1fbc35888211502 0x24dc55b80b303ea 0x17d415b81170296 0x1624497893919da)) (q (w 0x13cc15e815b0d7e 0xac07f802b0226 0x17ec08b806e8227 0x2ff40288937156e) (w 0x1afc49784b3056e 0x44c01582bd02b6 0x17a2037c02b01fe 0x52e08b82051612))) (q (q (w 0x45c00e82050d21 0x199c1c182b70296 0x44c037800f0862 0xac15e8001014e) (w 0x2940648c5680df 0x18ac15e8bbb0c9a 0x110400080a70122 0x3fc0f2802b00de)) (q (w 0x1d41c540918056 0x29c037800f057e 0xd14048802b0002 0x3e0158001014e) (w 0x7e432581710d25 0xac08b883f00df 0x159c048c00f012a 0x296015800f012a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979599447),(2,871548476862200091065532547101),(3,119860593524869),(4,15369674953),(5,119860593524871),(6,119860593524883),(7,16979599481),(9,463926292795531337),(11,125906028175412),(12,126457260597391),(13,126034243265919892595023877),(14,139101174374452),(17,972895731307323525),(19,9798992004),(20,13872528070709252628553),(21,15033442425),(23,1121514519010517044),(25,4362502177),(26,99136381775375726545264647),(27,66527433515093),(28,139649050722388),(29,871548476862227118711013711904),(30,255046177048816334215395442708),(32,15101075577),(33,8560271153680745005191),(35,963838496421363776),(36,314474552157359355011633750036),(38,4722897960957828046879),(40,15504023604),(43,140203303690433),(45,115457138711701986201788447),(47,250093207781356225952919879697),(49,178283314408939000453610389508),(51,110510113611816),(52,79723788017704),(54,110510113595432),(55,125908041441320),(56,12952436776),(58,15638011944),(59,1044931881714384936),(60,1031441424602669108),(63,1207024624592855044),(64,347129889647313006964971099539482294648966),(67,123709488275657),(68,63145469524914422841368397206182887501),(69,110513871708200),(70,1148544913673625793),(71,139103723774005),(72,8449608699238346137721),(73,66498890031626626956173365),(74,1144052856703164537),(75,4683326650489069047411050351887272877389676561),(76,127007486189734),(78,70427898945374174726889620),(79,16711688264),(80,139104932774017),(81,106110992842804),(82,8449577174040954544249),(83,117656402206806),(84,139102516093015),(85,140204712845519),(86,114852675792889672658165829),(88,963886874261790761),(89,12544240884268099248157),(90,1144050657679908961),(91,711654509541597217),(92,106390195064580722184093727),(94,7748786679394007250475964538011726),(96,1589819049121054728),(97,1116963634611494999),(98,8302007727800557142149),(99,1135023664799686749),(101,186922815889437),(102,9298122889581065871412),(103,4685909891720541683777),(105,1531277205459083317),(107,1022569908321504767206524207113),(109,1044961022799651021),(113,56494542842844045061542538519958290438),(115,876630),(116,102763306749625409194074141),(117,1139533865389334624),(118,86321663205428),(120,117107988783156),(121,86321663090740),(123,117108525670452),(124,117107988668468),(125,846825948168123464490605592664),(126,1117002668415320073),(127,16980385985),(128,9150598493086072537208),(130,32038895686787773401235486),(133,1013430327111753888),(138,136903627808969),(139,1843241),(144,631419546256495281921452195974),(145,12483698833),(146,4685909891720541372436),(147,13872528070709118427209),(148,9408956492909435781240),(149,711654509541335070),(150,129756265242800),(151,140204511338671),(152,38689205319404632676761620),(154,16845537332),(155,17114833145),(156,9408852906269715587232),(157,138552828133500),(160,4722803379867558158368),(163,115457138711705834291388463),(164,115457138711705834492715055),(167,106114751766568),(168,2596448046424069914591512599199773),(170,15033172057),(173,1139534415010627648),(175,1004420375453515910),(176,106390194929467234932301856),(177,38388007003778938716274776),(178,118207298961528),(181,38388006990260991867658271),(183,138552827412601),(184,11879686184),(186,8449599695888791535749),(187,1032480380771010924905849700397),(189,33551455035463848864268334),(191,14429503620),(193,316944085707427537635560914952),(196,15033172033),(197,123703179010133),(198,138555176222816),(199,1932114065640579157),(200,314474553374939051565414858781),(201,136903425425480),(202,140204444410049),(204,906280312266878369298641436742),(210,1139533865390080096),(211,8265145769249180598430),(212,103065280049201673126322246),(213,17114833101),(214,1022608294040702414950687768663),(216,140204712927447),(217,4685909892270431838240),(218,316950433490394291414176800813),(219,1013431976379195590),(220,266401423508530055523232501224598052072099400678440964),(221,10773348923201055662084),(222,95118829191208),(223,95118829854760),(224,1121513969188143188),(225,90718635196456),(226,125905154768936),(227,125905155432488),(228,316951037030912844700194422816),(229,125905692565556),(230,125905155432500),(231,1117016417008885846),(232,69823878703372083495608360),(233,15101075601),(234,1026915284114505781),(236,38388006895680451890552864),(237,15638208713),(238,990910679572848773),(239,316941969976585270539126882336),(240,11745419304),(241,96218475716648),(243,11208286248),(244,15503515688),(245,106114751537192),(246,8194979880610552248876701187375110),(248,1044930232447172648),(249,1035923583015108649),(251,17114644673),(252,15638241320),(253,136352864346199),(254,1116998822272155768),(255,12751790132),(256,16979255381),(257,128108474212392),(258,15638257704),(259,2039848),(260,2535593389368158013299577647177748),(261,9150553404306864480351),(262,127005405282344),(263,792724804889280552),(264,1044931881714614312),(265,309521886338924840862033125405),(266,1044926384022028328),(267,792724804889272360),(268,1044931881580167208),(269,11879456808),(272,15368355880),(273,11879702568),(274,12483674284),(276,114852675792889671651303469),(277,1044962122311188520),(279,113643749955258444944179273),(280,140203706245335),(281,140204511707308),(282,16980345025),(286,657599221734514760),(289,10551960975468025610271),(290,139104932773974),(291,115457138711704186634248239),(292,285879038762283172226437646647798217747787434057744428),(293,136353804779609),(295,16711950549),(296,124825649438156246720233486),(297,7084301905715446415400),(298,1044961020786090036),(299,614090199279714842849350058170),(300,47192624274219782528588158063958294559),(301,128108607766600),(304,125907034955828),(306,12483698728),(307,140202833797292),(308,103372308125991633848950878),(309,1148544911525953576),(310,2596462902913983654075109805907994),(311,117656200593472),(312,4095636590562067726380),(313,1031448023484866600),(314,1022608292638745343606789955624),(315,1135037413527888044),(316,6494033127949890265128),(317,7969952819826344042629),(318,1044931879701110824),(319,12953460776),(320,1044925283235307560),(323,1044961014946766885),(324,16711753921),(325,1466420),(326,14295474228),(327,117108995416116),(328,2089153),(330,110513871593524),(331,631424381922871247841263255752),(333,1031422181739896884),(336,11946590260),(337,97867541938228),(338,2576175540340474259280834415018016),(339,11007066164),(343,8458074321168365901035524510482484),(346,17979801889247713653753705176914877562318742765005438741676098),(353,544992185599828009),(354,140202632241307),(355,1139534965237276724),(356,5172638438419049904432238447263892),(357,3992317972235942923474882492781687933116162086),(360,8302030241950000717958),(366,1148545463832207567),(368,17114341416),(373,316948316947814208184923717661),(374,136902620020800),(375,8560081978854545457192),(376,136903559790678),(377,17114341497),(380,108203214782563847118823494),(382,1139547059529613432),(383,12819202207),(385,9150598488138068492316),(386,14429601924),(393,552178688065216114024270979145),(394,69219305198682468769243342),(395,8377249224466900419495326437269569),(397,123708011692189),(398,11946467380),(399,8302007728900203356305),(403,983027758704023977209119711236),(404,9408879931164470018088),(411,127007486189744),(415,15101075615),(416,309521886043736398337828888605),(425,1031444175731146949),(429,95118292983860),(430,9150598491986426708088),(431,1343540),(439,262474421489161483201370275844),(441,10537181236),(446,136347294294101),(448,136348435415092),(452,1035941177416278150),(457,1031422181135917108),(458,109960827576452),(461,4095636594410358423596),(466,1212468),(467,8412688192242478899252),(472,117109935022132),(484,309521584181274929547153317940),(487,38388007003775089955758153),(489,8376952117345392167870998744997950),(490,14093884498192089227295),(493,106390194929471083827011616),(494,106115691323444),(497,139654620700759),(499,116561118437460),(500,124826313813702167562477630),(502,8486529200182671515712),(505,1540284404713701407),(508,117108995498036),(509,316950433490362762367823421469),(511,139102516387892),(512,959376132037197876),(513,14093884498194371043399),(517,130568047225458517709733902),(521,115457138711697587953852447),(529,139103590424753),(533,10537295924),(534,8377209640307959279845652187250775),(542,9150598490336890331256),(551,102762974748767778006278212),(552,990910679572701236),(554,140203236532443),(563,9298230997419579539653),(564,12544200349672429617172),(566,14295392308),(567,564565947767651436613084414005),(568,65894427067769522454855813),(570,140200685658164),(573,77078282337941882249027756),(577,9150598488138068787264),(578,1044961022799355956),(579,1540282755513507910),(582,9408852906269715611783),(613,16711868617),(625,74961702855364405498650744),(627,8322211925),(634,574473095154568256077478568134),(638,7416370328338242347144),(644,940937193274485733610467500109),(647,2150173130585465956269840052797468),(649,13208413748962578186278),(665,2039861),(682,12618104421207048380447),(689,99135754586078869688205317),(698,12618104422856315822099),(730,15436906723),(739,140204713115768),(749,108205022599515166208704582),(751,123708011577501),(752,140202632167596),(777,470471015927901549889426481225),(792,136350113235064),(794,115457138711704185628008527),(795,106390195055573523063570461),(809,123158188204128),(811,1135037413527748780),(814,314470321470415540720478142508),(816,1044958820420599941),(826,1144045712428351662),(845,21270183528423902203044975291021099040),(849,2596457942085776020266374077382676),(853,129359564235807841105625138),(855,9408884439714182652111),(895,1144052860663316666),(904,7416370328337436999816),(916,12953313437),(917,140202632290476),(929,136353669718105),(935,1751936540138848260),(938,9372080965826292457557),(939,1751958533056086060),(940,1823994134176776196),(942,9924825742699498405954),(943,32038858743756181790359570),(944,126035128849273411341033549),(952,1013428677710028960),(954,14352044320389790793794),(956,871548477969045275582340005917),(959,106390084357094682296754208),(962,3547417),(964,3416349),(966,3547421),(967,38388007003775639510253630),(968,3547423),(970,31133566520766339901628454),(971,2040039),(973,1535775853592608776),(978,1819512527466643500),(980,14942340130748496445506),(984,3416373),(991,14093884498193632993367),(993,9371648620262064889941),(997,7896071221203576725568),(1001,1116978477548609557),(1005,14610298737421724516418),(1013,3514711),(1034,3514721),(1039,3449189),(1040,3481957),(1041,292188911588520834529724375060),(1042,3383655),(1044,3481959),(1045,2040033),(1053,954875284611965077),(1054,972894623742074901),(1055,17114579116),(1058,117658348593286),(1062,314474552120375782775898505247),(1068,3416445),(1086,9335065928324669931654),(1146,2576158208575276859684587399536660),(1152,12953297041),(1153,59489605733910268203474826212166672452),(1192,8412616104406569263134),(1196,12618144960200697258015),(1208,940873120095352198417305010221),(1224,106115624075409),(1225,8302030241949530955840),(1232,1035942826683719814),(1256,954873080286290009),(1257,314474552969101674194794111049),(1262,12953575596),(1263,316951037731911640797694902301),(1266,3416421),(1267,3383639),(1271,21270183535851542844599138460688384032),(1272,2596457951153199336783898911285280),(1274,1148541614803321039),(1277,1544783052847349768),(1280,1581216),(1281,3383679),(1282,314474553190408551085539557407),(1287,17114833116),(1293,21270224100671354684636769964616515616),(1299,3416405),(1303,3449173),(1312,262470492037476332793191841836),(1314,1144000075715485717),(1316,8560302678878136598664),(1320,316950433342788808128879845408),(1321,8523409190730717003911),(1327,1116972980930379896),(1331,3514709),(1333,17114325164),(1344,107598678058758090038738980),(1356,16711852233),(1358,3449175),(1359,3137879),(1361,21269757543346214365297005674597974024),(1371,8412616123095850721344),(1374,130857454665901),(1378,3514697),(1385,1135030266232430748),(1387,2576175539736011340464121482543136),(1390,106390195055573522459525152),(1395,3481929),(1397,105563586043937),(1402,287229897655069168270947024904),(1403,3449113),(1404,137451705688218),(1407,316941969976567255590391824416),(1411,137454121820307),(1412,1040437078246555688),(1413,38388006895680449608409117),(1418,130857454641328),(1423,1013428677844263072),(1424,1130533264211607716),(1425,116558702747780),(1426,2040037),(1427,1062977070509400240),(1428,16711950551),(1430,1855564965998755848),(1431,106114818818207),(1439,2150128559605231334346751075393563),(1444,47522051017481406482645614444041871364),(1449,10330573013988818427912),(1450,136353871331448),(1465,140200686010534),(1466,13208332683068834390054),(1468,13208364209366677250121),(1473,140204511650014),(1481,16711868629),(1485,38388006855147505152696351),(1490,871548476862213607912533917727),(1491,136353871233054),(1496,2040009),(1499,991273),(1501,981897982156210240),(1505,115457138711701986000461855),(1506,118210385412126),(1508,3137817),(1515,999917878962176135),(1516,136354877857879),(1517,12953452607),(1519,1148545463832150192),(1520,107598678076773038438522948),(1521,108312969494662),(1534,16980345006),(1536,17114579137),(1539,12953452703),(1544,1117012568382709880),(1545,68916741670855888258367620),(1552,2576175539736011340464119670374431),(1553,16711934167),(1556,122408425186410819356295234),(1557,13355860100),(1560,106390195055573523063545888),(1572,12987084341976450539537),(1579,1013431976714756297),(1582,9408974512256620175567),(1586,8117540287063193264261),(1589,107599010100150317097787465),(1590,136352864411737),(1597,255046177048825345263880806473),(1601,2576175540340953888138649257287712),(1602,74960817064825511073480744),(1605,139105000005852),(1613,15237474527328661594185),(1616,140202833731774),(1620,16980345005),(1627,1139538263033618577),(1628,174245343444566197243692767160099404218400),(1635,115457138711705834291388478),(1645,1148541614467653792),(1648,15101075613),(1649,9408852908469007302810),(1650,1121519466880598216),(1653,17114833125),(1656,129757943029936),(1662,569519521424225367597751271558),(1672,1121519466746282071),(1673,591805464962424588981524570308),(1674,7261830582517546880698291272876038),(1679,139104932593728),(1689,1013431976714739913),(1691,12618036865563303231561),(1699,945889557894546081318735372319),(1703,19948973304261589441044484),(1707,262470492037476332790507159556),(1708,869299193499590801),(1711,136353669652553),(1717,12618144951954360123423),(1729,2251609936497299083896645445173292),(1738,140204511576257),(1742,16644571189),(1749,12953452716),(1754,9335169515514951745656),(1758,8301998718401944019081),(1768,136348301197342),(1776,434217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32644c835b0609 0x47c00a875d00fd 0x1c1c06f813d027e 0x240c6358a8117c2) (w 0x1e344128ae71042 0x2bc3f987e90fde 0x4cc286819f0166 0x1fe2d881670d8a)) (q (w 0x226406480ed054d 0x22ec0de807f015f 0x159c08b810d107e 0x24ec495802b012a) (w 0x1b3c259800f1282 0x29455b89370bea 0xac04a85670b52 0x1fe49782b7001e))) (q (q (w 0x95435a883b0545 0x38a052c1cb090a 0xbe4382836d06ca 0x27943b0882517c2) (w 0xe8c3e787cd144e 0x8940528ab7126e 0x1964336867d058a 0x1174118805d19c6)) (q (w 0x10ec2238bbb10f6 0xadc03f841d0862 0x1b1425986cf0bea 0x24ec49789411272) (w 0xac2b382bd1262 0x173202ec00f012a 0x6e203fc1f9038a 0x4fc09e8015023e)))) (q (q (q (w 0x240c5408be10e0e 0x1e344128ae71042 0x11a43f987e90fde 0x33f2052c5b10d8a) (w 0x31aa064c567091a 0x5a43f780a51042 0x24dc2d880df0166 0x24bc49d892b156e)) (q (w 0x10ec41d8254814b 0x29404881f9054e 0x20fc45d81bd015e 0x2542b38117021a) (w 0x12cc00789410056 0x24bc2fa86cf1262 0xd41b68512814b 0x16c43b0890301c6))) (q (q (w 0x1b1449d8ab7126e 0x24bc2fa86cf0966 0xadc0524035944e 0x17427982bd1272) (w 0x159c220809080bb 0x246007802b012a 0x119c23486590351 0x9c0368a490666)) (q (w 0xdfc44c80df020e 0x317427a899306c2 0x13cc22084c700ea 0xac04a856718ae) (w 0x24c425b86cf001e 0xac0488117126e 0x17415e89390dba 0x4ec3a3848280bb))))) (q (q (q (q (w 0x3c01586d900ba 0x100404e82a280bb 0x67c09182b70d22 0x32840ae840d091a) (w 0x1ac44fa85250272 0x6dc20a872f0df6 0x21c26084570192 0x254015856700ba)) (q (w 0x94c10b4091801e 0x6f407c80f1004e 0xa2c08b82a102e2 0x174015883f056e) (w 0x2760078095057a 0x1fe1a9864900fd 0xc04535865104ad 0x24dc5bc86130cb2))) (q (q (w 0xadc145811700fe 0x121c21d87fb1052 0x14fc2b585611776 0x24bc49c8369013a) (w 0x1b6401584ab057a 0x29c02e800f012a 0x10c040407f8122 0xd1c0ed8009099a)) (q (w 0x2742b585611776 0x174048807f057a 0x10e00780950056 0x19945ef8abd08f5) (w 0xac08b832880bb 0xaf40078043012a 0x2af402e823280ff 0x2eec21d8665040a)))) (q (q (q (w 0x115415e807f0ad6 0x3c01580950086 0x322007c02b022e 0x13040db8735082a) (w 0x9a021c56708ae 0x1e006800b000e 0x130458f810b0ee2 0x3c020802a8017)) (q (w 0x8dc11d8218801b 0xae4e88154801f 0xa8a03fc1bd06bd 0x1f2c49840818386) (w 0xf5c14b8bba8123 0x2adc49b844f056a 0x1b6438080ab19d6 0x1b3c35f892b0056))) (q (q (w 0x279451385f50122 0x2b1442388251092 0x3449c8029109e 0xae15e892f1262) (w 0x13fc01a82b70441 0x2094562802b1282 0xa44248847109e 0xaf44988939125e)) (q (w 0x120a015c653001a 0xd204ac6d90362 0x6f4057850d0442 0x211c4128849056e) (w 0x34014884f158a 0x250449c8267125e 0xaf44988483012a 0xa617986d90056)))))) (q (q (q (q (q (w 0x1a015c4af02a9 0x33ac0d585b5058e 0x1b411e40358156 0x6641b083b3020e) (w 0xabc3d483331072 0x24dc20e85090a9e 0x25041108add0efe 0x5cc5d28075006a)) (q (w 0x289c42c8825102a 0x22ec4248847109e 0x1b3c087810d0dbe 0xaf44958939126a) (w 0xe3c38e800d01ce 0xdc35f82b70052 0xaf4048402b8056 0xd2015c02b012b))) (q (q (w 0xa040cf4035856e 0x317427a8c2b05a2 0x6f4037844100ea 0x43c0868267020e) (w 0x159c2208c5719b6 0xa415b8035098e 0xfb2015c0950056 0xac15b82bd0442)) (q (w 0x7ac6ac402b87ce 0x25615b8294806b 0x1a014c0290056 0x1ab402e86af0876) (w 0xae22a85671706 0x17613586b50455 0x7a402e804b0241 0x1a025c26b0d6a)))) (q (q (q (w 0x2c54332823105ba 0x17613f8665040a 0xc04535826505dd 0x81414581e9055a) (w 0xafc01482b7013b 0x1ccc37c80068053 0x862052c5671942 0x29e0368203038e)) (q (w 0x202055c0f502e9 0x43c083802701f2 0x20601482b70516 0x2ea015c2050055) (w 0x67c237808300d2 0xc2417b826500de 0x10c005830114d6 0x6dc24689a10032))) (q (q (w 0xac06489f50a4a 0x66260808708ae 0x22ea015c2bf0101 0x10e05b889902da) (w 0x2902037c7c31311 0x1a040c65d0826 0x1a2c356866f01b6 0x24c23c40838d26)) (q (w 0x24d427f8940810f 0x20a057c9310127 0x2622041cc8b0c8e 0x1bd404140b78eaa) (w 0x2ff413f8c8b03f2 0x41c0368c848107 0x9fc6d540bb83a2 0x13cc15980c99952))))) (q (q (q (q (w 0x36e1588533127e 0x922055c0ab16a9 0x16c42f88bc3036a 0x280c41286ed0da6) (w 0x834010821081bf 0x37c4dc820503d2 0x24044458c49101a 0x9fc39d895b137e)) (q (w 0x434467897316aa 0x22c01340df935e 0x268c06f84c318ca 0x272c4c280ab020e) (w 0xac449f84f30416 0x141c45784f70a06 0xacc4d189cb09fe 0x7da055c53301b6))) (q (q (w 0xac449f805d80ba 0xacc29980ab139a 0x157c2b283148157 0x130422b808681b7) (w 0x13cc457850d130a 0x24fc05580ff1396 0x24fc0558ce10562 0x53c4ee40878562)) (q (w 0x2ca404340df8642 0x33c46da40878156 0x9fc04181f90c8e 0x277415582788107) (w 0x9fc5aa80690632 0x1a6500810d0342 0x1d42228cb71b55 0x7dc4e640ab84fe)))) (q (q (q (w 0x8fc0df8b5481c7 0x32a4327814501cf 0x9fc500831913ba 0x147400340f580d2) (w 0x3042c940078a5e 0x233c0b985510e76 0x222c07e8429021a 0x3064b9805d139a)) (q (w 0xd44ee808501cd 0x3044346403584fe 0x286c040865909be 0x27c44dc86d30c6a) (w 0x256c4df89af0176 0x308416b82cd04fe 0x1b1c39d89ef0c7a 0x1d42a880870dda))) (q (q (w 0x2040538b548103 0x2034501827f0182 0x27bc31e80350172 0x27342a886ed0e76) (w 0x233c0b986c700ba 0x308414c8087021a 0x233c0b986c7010e 0xd602e89cd021a)) (q (w 0xd3c1e6837708e1 0x1d0c5aa827b00da 0x272c01a849718da 0x36744d1806901ea) (w 0x10f42d640358566 0x130418f810b06ba 0x8c10c405d833a 0x1982011c1f9038e))))))) (q (q (q (q (q (q (w 0x922034c20503d2 0x26bc03489b90be2 0x13044ad89bf0046 0x222c03d807d16aa) (w 0x20944b9827f00ba 0x47409f88571406 0x1e340b4813d023e 0xb64376870d10c2)) (q (w 0x37407f89cb0d8e 0x22bc19f88cf010e 0x17601a893f19c2 0x91c04d865f04a1) (w 0x1d3c3ba81d705d2 0x7e43c982110eae 0x8b40dd869d066a 0x11a44d781af002a))) (q (q (w 0x357c05986a301d2 0x47c08d805d130a 0x5a409e813f023a 0x280c517833f119e) (w 0x218442b885d0f1a 0x256c4df80870e1a 0x3744b9827f0d8e 0x1bb467088af05b2)) (q (w 0xd449f80ff1396 0xd9c210840a802b 0x2d2438f85d480bb 0x215c16f8791104a) (w 0x1c3c113831910c2 0x1694096863d04ee 0xe2436985b10be2 0x1a44d789b91342)))) (q (q (q (w 0x2d541b080110046 0x256c4df81b717ae 0x222c67088af12e6 0x272c376827f03a6) (w 0x115c19f88cf01fe 0x1743ac40238982 0x46c03d87a5167e 0x1c8417382e902a6)) (q (w 0x6c04b813d027e 0x1df43c28af70f12 0x207c165401b85b2 0x1c3c42b885d104a) (w 0xfdc107863d03ae 0x3141aa8025003e 0x16c42f88b5503ba 0x1b1c04389b90da6))) (q (q (w 0x1bb445782d912e6 0x1ca00fc0350982 0x96106810f00d2 0x9400f801b0231) (w 0x167406d83d7135e 0x8c29f84e30202 0x256c4df80870016 0xb6406e89730d8e)) (q (w 0x5e407e80ff1396 0x22bc13f81d31116 0xcfc467801519c2 0x1c3a005c035127e) (w 0x216414e8469050e 0x1df435487b1144e 0x7e4363811915ea 0x26bc3cd80b2802b))))) (q (q (q (q (w 0x26146af80150037 0x25cc04386ed0016 0x3fc4e582d901ba 0x74c445817901fa) (w 0xd449f8ce1115e 0x357c139801a8017 0xbdc00c80a5130a 0x5e400589cd0ace)) (q (w 0x3740e9888b01fa 0x21c4b98ce1115e 0x2922005c93f006a 0x9c036821917c6) (w 0x22c083801580ea 0x24fc13f800b098e 0x2e15882b3006a 0xc6a00cc7491395))) (q (q (w 0xa9200dc19b01be 0x7e0b9855117b6 0x2e6f082070015 0x8e44580fd16a5) (w 0x412012c4a50859 0x280c2aa8cc7028e 0x301a01ac55313ce 0x176159893f04fe)) (q (w 0x26bc3d4839903d9 0x140a08aff05d6 0x26fc4ad80010106 0x107c6ab407386d2) (w 0x163408f811b07be 0xb64283813d027e 0x14c02c80731396 0x26fc4ad80dd0232)))) (q (q (q (w 0x152c0b984a5127e 0x2c4ca805d119e 0x16629880c880a7 0x4642c6883d0739) (w 0x25cc44580fd0852 0x14c48088ae80e7 0x1cc1598985127e 0x20a440680d3130a)) (q (w 0x1e143c68a2715ce 0x1ffc3fb87fb13ce 0x26e45ec836904d2 0x233c2a58173094a) (w 0x136c4b9899500ba 0x2f2029c00b0b12 0x38441c8327153e 0x22408c87a90fb6))) (q (q (w 0x294442b877b101a 0x1bb4061842d0282 0x8344e683e3009e 0x9fc10281e90096) (w 0x129449f89bf12b6 0x174467854b02e6 0x272c36385cf12e6 0x2c4ca8053011e)) (q (w 0x2ac0d0404b8566 0x272c17e80591402 0x30c0fe4053927e 0x19643df81fc80b3) (w 0x26542c9841d0d22 0x2c4ca854b0016 0x1e14501881900b2 0x233c0b984a50ef6)))))) (q (q (q (q (q (w 0x24fc4ca827f00ea 0x1742c4804b00a6 0x1641fd40738016 0x233c2a584a5115e) (w 0x14c49f827f132a 0x12c005805d0b12 0x65c11c871080f7 0x15410c888b03aa)) (q (w 0x440708119009e 0x1ec02c89f106de 0x15542ba84890d42 0x5cc25289bf07e6) (w 0x9fc03a88cf0a96 0x24fc4ca8bd91372 0x2c02e858900a6 0x12c0048073135e))) (q (q (w 0x197416b897080ab 0x1b1c37687bf00b6 0x16452883db01c6 0x1fac42c880d10d6) (w 0x26bc02a87f713ce 0x5cc252895b0012 0x26e413f88cf0a96 0x14c49f899517b2)) (q (w 0x2c02e85890096 0x2614072820880ab 0x2f6402986c700aa 0x233c2a584a50b12) (w 0x12c005899500ba 0x34411c814c80a7 0xab4077800713ba 0x2c2c1498985115e)))) (q (q (q (w 0x27340368c850366 0x15c10680990422 0x14c04789cb03d2 0x129449f807504fe) (w 0x233c0b9800b132a 0x1e159804b00ba 0x1ac432c85db16e5 0x14fc17b8d950e6a)) (q (w 0x34dc07d89cd0d4a 0x1dec4f3882512b2 0x74c45780dd0046 0x26e45ec836919c2) (w 0x2c4ca805d119e 0x24fc4b980071346 0x84401083948047 0x8140f4820d03a6))) (q (q (w 0x1c4d1827f0046 0xd02010c2b3127e 0x2f243964023889a 0xc6402782df0232) (w 0x344c1a38657001e 0x8c4c28009099a 0x3fc4e586ed0ab6 0x18f4005899517b2)) (q (w 0x1d43488659164e 0x37413f80210882 0x24fc67088af02d2 0x17446780071346) (w 0x12e159893f01c6 0x24108823b03a9 0x8c4c281e900d2 0x273407f89cb0dda))))) (q (q (q (q (w 0x18f40058995011a 0x12c12d827f164e 0x1c4d18021071e 0x177c4574021927e) (w 0x268c49f827f0042 0x2c1a010c2b3000e 0xbdc33a83cd0dfe 0x87c0458319002a)) (q (w 0x16d41a38657043a 0x2424b80ff1a26 0x1a44593849f130a 0x1c4d1844104fe) (w 0x840fd8075127e 0x842011c00b132a 0xf1c32b823b03d2 0xcdc1ae8d330b0e))) (q (q (w 0x9fc5938023011a 0x2614004805d00ea 0x265401081fb093e 0x1c4d180ff0016) (w 0x1e15882b3127e 0x1d40b8800f164d 0x1a6c65c400b907e 0xda42fc8aa2801f)) (q (w 0x6600080188043 0x265a011c52305f9 0x19c013404b848a 0x40c013405380da) (w 0x35c1cf40558212 0xacc103800680af 0x1662528154800f 0x16e100815b0349)))) (q (q (q (w 0x1763cb824f1339 0xab2034c15b130d 0x152413a407383c2 0x9203dc8c71196) (w 0x24e449a8b09040a 0x250c0158932804b 0x1e15b80068057 0x1de4614803b0f51)) (q (w 0x1a2002c181000a 0x3ac023818b0152 0x11e01489888077 0x2064c581cf1265) (w 0x2f82041c041125d 0x9a042c0ad0c7e 0x14c5248a53069e 0x882043c4cd00ea))) (q (q (w 0xc62046c007057e 0x1c110408f84c2 0x24fc211808e812f 0x2344e580970572) (w 0x250a047cb25000e 0x1c1fc4099826e 0x296003828e8137 0x52427b8c9b02f5)) (q (w 0x1efc044858f02c2 0x129c35d800d0a92 0x211c501884910b2 0x226376884f102a) (w 0x7e40f3803f0429 0xa2c03c8027014f 0x1c15f81c5014a 0x29e0538a5e8157)))))))) (q (q (q (q (q (q (q (w 0xa2c0e280a500f2 0x2d52056c0070156 0x1c055828b00f2 0x71405280a68167) (w 0x2ac14580790572 0x15240ef40a5800e 0x141c0be83690e76 0x2b4c0d3872a814f)) (q (w 0x11d43188a5f08a2 0x268c26d80a7139a 0x5c45780ad022e 0x92c052893f051a) (w 0x26e403c80b3132a 0x244b980510516 0x1c04787010156 0x1d7c3554009964a))) (q (q (w 0x63c16985d305c6 0x33c1528c8301b2 0x1bb42a4812515ae 0x11340c386c50962) (w 0x139c0254079800e 0x1940358026811f 0x1bc50780c680cb 0x1c151406b89e6)) (q (w 0x29600382a080df 0x3da055c007054d 0x1c07840ad800e 0x2e600380f88167) (w 0x73205dc0070515 0x1c1af40bd800e 0x31600383728183 0xe4a063c0070701)))) (q (q (q (w 0x1c09a40c9800e 0x34e00383a4819f 0xec206bc007074d 0x1c0ff40d9800e) (w 0x376003831c81b7 0xa6a06fc00707b9 0x1c1ff40e1800e 0x39600383c881c7)) (q (w 0x1142073c0070855 0x1c23640e9800e 0x3be003847481d7 0x142078c00704c1) (w 0x1c0664051800e 0x28e00380a2819b 0xa3200ec0070039 0x1c07640f5800e))) (q (q (w 0x5e003801681db 0x70a079c00701e5 0x1c01940f7800e 0x3e600381bc8067) (w 0x1c203fc00700fd 0x1c0174071800e 0x1e003809c805f 0x272a04ec0f3004d)) (q (w 0x23c17e40f3831a 0xbc44ca408f8276 0x11e023898481fb 0x4064ca80291331) (w 0x2e9a015c02b127d 0xae404b410385ca 0x26f416189cc820b 0x24023809700a2))))) (q (q (q (q (w 0x4363a4804c8217 0x2ec09280d50149 0x1f4c02488ae8227 0x24fc2fb80908093) (w 0x43c06341199272 0x47e046811d932a 0x233c047816b1345 0x1204004808d130a)) (q (w 0x45c028811f17b2 0x19245904121812e 0x7cc600812f0252 0x3c4156809700a2) (w 0x9c064802d017a 0x273405d8107021e 0x414080802b011a 0x31a015c0090242))) (q (q (w 0x42c014893f01de 0x41400481210056 0x14400481188057 0x47c2408105012e) (w 0x6144c8888a805b 0xcfc4d1811302ce 0xb4078811f0056 0xb6004808d130a)) (q (w 0x1434411853f0bc1 0x18c407087d3115e 0x127c1be802d0216 0x5c0468985011e) (w 0xac08f848117b2 0x2c9402880bb0012 0x3ac06e80268013 0x2cc05c8026802f)))) (q (q (q (w 0xb607b806e8057 0xae45aa80518172 0x1be05d82bd130a 0x1bc046c2bd1329) (w 0x43c028817e80df 0x24fc4998bb70176 0x9a037c06f1262 0x43c047c0e7018a)) (q (w 0xfb40f482ac812f 0x2ec4ef815105be 0x2435f86cd001a 0x2f42a88bc4817b) (w 0xafc04b8aeb1132 0x2f603782bd126a 0x22bc081820b13bd 0x268c36480b5012e))) (q (q (w 0x1c7405e893f135e 0x24ca037c00900de 0x2aa037c06f011a 0x43c00b408d81ee) (w 0x2e404640978176 0x23c591408d804e 0x2ec08780d301ba 0x5fa04bc097011f)) (q (w 0x23205ac10f01ee 0x3b404e408d81d6 0x302055c0ab013b 0xafc03840b5816a) (w 0x8d2037c11d00de 0x2e60698a010286 0x1ba05ec20700dd 0xae449740c5822a)))))) (q (q (q (q (q (w 0x2f4037809f018a 0x1b640178164818b 0x2403784c501ae 0x17a017c0c5071e) (w 0xbc047405f835e 0x684141801e805f 0x12ec07e86d3118a 0x3d445185071402)) (q (w 0xae4499809f0162 0x12c4c580bd0db2 0x5a00fc06f005e 0x7c17a804b81b6) (w 0xae4499809f0162 0xbc05e806f0176 0x1b54044822e803f 0x2a40b7402f8946))) (q (q (w 0x1be27383e70902 0x11f2044c1e70119 0xac22d80e90756 0x88c03b806700a6) (w 0x345203bc07517fa 0x4443cc88290062 0xda42f880050ff6 0x136c4b980fb01ae)) (q (w 0x20342c784f300ee 0x1b542d883170c62 0x256c02c80c30a92 0x24fc0c389af137e) (w 0x38c45780bb00a2 0x7c24082fd0112 0x86c05f40058012 0x4444458045007e)))) (q (q (q (w 0x136c4b980d71892 0x164c279841d00ee 0xbfc40681c90346 0x26e4156827505be) (w 0x2ec0718089000a 0x272c17e818700fe 0x1524240806f127e 0x2400f80590186)) (q (w 0xc606c8898800b 0x2ec2a485ef0322 0xfe004893b126e 0x9440686370061) (w 0x7c02c8549007e 0x3e40f840258176 0x22ec0f482ad05fe 0x24402685ed07da))) (q (q (w 0x2ec15e80251262 0x7c06186d50902 0x26e2012c009000a 0x30c403c880d04ea) (w 0x22bc07a898509fe 0x24fc36181870426 0x1bb401289bf135e 0x1b540618059000a)) (q (w 0x81c004801f0a92 0x24fc0548940800b 0xae415f893e804b 0xae40024031800a) (w 0x1468f8940800b 0x3d444c403f8062 0x16454c892f014e 0x7c01f80051272))))) (q (q (q (q (w 0xbfa01fc0310f2e 0x27403280db09fa 0x61443d80d301da 0x22ec0ec816715d6) (w 0x31ec39d82ed009a 0x2bc49c89410932 0x1449b8d1f1262 0x1b540188797007e)) (q (w 0x16004801f0a92 0x722018c0cd1395 0x59c279831905be 0xc45008235003a) (w 0x30c002848100b2 0xb6c6c1401d803e 0xa9450d81df0582 0x141c175800f13e2))) (q (q (w 0x1bb42a486d502fa 0x1adc609400f8d86 0x116045808c807f 0x2b406c80f7007d) (w 0xba01fc0090136 0xbe00488a71136 0x1ec1cd840307e5 0xb0416d89e71406)) (q (w 0x2b5c50d880d049a 0xbc2838637054a 0x16437685490daa 0x28c00f83cf0d76) (w 0x5cc095402f800a 0x1440138109005e 0x3c457402f8176 0x256c4df89af001f)))) (q (q (q (w 0x136c06b803f005e 0x142408059008a 0x2400e801f0186 0x3d4007402f857e) (w 0xbc4ad89bf135e 0x7c061801d00b2 0x5f4098400f8012 0xab417a8950805f)) (q (w 0x25f40f48037009a 0xfe00480bb1352 0x8bc4bf8275108d 0x152436a803f01ca) (w 0x25405182bf079e 0x22bc3e9802e807f 0x261402688cf0e52 0x3c00e8059007e))) (q (q (w 0x7c2a486d50186 0x11cc069400f800a 0x26c4372801d846a 0x2cb4069402f8012) (w 0x184c16f83d3007f 0x18425085491376 0x280400e81670176 0x7601787970dca)) (q (w 0x2564026c0d513f5 0x59c17a88d101a6 0x26ec05d8a010c26 0x1204017801d0142) (w 0x18425087970a92 0x1204672809f040e 0x14007809f071e 0x29c453401d803e))))))) (q (q (q (q (q (q (w 0x2425089a901ea 0x30411d868e805f 0x196406f89dd083a 0x15244e986130042) (w 0x2ec2ff873b0942 0xd2010ca0102ce 0x9340bd82db059e 0xa9450d8ad7101a)) (q (w 0x26d445485070c6e 0x27c40c1802112a6 0x1b5450080f502ce 0x1bb4250830f0a92) (w 0x1b0c2ff80610e76 0x1e5c04f8207005e 0x27c1c78ce48043 0x3c00e80210902))) (q (q (w 0x24d2002c01f000a 0x2672007c0050312 0x231c2ad8959035a 0x14401381e70212) (w 0x2ec0028155003e 0x211c06b82bf13ce 0x28c1c7812709b6 0x7c24089a3001a)) (q (w 0x2400780051336 0x231c0eb8b2e803b 0x279c412895916ea 0x2ec00f80051336) (w 0x59c030803f0012 0x27c4ce8a01040e 0x554007801d0f2e 0x28c329401d800a)))) (q (q (q (w 0x25ec4cd80370bf6 0x24002801f003a 0x3c009809e8043 0x844d18797133a) (w 0x744bd899b003e 0x24da002c009000a 0x2400282bd0082 0x2ec0288054801f)) (q (w 0x3c41589ae803b 0x212007c009000a 0x7e2f786bd001a 0x292010c02b10f9) (w 0xaf4040402f8166 0x142c48097132a 0xfe0028117040e 0x1a401d80310049))) (q (q (w 0xc60c584810b12 0x121c5e1814704e1 0xfc36a855b1a8e 0xec35281768077) (w 0x78c03b403b9ad6 0x22ba010cbfd0042 0x16616a80a5015a 0x42404e802d0c61)) (q (w 0xec007402d8176 0xee01f84ab001a 0xfa41ea800101e5 0x156c00285891406) (w 0x8c010400185ca 0x2ec02886308043 0x54029827c80cb 0x2134279826301d2))))) (q (q (q (q (w 0x16403288cf140a 0x133401089cb0d86 0x45c240800f00ea 0xfc15e80330176) (w 0x46c6a74015800a 0x1ffc3c8815702b2 0xda413487950ac6 0x7ec4ad84810be2)) (q (w 0x36f42f4402192e6 0x81410686690d22 0x43e680211372 0x904111855b05ca) (w 0x18c45fe88af119e 0x3c01180e30112 0x2ec02880330902 0x540fd82bd022e))) (q (q (w 0x143a010c03f000a 0x121c31f8363167e 0x1e4454e870b0486 0x21a422988570452) (w 0x2814426826d10da 0xb941ea8b9b0002 0x1b5400285890ab6 0x3c36186ed007e)) (q (w 0x272c02c8dd10e7a 0x540fd89730042 0x14415e89bf12b6 0x1408b803f08c6) (w 0x233a000c0330176 0x127c0248b9b005a 0xaf44c284e7089a 0x1408b803f0002)))) (q (q (q (w 0x60028117040e 0xc401280ff01e5 0x7c32e40158b12 0x279442c8177006a) (w 0x1e3c424884705ce 0x16c42f786df02c6 0x3c36186ed0daa 0x24ec49584ab001a)) (q (w 0x21a00fc03f0ab6 0x22ea010c0bb005e 0x24e400f801d803a 0x1408b80450042) (w 0x7c01d40218002 0x21242fd8117003a 0x49c4238a0313ce 0x400280210106))) (q (q (w 0x1c4007803f001a 0x24fa006c005022e 0xfc00a800d00e2 0x360008005022e) (w 0x23d200ac0410009 0x233c24f87d30a1a 0x1b0c1818015130a 0x120c09d801b067e)) (q (w 0x3c2c4800d00b6 0x45c01f86d50902 0x45c1038001000a 0x2ec0254001800a) (w 0x9c0678b06800b 0x2ec1838072801b 0x36015800c801f 0x79c156807f14d5)))))) (q (q (q (q (q (w 0x3605d8051001a 0x16d400680970201 0x415e89cd0b9e 0x99410740158012) (w 0xab41808a6b01f2 0x25cc05d81e700ce 0x11c4d780150026 0x173c2da89cd001a)) (q (w 0x6e0048001057a 0x3e45358af90449 0x9c05580cf01a2 0x1204007801b108a) (w 0x5415e89cd00aa 0x13c005400f8002 0x14344118af50a7e 0x25cc00788af0fa6))) (q (q (w 0x233c08689a30026 0x26bc364803300aa 0x127c22684e717b2 0xaf44e6800d008e) (w 0x400a85cf0b6a 0x1f4031400f8012 0x2bd4245836f06e2 0x256c4df82590236)) (q (w 0x173c5ec89af0d92 0x1fa44f3849f089a 0x1fcc3c6813f027a 0x139c457850d0196) (w 0x1cca009c0090fa6 0x2734184870d0dd6 0x2c4d1401b8002 0x208c29f801b0032)))) (q (q (q (w 0xe3c0368013119e 0x2f644d786c90066 0xb543e98011093e 0x299c42f84e70a1a) (w 0x3dc05588af0196 0x34023800f0006 0x173c2da82bd139a 0x2e0048001002a)) (q (w 0x17c41b4833900ad 0x1fbc573800b12e6 0x2ac45780cb0fd2 0x127c007800301ee) (w 0x16c40068047002a 0xaf44ad89af139a 0x2400085cf0b6a 0x273400389b88007))) (q (q (w 0x81c0008003057a 0x401c80c08007 0xdc05a826e8017 0x26cc4e680a30bf6) (w 0x400580031286 0x16d4006400f8012 0x240078047000e 0xb8449f40078002)) (q (w 0x3c00384630052 0xafc001c2070006 0x1c54c89cc800f 0xa006c00112ee) (w 0xae4001400f822e 0x4e07780168023 0x4405d8a99127e 0xbb2006c00d000e))))) (q (q (q (q (w 0x3400389730572 0x64c023400d8006 0x171a006c001001a 0xc4c6004015826e) (w 0xac164401785ee 0x115c07a80ef1802 0x645c9893e8033 0x35c0af4015802a)) (q (w 0x136c0778c011402 0x660048015127e 0xda4052804d07e5 0x2ec45d89390086) (w 0xc3cb84a900c2 0x12009c0bb0026 0x5c02e40058612 0x14009899b126a))) (q (q (w 0x9bc254801901ea 0x4405d8007002a 0x24006838f0016 0x300449840058002) (w 0x26240e08c230572 0x341c78005008e 0xc08b80010006 0x2732003c463000b)) (q (w 0x400189430576 0xa4008893e8017 0x302005c0070016 0x354006c03d035e) (w 0x24e4265892f014a 0x26404989370f2e 0x4449a80bb0016 0x2ca40008009000a)))) (q (q (q (w 0x2ec400540138016 0x2c0098ce4802b 0xc08b8007002a 0xc15f89cc8017) (w 0x4e00582910002 0x17c44740158f2e 0x2e448080b70182 0x400180051366)) (q (w 0xe004800b000e 0xc522806b0019 0x27c4d989bd134e 0x400580050026) (w 0xe00a8009000e 0xc00581950025 0x3444000801104de 0x4c14480070026))) (w 0xf0016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h75 h76 h81 h91 h94 h120 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2756097 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3737,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1007 28),(R u37 Z1962 37),Z2667⟩,⟨⟨Z284,Z3908,Z284,Z284⟩,(R u120 Z1227 120),Z2170,(R u120 Z2895 120)⟩,⟨⟨(R Z511 u76 76),Z4026,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u91 Z1592 91),Z2342,Z3158⟩,⟨⟨Z793,Z4118,Z793,Z793⟩,Z1801,Z2431,Z3436⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2018,Z2689⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2228,(R u57 Z2924 57)⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2366,Z3220⟩,⟨⟨(R Z825 u76 76),Z4136,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1843,Z2474,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u120 Z2054 120),Z2771⟩,⟨⟨Z405,Z3969,Z405,Z405⟩,(R u21 Z1449 21),Z2250,(R u57 Z2950 57)⟩,⟨⟨Z701,Z4077,Z701,Z701⟩,Z1732,Z2383,Z3271⟩,⟨⟨Z922,Z4157,Z922,Z922⟩,(R u37 (R Z1888 u5 5) 37),Z2579,Z3619⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1180,Z2112,(R Z2829 u56 56)⟩,⟨⟨(R u12 Z473 12),Z3997,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1557,(R u37 Z2285 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u75 Z761 75),Z4101,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1765,Z2411,Z3331⟩,⟨(R u91 Z967 91),(R u37 Z1910 37),Z2630,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3755,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u37 Z1974 37),Z2677⟩,⟨⟨Z292,Z3913,Z292,Z292⟩,(R Z1256 u27 27),(R Z2193 u11 11),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4031,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u91 Z1598 91),Z2346,Z3179⟩,⟨⟨Z797,Z4123,Z797,Z797⟩,Z1814,Z2435,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),Z2029,Z2693⟩,⟨⟨Z346,Z3954,Z346,Z346⟩,(R u91 (R u75 Z1379 75) 91),(R u12 Z2232 12),(R u57 Z2928 57)⟩,⟨⟨Z654,Z4049,Z654,Z654⟩,(R u37 (R u1 Z1677 1) 37),Z2370,Z3235⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4141,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1855,(R Z2485 u128 128),Z3536⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3859,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1140 21),Z2059,(R u120 Z2791 120)⟩,⟨⟨(R Z429 u11 11),Z3973,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1493 85),Z2255,(R u57 Z2954 57)⟩,⟨⟨Z719,Z4082,Z719,Z719⟩,Z1750,Z2388,Z3280⟩,⟨⟨Z926,Z4161,Z926,Z926⟩,(R u101 Z1892 101),(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,Z1213,Z2139,(R u120 Z2839 120)⟩,⟨⟨Z478,Z4006,Z478,Z478⟩,Z1573,(R u101 Z2307 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u12 Z778 12),Z4105,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1773,Z2415,Z3341⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R Z2645 u123 123),Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,(R Z1037 u92 92),(R u101 Z1987 101),Z2681⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R u75 Z2205 75),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4036,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,Z1609,Z2353,Z3192⟩,⟨⟨Z811,Z4127,Z811,Z811⟩,Z1820,Z2459,Z3467⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,(R u21 Z1085 21),(R u120 Z2045 120),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z365,Z3959,Z365,Z365⟩,(R u28 (R u12 Z1406 12) 28),(R u12 Z2236 12),(R u121 Z2941 121)⟩,⟨⟨(R Z670 u69 69),Z4068,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2374,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z896,Z4146,Z896,Z896⟩,Z1866,(R u57 Z2490 57),Z3564⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3864,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1154,(R u57 Z2074 57),(R u120 Z2795 120)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3979,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1513,Z2263,(R u57 Z3002 57)⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,Z1754,Z2392,Z3318⟩,⟨(R Z932 u81 81),(R u101 Z1898 101),Z2600,Z3654⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3892,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1218 120),Z2150,Z2849⟩,⟨⟨Z495,Z4017,Z495,Z495⟩,Z1583,Z2325,(R u57 Z3118 57)⟩,⟨⟨(R u12 Z783 12),Z4109,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1785,Z2420,Z3388⟩,⟨(R u91 Z982 91),(R u101 Z1937 101),Z2650,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R u120 Z2685 120)⟩,⟨⟨Z309,Z3946,Z309,Z309⟩,(R u28 Z1300 28),Z2224,(R u57 Z2917 57)⟩,⟨⟨(R u12 (R Z587 u11 11) 12),Z4040,(R u12 (R Z587 u11 11) 12),(R u12 (R Z587 u11 11) 12)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2359,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z818,Z4132,Z818,Z818⟩,Z1837,Z2466,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1108 85),(R u120 Z2049 120),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z401,Z3964,Z401,Z401⟩,(R u28 (R u12 Z1411 12) 28),Z2240,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,Z1726,Z2378,Z3265⟩,⟨⟨Z904,Z4151,Z904,Z904⟩,Z1870,Z2562,Z3598⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3874,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z2806⟩,⟨⟨(R u12 Z463 12),Z3987,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1519,(R Z2273 u76 76),Z3052⟩,⟨⟨(R Z749 u11 11),Z4094,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1758,Z2399,Z3325⟩,⟨Z943,(R u37 Z1906 37),Z2618,Z3663⟩⟩,⟨⟨⟨Z258,Z3901,Z258,Z258⟩,(R u120 Z1223 120),(R Z2166 u122 122),(R u120 Z2888 120)⟩,⟨⟨Z505,Z4022,Z505,Z505⟩,Z1587,Z2333,(R u121 Z3143 121)⟩,⟨⟨(R u12 Z788 12),Z4114,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1797,Z2426,Z3417⟩,⟨Z992,Z1958,Z2657,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1012,(R u37 Z1969 37),(R u120 Z2674 120)⟩,⟨⟨Z285,Z3909,Z285,Z285⟩,(R u120 Z1228 120),Z2181,(R u120 Z2897 120)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4027,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1595,Z2343,Z3166⟩,⟨⟨(R u12 Z794 12),Z4119,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1808,Z2432,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z2020,(R u120 Z2690 120)⟩,⟨⟨Z335,Z3951,Z335,Z335⟩,(R (R Z1338 u92 92) u122 122),Z2229,(R u57 Z2925 57)⟩,⟨⟨(R Z643 u5 5),Z4045,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1659,Z2367,Z3232⟩,⟨⟨(R Z826 u76 76),Z4138,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1844,Z2476,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3840,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),Z2055,(R Z2776 u56 56)⟩,⟨⟨Z406,Z3970,Z406,Z406⟩,(R u21 Z1458 21),Z2251,(R u57 Z2951 57)⟩,⟨⟨Z710,Z4078,Z710,Z710⟩,Z1734,Z2385,Z3274⟩,⟨⟨Z923,Z4158,Z923,Z923⟩,(R u101 Z1889 101),Z2583,Z3620⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,Z1182,Z2117,(R Z2830 u56 56)⟩,⟨⟨(R u12 Z474 12),Z3999,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1562,(R u37 Z2290 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u75 Z763 75),Z4102,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1770,Z2412,Z3333⟩,⟨Z968,(R u37 Z1911 37),(R Z2641 u123 123),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z1983,(R u120 Z2678 120)⟩,⟨⟨Z293,Z3915,Z293,Z293⟩,(R u121 (R u91 Z1265 91) 121),(R Z2194 u11 11),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u75 Z556 75),Z4032,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1599,Z2347,Z3180⟩,⟨⟨Z805,Z4124,Z805,Z805⟩,Z1815,Z2456,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3791,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R Z2034 u56 56),Z2697⟩,⟨⟨(R Z348 u69 69),Z3955,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 (R u75 Z1384 75) 91),(R u12 Z2233 12),(R u57 Z2929 57)⟩,⟨⟨(R Z665 u69 69),Z4065,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2371,Z3236⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4142,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1859,(R Z2486 u128 128),Z3546⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3860,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1142 21),Z2064,(R u120 Z2792 120)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3974,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R Z1496 u94 94),Z2257,(R u57 Z2956 57)⟩,⟨⟨(R Z721 u94 94),Z4083,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1751,Z2389,Z3283⟩,⟨⟨Z927,Z4165,Z927,Z927⟩,(R u101 Z1894 101),(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,(R u120 Z1215 120),Z2140,(R u120 Z2840 120)⟩,⟨⟨Z484,Z4011,Z484,Z484⟩,(R Z1574 u27 27),(R u101 Z2310 101),Z3105⟩,⟨⟨Z779,Z4106,Z779,Z779⟩,Z1774,Z2416,Z3351⟩,⟨Z972,(R u101 Z1933 101),(R Z2646 u123 123),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1995 101),Z2682⟩,⟨⟨Z300,Z3941,Z300,Z300⟩,(R u121 (R u91 Z1277 91) 121),(R u75 Z2214 75),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4037,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,Z1630,Z2354,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z812,Z4128,Z812,Z812⟩,Z1824,Z2460,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1086 21),Z2046,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z377,Z3960,Z377,Z377⟩,(R u28 (R u12 Z1408 12) 28),Z2237,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4069,Z671,Z671⟩,Z1712,Z2375,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z899,Z4147,Z899,Z899⟩,Z1867,(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3866,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z2796⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3980,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1515,Z2266,(R u57 Z3010 57)⟩,⟨⟨Z738,Z4089,Z738,Z738⟩,Z1755,Z2394,Z3321⟩,⟨(R Z933 u81 81),(R u101 Z1901 101),Z2606,Z3656⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3896,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1219,Z2156,Z2850⟩,⟨⟨Z502,Z4019,Z502,Z502⟩,(R u91 Z1584 91),Z2329,(R u121 Z3132 121)⟩,⟨⟨(R u12 Z784 12),Z4111,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1787,Z2421,Z3399⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),Z2651,Z3715⟩⟩⟩,⟨⟨⟨⟨Z61,Z3775,Z61,Z61⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u120 Z2686 120)⟩,⟨⟨Z319,Z3947,Z319,Z319⟩,(R u28 Z1302 28),Z2225,(R u57 Z2919 57)⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2361,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z819,Z4133,Z819,Z819⟩,Z1839,Z2468,Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1109 85),(R u120 Z2051 120),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,(R u28 Z1412 28),(R u12 Z2241 12),(R u57 Z2947 57)⟩,⟨⟨Z693,Z4073,Z693,Z693⟩,Z1727,Z2379,Z3267⟩,⟨⟨Z906,Z4152,Z906,Z906⟩,(R u37 Z1873 37),Z2563,Z3608⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3875,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z2823⟩,⟨⟨(R u12 Z470 12),Z3990,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1520,(R Z2274 u76 76),(R u28 Z3061 28)⟩,⟨⟨(R u75 Z751 75),Z4097,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1760,Z2401,Z3327⟩,⟨Z946,(R u37 Z1907 37),Z2620,Z3665⟩⟩,⟨⟨⟨Z261,Z3903,Z261,Z261⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R u120 Z2889 120)⟩,⟨⟨(R Z506 u76 76),Z4023,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1588,Z2336,(R u121 Z3144 121)⟩,⟨⟨(R u12 Z789 12),Z4115,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1798,Z2427,Z3432⟩,⟨(R u28 Z994 28),(R u37 Z1959 37),Z2661,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u37 Z1970 37),Z2675⟩,⟨⟨Z287,Z3910,Z287,Z287⟩,Z1235,Z2191,(R u120 Z2898 120)⟩,⟨⟨(R u75 Z551 75),Z4028,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u91 Z1596 91),Z2344,Z3172⟩,⟨⟨(R u12 Z795 12),Z4121,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1811,Z2433,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2022,(R u120 Z2691 120)⟩,⟨⟨Z336,Z3952,Z336,Z336⟩,(R (R Z1339 u94 94) u122 122),(R u12 Z2230 12),(R u57 Z2926 57)⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,(R u37 (R u1 Z1666 1) 37),Z2368,Z3233⟩,⟨⟨(R Z828 u76 76),Z4139,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1851,(R Z2482 u128 128),Z3524⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3854,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1132 21),(R u120 Z2056 120),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1487 85),Z2252,(R u57 Z2952 57)⟩,⟨⟨Z712,Z4080,Z712,Z712⟩,Z1735,Z2386,Z3276⟩,⟨⟨Z924,Z4159,Z924,Z924⟩,(R u101 Z1890 101),(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,Z1196,Z2135,(R u120 Z2837 120)⟩,⟨⟨(R u12 Z475 12),Z4001,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1563,Z2299,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z774,Z4103,Z774,Z774⟩,Z1771,Z2413,Z3337⟩,⟨Z969,(R u37 Z1913 37),(R Z2642 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u101 Z1985 101),(R u120 Z2679 120)⟩,⟨⟨(R Z294 u69 69),Z3916,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1268 121),(R Z2195 u11 11),(R u120 Z2908 120)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4033,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1603,Z2348,Z3181⟩,⟨⟨Z806,Z4125,Z806,Z806⟩,Z1817,Z2457,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1082 21),Z2042,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3956,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2234,(R u121 Z2939 121)⟩,⟨⟨(R Z666 u69 69),Z4066,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2372,Z3237⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4143,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1862,(R Z2487 u128 128),Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,Z2260,(R u57 Z3000 57)⟩,⟨⟨(R Z722 u94 94),Z4084,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1752,Z2390,(R Z3288 u56 56)⟩,⟨⟨Z929,Z4166,Z929,Z929⟩,(R u101 Z1895 101),(R Z2593 u122 122),Z3652⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,Z1216,Z2141,(R u120 Z2841 120)⟩,⟨⟨Z491,Z4013,Z491,Z491⟩,(R u91 Z1580 91),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z781,Z4107,Z781,Z781⟩,Z1775,Z2417,Z3372⟩,⟨(R u91 Z979 91),(R u101 Z1934 101),Z2647,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1039 u92 92),(R u101 Z1996 101),Z2683⟩,⟨⟨Z305,Z3943,Z305,Z305⟩,Z1288,(R Z2217 u123 123),(R u57 Z2914 57)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4038,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1640,Z2356,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z813,Z4130,Z813,Z813⟩,Z1825,Z2461,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u120 Z2047 120),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z397,Z3961,Z397,Z397⟩,(R u28 Z1409 28),(R u12 Z2238 12),(R u121 Z2943 121)⟩,⟨⟨Z674,Z4070,Z674,Z674⟩,Z1723,Z2376,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z901,Z4148,Z901,Z901⟩,Z1868,(R Z2537 u81 81),Z3569⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z2797⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,Z1516,(R Z2271 u76 76),(R u57 Z3011 57)⟩,⟨⟨(R Z746 u11 11),Z4090,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1756,Z2395,Z3322⟩,⟨(R Z934 u81 81),(R u101 (R Z1904 u69 69) 101),Z2615,Z3658⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3897,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1221 120),Z2161,Z2858⟩,⟨⟨Z503,Z4020,Z503,Z503⟩,(R u91 Z1585 91),Z2330,(R u121 Z3137 121)⟩,⟨⟨Z786,Z4112,Z786,Z786⟩,Z1788,Z2424,Z3410⟩,⟨Z989,(R u101 Z1939 101),Z2655,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),Z2011,Z2687⟩,⟨⟨(R Z323 u5 5),Z3948,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1313,Z2226,(R u57 Z2921 57)⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,(R (R Z1656 u94 94) u128 128),Z2362,Z3211⟩,⟨⟨Z823,Z4134,Z823,Z823⟩,Z1840,Z2470,Z3514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2052,Z2753⟩,⟨⟨Z403,Z3967,Z403,Z403⟩,(R u28 (R u12 Z1413 12) 28),(R u12 Z2242 12),(R u57 Z2948 57)⟩,⟨⟨Z694,Z4074,Z694,Z694⟩,Z1728,Z2381,Z3268⟩,⟨⟨Z920,Z4153,Z920,Z920⟩,(R u37 Z1875 37),Z2565,Z3611⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3876,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z2824⟩,⟨⟨(R u12 Z471 12),Z3993,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1521,(R Z2275 u76 76),(R u28 Z3070 28)⟩,⟨⟨(R u75 Z756 75),Z4098,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1761,Z2406,Z3328⟩,⟨(R Z957 u27 27),(R u37 Z1908 37),Z2623,Z3666⟩⟩,⟨⟨⟨Z262,Z3905,Z262,Z262⟩,Z1225,(R Z2168 u122 122),(R u120 Z2891 120)⟩,⟨⟨(R Z507 u76 76),Z4024,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1589,Z2340,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z790 12),Z4116,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1799,Z2428,Z3433⟩,⟨(R u28 Z1000 28),(R u37 Z1960 37),Z2662,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u37 Z1972 37),Z2676⟩,⟨⟨Z288,Z3911,Z288,Z288⟩,(R u57 Z1245 57),(R Z2192 u11 11),(R u120 Z2901 120)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4029,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u91 Z1597 91),Z2345,Z3173⟩,⟨⟨(R u12 Z796 12),Z4122,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1813,Z2434,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2026,(R u120 Z2692 120)⟩,⟨⟨Z345,Z3953,Z345,Z345⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2231,(R u57 Z2927 57)⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,(R u37 (R u1 Z1672 1) 37),Z2369,Z3234⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4140,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1853,(R Z2484 u128 128),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),(R u120 Z2057 120),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z414 1),Z3972,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1488 85),Z2254,(R u57 Z2953 57)⟩,⟨⟨(R Z718 u94 94),Z4081,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1749,Z2387,Z3277⟩,⟨⟨Z925,Z4160,Z925,Z925⟩,(R u101 Z1891 101),(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨Z177,Z3882,Z177,Z177⟩,(R Z1204 u56 56),Z2138,(R u120 Z2838 120)⟩,⟨⟨Z476,Z4003,Z476,Z476⟩,Z1569,(R u101 Z2304 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z777,Z4104,Z777,Z777⟩,Z1772,Z2414,Z3339⟩,⟨(R u91 Z970 91),(R u37 Z1915 37),(R Z2644 u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3759,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R u120 Z2680 120)⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u75 Z2203 75),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4035,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1606,Z2351,Z3183⟩,⟨⟨Z807,Z4126,Z807,Z807⟩,Z1818,Z2458,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u120 Z2043 120),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R u28 Z1405 28),Z2235,(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4067,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2373,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z883,Z4145,Z883,Z883⟩,Z1865,Z2488,Z3557⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,(R u21 Z1145 21),(R u57 Z2070 57),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z440 65),Z3978,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1510,Z2261,(R u57 Z3001 57)⟩,⟨⟨(R Z723 u94 94),Z4086,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1753,Z2391,Z3317⟩,⟨⟨(R Z930 u81 81),Z4167,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 Z1896 101),Z2594,Z3653⟩⟩,⟨⟨⟨Z186,Z3891,Z186,Z186⟩,(R u120 Z1217 120),Z2143,(R u120 Z2842 120)⟩,⟨⟨Z492,Z4015,Z492,Z492⟩,Z1582,(R u101 Z2316 101),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z782 12),Z4108,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1782,Z2418,Z3380⟩,⟨(R u91 Z980 91),(R u101 Z1936 101),Z2649,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),(R u101 Z1997 101),(R u120 Z2684 120)⟩,⟨⟨Z308,Z3944,Z308,Z308⟩,Z1296,Z2223,(R u57 Z2915 57)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4039,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,(R (R Z1653 u92 92) u94 94),Z2358,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z817,Z4131,Z817,Z817⟩,Z1831,Z2465,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),Z2048,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z400,Z3963,Z400,Z400⟩,(R u28 (R u12 Z1410 12) 28),(R u12 Z2239 12),(R u121 Z2944 121)⟩,⟨⟨Z681,Z4071,Z681,Z681⟩,Z1724,Z2377,(R Z3263 u123 123)⟩,⟨⟨Z903,Z4149,Z903,Z903⟩,Z1869,Z2541,Z3570⟩⟩,⟨⟨⟨Z154,Z3873,Z154,Z154⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z2804⟩,⟨⟨(R u12 Z460 12),Z3983,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1518,(R Z2272 u76 76),(R u57 Z3013 57)⟩,⟨⟨(R Z747 u11 11),Z4093,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1757,Z2398,Z3323⟩,⟨Z936,Z1905,Z2616,Z3661⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,Z1222,(R Z2164 u122 122),(R u120 Z2886 120)⟩,⟨⟨Z504,Z4021,Z504,Z504⟩,(R u91 Z1586 91),Z2332,(R u121 Z3138 121)⟩,⟨⟨Z787,Z4113,Z787,Z787⟩,Z1796,Z2425,Z3415⟩,⟨(R u28 Z991 28),Z1957,Z2656,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2016,Z2688⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u12 Z2227 12),(R u57 Z2923 57)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R (R Z1657 u92 92) u128 128),Z2365,Z3219⟩,⟨⟨(R Z824 u76 76),Z4135,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1842,Z2472,Z3517⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3833,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1128 u94 94),(R u120 Z2053 120),Z2770⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,(R u28 (R u12 Z1414 12) 28),(R u12 Z2243 12),(R u57 Z2949 57)⟩,⟨⟨Z697,Z4076,Z697,Z697⟩,Z1729,Z2382,Z3270⟩,⟨⟨Z921,Z4156,Z921,Z921⟩,(R u37 Z1879 37),Z2574,Z3613⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z2826⟩,⟨⟨(R u12 Z472 12),Z3995,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1553,Z2276,Z3073⟩,⟨⟨(R u75 Z757 75),Z4100,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1763,Z2409,Z3330⟩,⟨(R Z962 u27 27),(R u37 Z1909 37),Z2627,Z3668⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3906,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1226 120),(R Z2169 u122 122),(R u120 Z2892 120)⟩,⟨⟨(R Z508 u76 76),Z4025,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u91 Z1591 91),Z2341,Z3155⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,Z1800,Z2430,Z3434⟩,⟨(R u28 Z1006 28),(R u37 Z1961 37),Z2663,Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
