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
private def s2756097 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 100949364644900102929432590) (lf 57731273269289)) (node (node (lf 42333143965709) (lf 125353990062096) (lf 42333143965709) (lf 42333143965709)) (lf 11363716796102272647188) (lf 12618104419557713788998) (lf 16040960209)) (node (node (lf 1302663) (lf 125355600674856) (lf 1302663) (lf 1302663)) (lf 17114325179) (lf 68725987057693) (lf 17114833147)) (node (node (lf 864779649745649808) (lf 138552693194836) (lf 864779649745649808) (lf 864779649745649808)) (lf 8486466157489704943750) (lf 1843297) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 53331750363153) (lf 15638241481)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 991273) (lf 66526426882121) (lf 1007735)) (node (node (lf 1286173) (lf 12080472116) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 139103322218701) (lf 16980599021)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 128106595147913) (lf 123709890961569) (lf 3457321))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 12819226767) (lf 8265082710607389065360) (lf 2056427)) (node (node (lf 1812111379) (lf 116558836432926) (lf 1812111379) (lf 1812111379)) (lf 12953493661) (lf 123709622509769) (lf 137454121795762)) (node (node (lf 105014166282395) (lf 138551351017536) (lf 105014166282395) (lf 105014166282395)) (lf 112713432342661) (lf 69825498701911) (lf 70927023841401)) (node (node (lf 127005338443943) (lf 17046683755) (lf 127005338443943) (lf 127005338443943)) (lf 1794255) (lf 107598678058756990325784612) (lf 3522881))) (node (node (node (lf 4899086345) (lf 3359103) (lf 4899086345) (lf 4899086345)) (lf 11879686289) (lf 102762089264516544363790356) (lf 1957999)) (node (node (lf 5704687637) (lf 14362001443) (lf 5704687637) (lf 5704687637)) (lf 69823350956091) (lf 14832853203) (lf 7986798679)) (node (node (lf 4362346525) (lf 117661166649416) (lf 4362346525) (lf 4362346525)) (lf 47833655336967) (lf 123710025162959) (lf 3293443)) (node (lf 97318121824421) (lf 15906513101) (lf 108203214782563847118569510) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14027448463) (lf 66527500509225)) (node (node (lf 112709673787525) (lf 136349106503696) (lf 112709673787525) (lf 112709673787525)) (lf 1564851) (lf 14564384967) (lf 16040730801)) (node (node (lf 117658348568710) (lf 136350717116456) (lf 117658348568710) (lf 117658348568710)) (lf 17114325151) (lf 68725718491165) (lf 17114816699)) (node (node (lf 303139) (lf 126458199326806) (lf 303139) (lf 303139)) (lf 44535120453641) (lf 106390194929471084095537232) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 15101206735) (lf 16712016073)) (node (node (lf 927828394321764486) (lf 10469859356) (lf 927828394321764486) (lf 927828394321764486)) (lf 1532083) (lf 66526963769429) (lf 1007699)) (node (node (lf 88521223397525) (lf 139650057355316) (lf 88521223397525) (lf 88521223397525)) (lf 1613893) (lf 139103053717661) (lf 70927023726655)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 119311039013001) (lf 1013431976714764448) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 5704933395) (lf 68726792233005)) (node (node (lf 12013707411) (lf 126454441230366) (lf 12013707411) (lf 12013707411)) (lf 16980123805) (lf 136904298930389) (lf 8121131061)) (node (node (lf 14966579355) (lf 14362894422) (lf 14966579355) (lf 14966579355)) (lf 125908377247941) (lf 69825498701855) (lf 70927023808577)) (node (node (lf 11745419399) (lf 139654889193596) (lf 11745419399) (lf 11745419399)) (lf 1053962173398220994) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 12953460881) (lf 102762974726248130400518164) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 1925155) (lf 99516339626131) (lf 99516339626131)) (lf 69823216607263) (lf 16846151899) (lf 113643749955258445950943320)) (node (node (lf 4362346513) (lf 13422649416) (lf 4362346513) (lf 4362346513)) (lf 98531217785703672605851654) (lf 123710025097375) (lf 3416479)) (node (lf 1044931881915957412) (lf 15906611405) (lf 128108608413863) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 16040845519) (lf 128108608659625)) (node (node (lf 918828892453707908) (lf 10469269532) (lf 918828892453707908) (lf 918828892453707908)) (lf 532533) (lf 1777753) (lf 130857723297968)) (node (node (lf 17044376608787) (lf 12080144436) (lf 17044376608787) (lf 17044376608787)) (lf 12953575601) (lf 139103322218715) (lf 68727732019293)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 99135164195684672269221896) (lf 106390194929471083827036192) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 14027432137) (lf 9150634525732254580904)) (node (node (lf 44531361882121) (lf 139648446742556) (lf 44531361882121) (lf 44531361882121)) (lf 16845856923) (lf 8120901717) (lf 679987)) (node (node (lf 8117288054694580748428) (lf 116561118134336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 46734143692805) (lf 9298167940976811278492) (lf 115457138711704186097745982)) (node (node (lf 810742502202318980) (lf 15772467302) (lf 810742502202318980) (lf 810742502202318980)) (lf 8560262138234951729288) (lf 1859683) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 14698586323) (lf 15906676941)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 16979959965) (lf 1117015867454570708) (lf 7852564565)) (node (node (lf 2214846493) (lf 1597547) (lf 2214846493) (lf 2214846493)) (lf 7822338331541218279556) (lf 69825364418639) (lf 70926889394241)) (node (lf 1384489) (lf 7315529805) (lf 1044961022799544484) (lf 3457353))) (node (node (node (lf 110512261111941) (lf 86871082516496) (lf 110512261111941) (lf 110512261111941)) (lf 11289668610479358230546) (lf 972894631594852500) (lf 16040911023)) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (lf 140200686117051) (lf 68725987057755) (lf 16712007896)) (node (node (lf 106113677910173) (lf 139651399532616) (lf 106113677910173) (lf 106113677910173)) (lf 127008023060679) (lf 140202699579599) (lf 3383707)) (node (lf 1044931881915941000) (lf 5436465223) (lf 1071984270166769830) (lf 3539285)))) (node (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 1712209) (lf 136904835915977)) (node (node (lf 43433863536647) (lf 10469531676) (lf 43433863536647) (lf 43433863536647)) (lf 991285) (lf 5973401685) (lf 129757943038128)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 1597507) (lf 139103053766813) (lf 14020102025499227619420)) (node (node (lf 55528894275589) (lf 15033262176) (lf 55528894275589) (lf 55528894275589)) (lf 114912455614661) (lf 123710025179345) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 14027432081) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840477) (lf 8120901705) (lf 2056371)) (node (node (lf 10551960982613844549658) (lf 126456722931776) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 97926090784102505085681668) (lf 53332690034775) (lf 140204511707326)) (node (node (lf 56627600613383) (lf 16643981419) (lf 56627600613383) (lf 56627600613383)) (lf 1695949) (lf 1876069) (lf 3211577))) (node (node (node (lf 1140924421) (lf 3441021) (lf 1140924421) (lf 1140924421)) (lf 106114751766697) (lf 8043744303020015894674) (lf 15906480301)) (node (node (lf 3557007381) (lf 12885426211) (lf 3557007381) (lf 3557007381)) (lf 1135012671697289372) (lf 1794139) (lf 8121147495)) (node (node (lf 6509830175) (lf 16913031292) (lf 6509830175) (lf 6509830175)) (lf 47834058006599) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 3288670217) (lf 5167947789) (lf 61029942616135) (lf 3244363))) (node (node (node (lf 900812293645844612) (lf 13087408144) (lf 900812293645844612) (lf 900812293645844612)) (lf 1466515) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 954848892909928580) (lf 109962437656616) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115691307167) (lf 68725987057749) (lf 8389615707)) (node (node (lf 106113677893777) (lf 126458065109076) (lf 106113677893777) (lf 106113677893777)) (lf 127008023044231) (lf 8265145767599913156766) (lf 3293455)) (node (lf 1433773) (lf 6375989319) (lf 57731273498697) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 14027448519) (lf 66527500738633)) (node (node (lf 9887797121270329483268) (lf 126453501706256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170917) (lf 12618104422856315822150) (lf 16040960177)) (node (node (lf 14429708423) (lf 126455112319016) (lf 14429708423) (lf 14429708423)) (lf 140200551866527) (lf 68725718556749) (lf 16980599003)) (node (node (lf 1008894837821505680) (lf 139652204838996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1646665) (lf 70925010329693) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 12396576851988690042896) (lf 15638241449)) (node (node (lf 113810124972175) (lf 123155772080156) (lf 113810124972175) (lf 113810124972175)) (lf 1405189058732654632) (lf 5973401673) (lf 974931)) (node (node (lf 85837127537679366701088780) (lf 15772057652) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1630403) (lf 123709890863261) (lf 16980484317)) (node (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 114912455598217) (lf 123709890896033) (lf 3506473))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 1728595) (lf 1941613)) (node (node (lf 10109185075051814354963) (lf 117658348077086) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 16980123829) (lf 136904298930391) (lf 8389599349)) (node (node (lf 10805829775) (lf 139650862661696) (lf 10805829775) (lf 10805829775)) (lf 125908377215173) (lf 53332690001951) (lf 70927023841377)) (node (node (lf 11342766215) (lf 17047576702) (lf 11342766215) (lf 11342766215)) (lf 1925327) (lf 128108474425509) (lf 3547567))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (lf 106114751733905) (lf 102762974726248130400632852) (lf 69826438291535)) (node (node (lf 29139004465157) (lf 15033172003) (lf 29139004465157) (lf 29139004465157)) (lf 69823350956079) (lf 16846135515) (lf 2039929)) (node (node (lf 6509830173) (lf 123158724870216) (lf 6509830173) (lf 6509830173)) (lf 56629748359175) (lf 140202833862871) (lf 3326211)) (node (lf 97318121808009) (lf 14832738501) (lf 108203214782563297027211302) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (lf 3020201997) (lf 14966972615) (lf 15638257893)) (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 1564839) (lf 14430134471) (lf 15906709713)) (node (node (lf 172041) (lf 138549740404776) (lf 172041) (lf 172041)) (lf 140200551768223) (lf 105180088500219139439820828) (lf 16846119099)) (node (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 44535120437257) (lf 106389051217826615441096736) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 123709085573265) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 15771861020) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532059) (lf 6510288981) (lf 1007667)) (node (node (lf 10805813403) (lf 12885450816) (lf 10805813403) (lf 10805813403)) (lf 46734412161093) (lf 9298167940976811344076) (lf 115457138711704186634747998)) (node (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 8560262142083443769540) (lf 1013431976714698912) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 14161191059) (lf 10604077086) (lf 14161191059) (lf 14161191059)) (lf 12148121757) (lf 136903762026697) (lf 8389566565)) (node (node (lf 14966579343) (lf 15033983072) (lf 14966579343) (lf 14966579343)) (lf 117111747289221) (lf 69825364451415) (lf 70927023611969)) (node (lf 15503581351) (lf 1679437) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (lf 1466419) (lf 121510599237843) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 16643981347) (lf 117108525670547) (lf 117108525670547)) (lf 11732417495893935505438) (lf 9224371956933029675162) (lf 16712007896)) (node (node (lf 6509830161) (lf 15772221512) (lf 6509830161) (lf 6509830161)) (lf 118211393167559) (lf 140202833862815) (lf 3449251)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 1071984270166999238) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (lf 1450157) (lf 14966972559) (lf 16712016103)) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (lf 8120705077) (lf 53332287348821) (lf 1071986469257216176)) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (lf 12953575585) (lf 123709890977949) (lf 70926889492573)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 99135754527523827993837576) (lf 106390194929469984315408416) (lf 3440927))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 114912724066449) (lf 893035)) (node (node (lf 114909770817673) (lf 10603487262) (lf 114909770817673) (lf 114909770817673)) (lf 12953542837) (lf 66526963769417) (lf 111830139851395718072385586)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 55530236715013) (lf 9298154428528259072156) (lf 115457138711701987074490430)) (node (node (lf 1026915284316102788) (lf 136354877866086) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8560262142083443769480) (lf 6913040483) (lf 3424565))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 14295916691) (lf 15906676909)) (node (node (lf 1946329107) (lf 139648580960286) (lf 1946329107) (lf 1946329107)) (lf 864793395117523100) (lf 1117012018962530504) (lf 7852564533)) (node (node (lf 18144022470673) (lf 1925315) (lf 18144022470673) (lf 18144022470673)) (lf 8412634141899923931268) (lf 69825364418591) (lf 70926620958785)) (node (lf 2751782949) (lf 5436448781) (lf 1062975421309026468) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 92368640737296) (lf 110512261177481) (lf 110512261177481)) (lf 1482931) (lf 990909030104334484) (lf 17114718415)) (node (node (lf 117110136348821) (lf 105564391079976) (lf 117110136348821) (lf 117110136348821)) (lf 12953575599) (lf 53332555816989) (lf 16712007896)) (node (node (lf 106113677910161) (lf 117661971955796) (lf 106113677910161) (lf 106113677910161)) (lf 118210990497927) (lf 122609976598687) (lf 3178761)) (node (lf 876591) (lf 6376005711) (lf 1071983720075411622) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 53331750412361) (lf 136904835915945)) (node (node (lf 9961593105863934074886) (lf 13087506460) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 532521) (lf 53332287348809) (lf 974965)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 565315) (lf 123709890928845) (lf 14020102025499227553884)) (node (node (lf 88253503491431971867082756) (lf 15772418144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 110514274869385) (lf 123710025179297) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 12819226791) (lf 15101206729) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 10603749406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16980074677) (lf 123709622509781) (lf 1859795)) (node (node (lf 10551960982613844549646) (lf 12885778496) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 97926681079912863791333380) (lf 69825498701915) (lf 140204511576254)) (node (node (lf 10846892702916925472774) (lf 16644923512) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1679555) (lf 59930162520133) (lf 3211583))) (node (node (node (lf 40133315338245) (lf 3473789) (lf 40133315338245) (lf 40133315338245)) (lf 11879686313) (lf 1744981) (lf 139104127590605)) (node (node (lf 5704491029) (lf 1597475) (lf 5704491029) (lf 5704491029)) (lf 1135009372759752860) (lf 8255168603) (lf 8121147479)) (node (node (lf 53328528793617) (lf 17046683715) (lf 53328528793617) (lf 53328528793617)) (lf 56630151028807) (lf 123710025195735) (lf 3227907)) (node (lf 7046832169) (lf 7315496973) (lf 108203214782563847118798918) (lf 3260747))) (node (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 103367511432038939215151174) (lf 140203773452463)) (node (node (lf 1302675) (lf 116559507521576) (lf 1302675) (lf 1302675)) (lf 140200686117039) (lf 53332555767837) (lf 8389615675)) (node (node (lf 123705863938193) (lf 14227955796) (lf 123705863938193) (lf 123705863938193)) (lf 7896134315035445444742) (lf 9371954918371161194654) (lf 3522835)) (node (lf 1532077) (lf 7449731143) (lf 57731273498665) (lf 3490135))))) (node (node (node (node (node (lf 1204357) (lf 3293535) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 14966989007) (lf 66527500738601)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 12148056213) (lf 122610110881991) (lf 16040927441)) (node (node (lf 1761439) (lf 11275165736) (lf 1761439) (lf 1761439)) (lf 12819226783) (lf 51132995575837) (lf 16980598971)) (node (node (lf 1008911880453079196) (lf 123159664394326) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 48933166964805) (lf 70925010329689) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 123709085573321) (lf 136904835899561)) (node (node (lf 113811198713999) (lf 125354795368476) (lf 113811198713999) (lf 113811198713999)) (lf 1531963) (lf 8120901719) (lf 974899)) (node (node (lf 10478164982626875818004) (lf 136351522422836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1728707) (lf 139103053717709) (lf 139105000063196)) (node (node (lf 125905692598437) (lf 15301697636) (lf 125905692598437) (lf 125905692598437)) (lf 128107668906181) (lf 123709622460577) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 5839167571) (lf 68726792429645)) (node (node (lf 1220755) (lf 123155906297886) (lf 1220755) (lf 1220755)) (lf 12953428125) (lf 136903762043081) (lf 8121131109)) (node (node (lf 12819112095) (lf 13423370312) (lf 12819112095) (lf 12819112095)) (lf 117111478853765) (lf 69825498701903) (lf 70927023841345)) (node (node (lf 15503532199) (lf 138555109113976) (lf 15503532199) (lf 15503532199)) (lf 1794243) (lf 130307497681061) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953460905) (lf 102762974708232082422267924) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 69823350956063) (lf 14832853147) (lf 8121147497)) (node (node (lf 53328528777233) (lf 125357748158536) (lf 53328528777233) (lf 53328528777233)) (lf 56630687948871) (lf 123710025162911) (lf 3350935)) (node (lf 128104447385737) (lf 15906480325) (lf 128108608643239) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 16040714439) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 139647641436176) (lf 112710479126669) (lf 112710479126669)) (lf 12752142502) (lf 14967038151) (lf 15906513073)) (node (node (lf 729097) (lf 139649252048936) (lf 729097) (lf 729097)) (lf 1581121) (lf 105181121517887267174711324) (lf 9372081034554964132026)) (node (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 57729796874249) (lf 106390194929471084095537184) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 14027448465) (lf 15638012073)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 2056379) (lf 66526426865737) (lf 811091)) (node (node (lf 10805813397) (lf 13087801408) (lf 10805813397) (lf 10805813397)) (lf 55530505183301) (lf 8265136760400524181660) (lf 115457138711704186634747966)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 1013431976446263456) (lf 3359023))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 5839151123) (lf 13429788191944845393964)) (node (node (lf 1269907) (lf 15771877406) (lf 1269907) (lf 1269907)) (lf 16980025517) (lf 136904298930377) (lf 8389566549)) (node (node (lf 8191210140627843104910) (lf 15302418532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125907840311429) (lf 52232909938719) (lf 70926889590881)) (node (lf 15503515783) (lf 5436448837) (lf 1062977070778040516) (lf 3408201))) (node (node (node (lf 92918464454789) (lf 3309953) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 990910679573217476) (lf 17114718439)) (node (node (lf 117110136283283) (lf 16912449571) (lf 117110136283283) (lf 117110136283283)) (lf 12953575611) (lf 1810525) (lf 2040040)) (node (node (lf 6510092321) (lf 136352864600136) (lf 6510092321) (lf 6510092321)) (lf 127007486189767) (lf 140202699612375) (lf 3514795)) (node (lf 1044928033423917192) (lf 8707854109071898083468) (lf 1071984270166999206) (lf 3473749)))) (node (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 16040714383) (lf 15638257865)) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (lf 434217) (lf 48934106603593) (lf 130857723101360)) (node (node (lf 50029859676187) (lf 109963242962996) (lf 50029859676187) (lf 50029859676187)) (lf 12953460897) (lf 139103053766869) (lf 114852675792889672658419804)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 99135754527527676485877768) (lf 123710025212121) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3309935) (lf 1006706695) (lf 1006706695)) (lf 12819243183) (lf 15101206733) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 92369580261406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953542813) (lf 6510288969) (lf 2056419)) (node (node (lf 34636696870927) (lf 123158187999296) (lf 34636696870927) (lf 34636696870927)) (lf 55531042086981) (lf 9298167940976408625308) (lf 115457101795695841518534718)) (node (node (lf 1026919682631049348) (lf 138553901154406) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8560262142083443753096) (lf 15504023779) (lf 3506485))) (node (node (node (lf 1140924423) (lf 3391869) (lf 1140924423) (lf 1140924423)) (lf 12953460911) (lf 14698602707) (lf 16980484301)) (node (node (lf 5704425491) (lf 11274616867) (lf 5704425491) (lf 5704425491)) (lf 1135012671697354924) (lf 1117015867454570696) (lf 7852433461)) (node (node (lf 53328528793629) (lf 16643981379) (lf 53328528793629) (lf 53328528793629)) (lf 8412670172895966150788) (lf 69825364353055) (lf 14167680482238421270592)) (node (lf 22542605918217) (lf 6241755205) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 756683911430455428) (lf 98965710602256) (lf 756683911430455428) (lf 756683911430455428)) (lf 12148170899) (lf 990910679573102740) (lf 17114718383)) (node (node (lf 117110136283269) (lf 11274838056) (lf 117110136283269) (lf 117110136283269)) (lf 12953575583) (lf 68725718605909) (lf 2056315)) (node (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (lf 127007083520135) (lf 140202699579551) (lf 3178765)) (node (lf 876603) (lf 7449747535) (lf 1908841) (lf 3408215)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506533) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417357) (lf 44535523123217) (lf 128108608430249)) (node (node (lf 96216999387271) (lf 109961632350236) (lf 96216999387271) (lf 96216999387271)) (lf 8120705065) (lf 66526963769431) (lf 1007733)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 581699) (lf 139103322218709) (lf 14020088513050675347548)) (node (node (lf 88255274378863047984037892) (lf 136354475212896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912455614601) (lf 123710025113761) (lf 3375401))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 14027399313) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980074653) (lf 119311441764553) (lf 1859763)) (node (node (lf 10805829787) (lf 15772155968) (lf 10805829787) (lf 10805829787)) (lf 117111747322053) (lf 53332690034719) (lf 140203706269886)) (node (node (lf 11745435815) (lf 16912449643) (lf 11745435815) (lf 11745435815)) (lf 1794253) (lf 107598678076773038304280644) (lf 3350935))) (node (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (lf 106114751766673) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 3556941829) (lf 13422362659) (lf 3556941829) (lf 3556941829)) (lf 1135012671294636188) (lf 6376087579) (lf 8523800679)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 43435608825863) (lf 140202833862875) (lf 3252619)) (node (lf 7046766601) (lf 14027432133) (lf 108203214782563847118798886) (lf 3293515))) (node (node (node (lf 15944059559941) (lf 117657408552976) (lf 15944059559941) (lf 15944059559941)) (lf 29140480991253) (lf 12617996333166656897094) (lf 9372022478413690945710)) (node (node (lf 14429708435) (lf 117659019165736) (lf 14429708435) (lf 14429708435)) (lf 140200686117023) (lf 68725987057741) (lf 8523833435)) (node (node (lf 123708011454621) (lf 15772319828) (lf 123708011454621) (lf 123708011454621)) (lf 8486430125394151096454) (lf 9371954918370892693662) (lf 3227925)) (node (lf 1925293) (lf 7449862223) (lf 66527500755017) (lf 3539287))))) (node (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 3288702989) (lf 16040730831) (lf 57731139051561)) (node (node (lf 95117487743109) (lf 15771762704) (lf 95117487743109) (lf 95117487743109)) (lf 99517749035156) (lf 14967054551) (lf 16040927409)) (node (node (lf 1761415) (lf 15771959336) (lf 1761415) (lf 1761415)) (lf 17114325167) (lf 68725718556701) (lf 17114816731)) (node (node (lf 1008911880453079184) (lf 125358687682646) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 57729796874311) (lf 70925010329633) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 3288719375) (lf 14027448521) (lf 128108474212521)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 1564859) (lf 53332287332425) (lf 1007715)) (node (node (lf 10478164982626875768844) (lf 138550545711156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1859779) (lf 121510330736797) (lf 2089087)) (node (node (lf 99517145063557) (lf 15772450916) (lf 99517145063557) (lf 99517145063557)) (lf 119310502109321) (lf 1013431976714764496) (lf 3195179))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (lf 8781505959783715618958) (lf 6107603027) (lf 68726792429613)) (node (node (lf 10403094675) (lf 125354929586206) (lf 10403094675) (lf 10403094675)) (lf 16980123821) (lf 123709622493385) (lf 8121131093)) (node (node (lf 14966595743) (lf 14228676692) (lf 14966595743) (lf 14966595743)) (lf 125907571875973) (lf 53332689936415) (lf 70927023808609)) (node (node (lf 127004935774343) (lf 139654620758136) (lf 127004935774343) (lf 127004935774343)) (lf 1925339) (lf 125909316706469) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (lf 11879653521) (lf 102762974726246480931749908) (lf 69826438094895)) (node (node (lf 83418980840616371454885892) (lf 15435874339) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 69823216705567) (lf 14967070931) (lf 8658034793)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 56630687883271) (lf 140202833862863) (lf 3391749)) (node (lf 792726454291169416) (lf 13758931085) (lf 131407277777063) (lf 3375445)))) (node (node (node (node (lf 106662426886276) (lf 3490145) (lf 106662426886276) (lf 106662426886276)) (lf 7315234829) (lf 13893165199) (lf 128108608659657)) (node (node (lf 774704907479523460) (lf 86871887822876) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362510377) (lf 999917878962176198) (lf 130857723298000)) (node (node (lf 1261056276323008520) (lf 105565196386356) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 11806492703664705503264) (lf 123709890978005) (lf 2072701)) (node (node (lf 811043) (lf 136353804124246) (lf 811043) (lf 811043)) (lf 99135754527527676485877828) (lf 106390194929471084095471648) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 26939175837705) (lf 138548935098396) (lf 26939175837705) (lf 26939175837705)) (lf 12819325083) (lf 5973385289) (lf 811059)) (node (node (lf 14832378013) (lf 109964048269376) (lf 14832378013) (lf 14832378013)) (lf 55531042054213) (lf 9298167940976811344028) (lf 115457138711704186634616894)) (node (node (lf 125906229436549) (lf 15435915366) (lf 125906229436549) (lf 125906229436549)) (lf 8560226109437932765320) (lf 1013430876934635680) (lf 3277107))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 106114751783081) (lf 14430150867) (lf 16980484325)) (node (node (lf 1728659) (lf 136350046027806) (lf 1728659) (lf 1728659)) (lf 16980025501) (lf 1008925627905638600) (lf 8389566517)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 125908377182341) (lf 69825364451359) (lf 70926889590849)) (node (lf 1035923583082487942) (lf 6241787981) (lf 1062977070778040484) (lf 3424585))) (node (node (node (lf 110510650499205) (lf 85771570872336) (lf 110510650499205) (lf 110510650499205)) (lf 3959840787) (lf 990910679573217428) (lf 16040911055)) (node (node (lf 99516339626117) (lf 17046683683) (lf 99516339626117) (lf 99516339626117)) (lf 106115691405471) (lf 53332555817045) (lf 2040024)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 113812943986823) (lf 140202699612319) (lf 3547567)) (node (lf 1044931881915957384) (lf 1695823) (lf 1044962122311188646) (lf 3490133)))) (node (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (lf 1417381) (lf 8781650092566125265038) (lf 15638257833)) (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 8120606761) (lf 66526426882133) (lf 130857454665904)) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (lf 106115624206496) (lf 121510733455517) (lf 14020102025499227619436)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485861384) (lf 123710025212065) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 123709085556881) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 98966650126366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980123835) (lf 8120967257) (lf 2056403)) (node (node (lf 52231030431771) (lf 125357211287616) (lf 52231030431771) (lf 52231030431771)) (lf 55531042021381) (lf 1826911) (lf 140204511707358)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 12175328519692063703106) (lf 1053968771944571074) (lf 3522869))) (node (node (node (lf 4899020807) (lf 3416479) (lf 4899020807) (lf 4899020807)) (lf 11879702673) (lf 14430134419) (lf 16980484269)) (node (node (lf 1946329093) (lf 12080021539) (lf 1946329093) (lf 1946329093)) (lf 1135012671697354908) (lf 1117015867454554312) (lf 8523817079)) (node (node (lf 4362346527) (lf 16644595832) (lf 4362346527) (lf 4362346527)) (lf 1630279) (lf 105785658228184424664121374) (lf 3162371)) (node (lf 3288670247) (lf 7315497029) (lf 1892455) (lf 3195211))) (node (node (node (lf 900799099506311300) (lf 105562780467216) (lf 900799099506311300) (lf 900799099506311300)) (lf 1532083) (lf 1761367) (lf 16040714415)) (node (node (lf 810733704834072708) (lf 13087604776) (lf 810733704834072708) (lf 810733704834072708)) (lf 17114341567) (lf 51133398294557) (lf 8523849851)) (node (node (lf 123708011454623) (lf 125358553464916) (lf 123708011454623) (lf 123708011454623)) (lf 127008023109831) (lf 140202699514015) (lf 3326221)) (node (lf 10994736881380318609442) (lf 5436465167) (lf 66527500755045) (lf 3424599)))) (node (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (lf 1941677) (lf 53331750395977) (lf 16712016101)) (node (node (lf 113809185431687) (lf 116558702215196) (lf 113809185431687) (lf 113809185431687)) (lf 991297) (lf 6510288983) (lf 958547)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 680003) (lf 123709890928797) (lf 14020102025498824900700)) (node (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 119310502125705) (lf 123709890961617) (lf 3408169))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 15101206673) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953493677) (lf 136903762043093) (lf 1728691)) (node (node (lf 88521357615247) (lf 136352327729216) (lf 88521357615247) (lf 88521357615247)) (lf 125907840344261) (lf 53332690001999) (lf 1148555359906676926)) (node (node (lf 96218610196615) (lf 16913358972) (lf 96218610196615) (lf 96218610196615)) (lf 1695939) (lf 107598678076773038304280612) (lf 3408193))) (node (node (node (lf 2751602697) (lf 3539325) (lf 2751602697) (lf 2751602697)) (lf 12953460909) (lf 102762974726248130400632900) (lf 9298226494919463764140)) (node (node (lf 5704425477) (lf 14227767331) (lf 5704425477) (lf 5704425477)) (lf 1564735) (lf 14967087323) (lf 8523800663)) (node (node (lf 2214830097) (lf 116561655005256) (lf 2214830097) (lf 2214830097)) (lf 56630687899719) (lf 123710025195679) (lf 3260675)) (node (lf 89464347790445215167578120) (lf 14832771277) (lf 108203214755541699262988326) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 3557072917) (lf 12618104422856315822162) (lf 16040960233)) (node (node (lf 1761427) (lf 123156577386536) (lf 1761427) (lf 1761427)) (lf 12819325087) (lf 53332555702301) (lf 8523833403)) (node (node (lf 123708011454609) (lf 136353669906516) (lf 123708011454609) (lf 123708011454609)) (lf 8486466154191170060422) (lf 9371950412022486253726) (lf 3277077)) (node (lf 1532079) (lf 7449731087) (lf 66527500754985) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272e25984a912bd 0x27361af849b08f5 0x11fa4e7c6f70e5d 0x1aa422f49d1888a) (w 0xbec10149d38e2a 0x1aa439742f185e2 0x215c40b49d58d46 0x120c351847c93af)) (q (w 0x120e2a1849f08fb 0x1fca4ecc571091d 0x11f43e589db90c6 0xd7c300839313bb) (w 0x278642b885493bf 0x163438a89e39016 0x279e32284fd13cb 0x2e24f4c6bd0bd9))) (q (q (w 0x27e1e48091013e 0xd4a4f5c6b70e6d 0x11b4237864f005e 0x27b622887030e4a) (w 0x4a44f7c0c70235 0x4c4155811e8253 0x27c64ed8780823f 0x1a9635286b108fd)) (q (w 0x27ce39286b708dd 0x118a4fac7010e49 0x21824fbc445092a 0x27ee42989f990c6) (w 0x1b7c2a987190e5e 0xd1423849fd8dee 0x193c48e49ff81ea 0xbe41014a01924e)))) (q (q (q (w 0x16cc2ed42ef85de 0x24bc265893085f3 0x215c3c64a03927e 0x218443188428f1b) (w 0x1fcc43187e6940b 0x233c0bb893e940f 0x21443eb4a09933a 0x283621d85a69417)) (q (w 0x2184507c8631011 0x2846503846490c3 0x20ee3b8883b0d65 0x2094509c8390ff1) (w 0x285e31786f2942b 0x1fa250cc6ad0b81 0x28764058a1b90ae 0x17ba507ca0f0fe5))) (q (q (w 0x20444074a1f838a 0x288642487ea901f 0x11b2511c6a90e55 0x18a43794a25867a) (w 0x28a60d08202944f 0x11d2515c2590405 0x6a40f84a2d867a 0x1ea440387dc945f)) (q (w 0x25b2518c1f7076e 0x3b40074a338dde 0x118434f8468946b 0x1e3c3b587eb08c3) (w 0x1eaa091c4fb0246 0x11ba3d5c1f70eca 0x1b7c4e34a37889e 0x28ee10882029473))))) (q (q (q (q (w 0x3a3d8c8570f61 0x20e43f64a3d92ae 0x17042328a3f9036 0x290e50e85929483) (w 0x11a2522c3010405 0x20443f744699486 0x291e13281f09487 0x211a524c4250791)) (q (w 0x286c4224a4b9092 0x293e431881e949b 0x13aa528c6fd0e5d 0x1ea40fb4a538e06) (w 0x18740e381ee8f53 0x295e206867c94ab 0xf2252cc3e50d1d 0x1ba252dc4df07c6))) (q (q (w 0x96c0f84a5d949a 0x9640d081f094bf 0x298e132831694c3 0x299632b825b0d31) (w 0x3a533c9d508fd 0x140409348bd917a 0x29ae24e847c94d3 0x18b4536c26503dd)) (q (w 0x29c6424885894df 0x1c6251ac0f51469 0x149c5164a738a02 0x11c452d846e94eb) (w 0x2454253891694b7 0x29e6350871894ef 0x1b0253dc3430ba1 0x132c378470b8e16)))) (q (q (q (w 0xedc505882e94fb 0x21243fb4a7f8cd2 0x1f3a540c8670fef 0x2a0e40687cf9092) (w 0x1cda542c591072a 0x21043ad4a878e02 0xaec16682029513 0x454487d89517)) (q (w 0x215438c4a89876e 0x278c38c4a8d8ed2 0xa1a548c593151f 0x9cc1434a299452) (w 0x1b7c2a0847a9527 0x1fa442b87cc952b 0x2a6603681f0952f 0xaf615e82d10405))) (q (q (w 0x164454dc8610e5d 0x1d8a54ec2e50a92 0x213c3ea47638eca 0x16f23b2c3b70eea) (w 0x205c22f87758d5a 0x1fea54fc7690fd2 0x214c38c47fb9022 0x1b7c23d87f30ee2)) (q (w 0x13e436686f7088a 0x2a8638186c08ee3 0x1b5427d80e508c5 0x24dc197892e9547) (w 0x100c32c83c8954b 0x2a9e19186970d22 0x1632554c44508c5 0x8543474aab951e)))))) (q (q (q (q (q (w 0x283c2c64aad8d2e 0x17a62f486ec955f 0x197a375c4bf0dd5 0x80a558c68f155a) (w 0x132c47c4ab38e12 0x2ade40887d2956b 0xbba3c5c76f0f15 0x2ae60b88317058a)) (q (w 0x225255dc32f08bd 0x10642c94abd81b6 0x2b065108858957f 0x2b0e38c86a908c5) (w 0x1dac3b688590fde 0x23b5c7b30f6a 0x1daa3adc75d0eb6 0xf8432f475d8d9a))) (q (q (w 0xe4a3b5c6910d2e 0x1154385476d8c0e 0x1db6031876c8e17 0x1ece48a832f1239) (w 0x21d23dac3d70e29 0x70410147ef8842 0x1dbe3b787b6958b 0x118a3dbc263017d)) (q (w 0x1f641db4ac79582 0x2b2615982028fb3 0x2b2e16582b90405 0x28a2566c93d112e) (w 0x28a632086b9055a 0x117c567c6a90e31 0x2b463b487e910aa 0x1c1c2b7811909d5)))) (q (q (q (w 0x2b4e32785ce8233 0x227256ac9d70f99 0x20e43e84ad781b6 0x2af256dc78715b3) (w 0x1fa42304abd81c2 0x19742e747698ed2 0x5b40b188968cbb 0x2b7e50d878295bb)) (q (w 0x1d5e3ac87570001 0x16323acc4fb0b19 0xbdc39c4ae182c6 0x1dc62a0877095c7) (w 0x118a559c6411565 0x72c5654ae595be 0x225c14a890f15cf 0x2ba60e288f3127a))) (q (q (w 0x241c4788ae71125 0x71457482910536 0x2ba6424878495cf 0x2a562a08aaf1529) (w 0x1e5a575c7010e71 0xd3c2e84aed909e 0x2bc614d8a0295df 0x2bce10f82ad05b1)) (q (w 0x2bd623e8a0f0b21 0x243257bc34f08e9 0x1b0257cc8fd0a82 0x2bf62298afb84f2) (w 0x224a57fc1c511e5 0x5545554b0189f6 0x282c4014b038d9e 0x2b222acc559076e))))) (q (q (q (q (w 0x85c16c4a0b857e 0x1b0406784589593 0xb5c0fd82dc960b 0xb76227847085af) (w 0x1cba583c8631029 0x1c62584c55305ca 0xf843484b0b9582 0x8f40554b0d8d2e)) (q (w 0x2c460e58a0a961f 0x177a589c4cd144d 0x207441385c103a6 0x16cc36887d31022) (w 0x18043d9891d0726 0x2c561af861f122a 0x132448c89170dc2 0x1bbc37684910986))) (q (q (w 0xa5448f891500c6 0x18fc4a98b04962f 0x13245058641078e 0x9cc17986ef0986) (w 0xe4c30f8aa4960b 0x12043f988630f96 0x24c4370844506be 0x124426184c91266)) (q (w 0x2c6649786ed0dde 0x128c1af855308f9 0x120435685da9637 0x18040318b18963b) (w 0xa345828939125e 0x2c7e5898b1704e6 0x2c8618b82531415 0x2c8e06d850713ed)))) (q (q (q (w 0x1bba592c61f0dd9 0x27c40874b278986 0xc5a594cb1b13e3 0x3440874b2b84aa) (w 0x218c2388781165b 0x2c6c4ef87f30652 0x128c03181510aa6 0x2cc617a828c965f)) (q (w 0x2cce50582f30519 0x118a59ac2730519 0xbcc5054b378a0e 0x26ec59dcb351673) (w 0x1a5259fc93f167b 0x4545184b418876 0x143c5244b438226 0xd0c23683ad0a36))) (q (q (w 0x8e420b4a49898e 0x16841e48317046e 0x11cc28d850f0b2a 0x43c1ca80d10832) (w 0xca443187810f96 0x2c6c59789df0fe6 0x18c30084a306be 0xeb211bc55302a2)) (q (w 0x2cfc49245958876 0xa8458f8295165f 0x2cfe2608594963f 0xa3256fcadf021d) (w 0x13243774b45960a 0x2d2630986ec968f 0x4225a5c5b50bdd 0x6ca5a6c0050006))))))) (q (q (q (q (q (q (w 0x80a5a7cb4d042e 0x2a5c1cb4b518cf6 0x36c56f8464952f 0x9cc5a24b5382a2) (w 0x2d5e538881896ab 0x15842474b598e2e 0x2c7c5a48b2e96b7 0x246258fc2a1052a)) (q (w 0x1e1c0874b2f964e 0x1e840a880db1072 0x64416081df1142 0x230c08480c51526) (w 0xc5c1198a0a96bb 0x1341458b5d02ee 0x17d4248898d036e 0x18c26489730dda))) (q (q (w 0x2c9c37784cd12c2 0x2d74593893296bb 0x2d7e58f8295165e 0xcbc4bf84bb05b9) (w 0x1e7c42b88170b82 0x17ec4b6806303be 0x26a459f86cb0b66 0x28f40d780310046)) (q (w 0x7240e589b301fe 0x6441618a0b138a 0x9cc4dd81b7050e 0x67c57687a4902f) (w 0x44c105832f03ee 0x49c09281df08c2 0x215c3c787a30fd2 0x1e243c188491022)))) (q (q (q (w 0x1804257810f0f0a 0x123a0cfc15100c6 0xf243d1c4550ab6 0x13041d68425085e) (w 0x233c0cf896d15db 0x72c28389b3020a 0xb0c50589c50446 0x84017897f115a)) (q (w 0x6dc00880f501de 0x23ac4ab89bb1372 0x67e492881701a2 0x205e07f804d1479) (w 0x205a59fc0ff1479 0x57c087419f833e 0xbdc2b1873a96c3 0x24fc0cf898e96c7))) (q (q (w 0x2c7c150829516be 0x26ec11d8a0a833f 0x2d7e1508295124a 0x1cf45048553138d) (w 0x1fd44e88537062e 0x118c37087e910ae 0x1b3406d85071366 0x22b411f82330396)) (q (w 0xb0c1608a0b138a 0x26ec2c084450932 0x166c52d4b65927e 0x8dc4e3873d0ace) (w 0x6cc2298a4912da 0x5fc5a6810900ea 0x7442c081771412 0x24fc4ab89bb08ee))))) (q (q (q (q (w 0x114c51e4237842e 0x26cc11b83169493 0x22b411f82330396 0x28d414382c11416) (w 0x26ec0268b6512fe 0x8de139893f12ae 0x296e4e88a0708c5 0x24fc4928b5f046d)) (q (w 0x67c58f82a1052a 0x18c02f887a96bf 0x36c2a9888e96cf 0x25e25b4c6df13a2) (w 0x2da4460895f1636 0x2c8e3668b2296d3 0x25c44e488b11306 0x1e1c3fc810f16d2))) (q (q (w 0x77c3d088390fda 0x314549819116ce 0x5fc2cd81090e7a 0xb0c160814f02ee) (w 0x8cc11d81cb062e 0x17d423b81b7047e 0x133426484910dda 0x32c22c47878dde)) (q (w 0x19041e389530d82 0x32e1398a931416 0xf1e16189bf1415 0x22ac50549539646) (w 0x1e8441c87ed12a6 0x17d40db806303be 0x179406581910582 0x1e1c37681d1039e)))) (q (q (q (w 0x32e23b86ef0992 0x1334065896b1415 0x282a065c6ef0f0e 0x13243c380cb12fa) (w 0x209a065c04d0dde 0x18c58a45e59022 0x13242668917122a 0x1e1e37686ef0922)) (q (w 0x1e8615a82c50405 0x73a4a9c56b0e75 0x2c5602681d11692 0x27c2591c78b021d) (w 0x154c48b89d1157a 0x1bbc49484910992 0x22dc43a8aeb00be 0x5dc0bf86e105b6))) (q (q (w 0xc5c48f814f02fa 0x8fc119823b0396 0xa5458a81f903fe 0xa543c340cb8196) (w 0x1340e747878dc2 0x2b96572810e962b 0x2a945b3c6d108c9 0x2b1c38c4b69926e)) (q (w 0x12025b5c507158f 0x17943e94b6d942a 0x18c1af83930bbe 0x24dc4978aa50b66) (w 0x24e42fa861f0c52 0x179624c8b490dda 0x22e42b583090e79 0x6dc2f247d396a6)))))) (q (q (q (q (q (w 0x18c3e945e58196 0x1864306892f154a 0x24e457386ed0bce 0x1a6c36f86e11286) (w 0x32c22284990bca 0x17945a389308bcb 0x2c7c0cf8b5f0196 0x2d140658b5c833f)) (q (w 0x158c1c045e584e6 0x8fc0e5873d0816 0x80c17b828d009a 0xacc2f289bb138e) (w 0xc8c1508273057e 0x13c4a981088fa7 0x32c14686b904f2 0x24a417b8b2f08ee))) (q (q (w 0xa8414a87d3124a 0x2b6c08740cb833e 0x284c24047d3872a 0x2c4459d47d18fa2) (w 0x22b24a9c5e51376 0x6bc40b4a1381b6 0x9cc4dd8b3b050e 0x122c38686c095b7)) (q (w 0x13c0e781ff0586 0x14cc2d3448b84e6 0x16dc2458b3a8a67 0x122e4dd832315b6) (w 0xb0c16084890a65 0x102c201848b146a 0xdf41bf83b90782 0x179419181d112a6)))) (q (q (q (w 0x1c9c1508383009e 0x177c0e985be8917 0x215c42488211032 0x17ec2d9885510b2) (w 0x198c3328a308a67 0xa842f28b3c8ccb 0x53c089812492a7 0x263c0828317119e)) (q (w 0x2b6e5b2850701b6 0x110c2278481131d 0xc40ef8471021a 0x131c14381910366) (w 0x2b9e15081d1146a 0x1bdc38e86431681 0x8fc11986cb163f 0x141c16088ac9677))) (q (q (w 0x1fe4573897f1676 0x218c41c88530f3a 0x7e42ef881f104a 0x73c36e85b30bf6) (w 0x179413981d11366 0x1e762dc81b70542 0x292240fc9bb1621 0xd0c1438471035e)) (q (w 0x177a524ca35098e 0x118c0ee8ae78d5a 0x10ec1da41dd821e 0x119a59ec5f51623) (w 0x1ab4332846787b2 0x77c2ef85e10416 0x4540ee810d167a 0x49c09280210226))))) (q (q (q (q (w 0x1e7c41087910fd6 0x21240a882870f06 0xd1c0d788570f86 0x215442f8859119e) (w 0x2c7c08288170912 0x2d9428380db131e 0x22b4524897f0d9a 0x8cc11f89a90582)) (q (w 0x73c3ce86dd05e6 0xd5c0e8881f1366 0x23ac4aa89b90646 0x122c4b68273009e) (w 0x254c0db82a10bca 0x2712086c19f0196 0xa842f2810d0586 0x11c401881b2821b))) (q (q (w 0x77614384c71492 0x4344928b13162d 0xe4a0efc2a1052a 0x245c19784450fa2) (w 0x17d430684c9123a 0x2cbc37686ef0946 0x434492819f06ae 0x18c0ef82a1052a)) (q (w 0x179626186f28917 0x186448a86df0915 0x24940ef8b2f0dda 0xa8414a80cb021a) (w 0x4362da85ec8197 0x24fa0efc6190de1 0x32c245c2a11692 0x130c266837e8c33)))) (q (q (q (w 0x13c30c86ef0646 0xa840cf80cb127e 0x67e0db85dc8197 0x27dc30cca070901) (w 0x1114370835f092a 0xc5c17987a08f3b 0x1e7c12a87a08f3f 0x205e560871c8fa3)) (q (w 0x16fa40cc8491031 0x191c0c9871d16ae 0x18a44b5481f8d96 0x27de51f85bc92a7) (w 0x2092524c1150249 0x15842d648259072 0x1a1c18b4ac18852 0x257a58bc2f70e72))) (q (q (w 0x20e440d4b3d8c52 0x20e627684749037 0x2b2614382a71591 0xbbc5a0c233062d) (w 0x91a5a2c2bf1416 0xbbc1298b538142 0x2d1615f8a0b168a 0x5fc59082fb1415)) (q (w 0x2d7e0e5828c96bb 0x1ba438c8a71108d 0x1b0c37b8741108f 0x1cf42cd831694e3) (w 0xbcc146823f0466 0x2dc64ed884296df 0x12841af86e908fa 0x281650286e896e7)))))))) (q (q (q (q (q (q (q (w 0x2dc63748b7108fd 0xa325bac497088a 0x28144e74b7785ee 0x118a5bcc6d70e82) (w 0x259a526c6e9149a 0x1fca5bdc6090bfe 0xcbc24085c1160e 0x28ea3f9c5b306be)) (q (w 0x1142f74a3b846a 0x2dd636d8b74960f 0x1cda5bec2f11655 0x1af41434b7f8cda) (w 0x188421d86969703 0x1d8e3b180009707 0x494093807f1685 0x25c04a8b8582a6))) (q (q (w 0x54c3c787930276 0x16d430585ee812b 0xbcc5a0828c8f27 0x2e1e1398a0b1683) (w 0xbcc10186ef1375 0x2e2618b82b3057e 0x2c2259ccb39062d 0x19b40e74b8b8dbe)) (q (w 0x2e3639c828d0cea 0x27f63a282e513f9 0x1c62522c3071489 0x7fc16c4b8f8a0e) (w 0x2e4e0d782869723 0x2e5637b87451615 0x1ce45cbc23f0519 0x2e6e38083071733)))) (q (q (q (w 0x2cda5cec5b30bb9 0x1b1c222849714ba 0x2e7e10b828694bb 0x29725d0c55d16fd) (w 0xab43604a5d8db6 0x141c36689fc9747 0x1f063e187c0974b 0x2fa5d3c86b061e)) (q (w 0x16cc2ef4ba9887e 0x11fa5d6c35f1757 0x154c5848baf9502 0x2ec636f86f70e8a) (w 0x1c625d6c6e11759 0x282a5d9c6f70e8a 0x24fa5dac27316de 0x24e25dbc2a10dde))) (q (q (w 0x2a2a245c48b1632 0x1ce258cc2731736 0x7642454bb99566 0x2edc26680cb03b6) (w 0x532245c2a1127e 0x33c08e810902ee 0x28d40ee83c10816 0x8dc4bf837f0702)) (q (w 0x1340e5823d16ca 0x255c23b827303a2 0xd0c0d9411d85e6 0xbcc08e828c83bb) (w 0xb0413989bb1416 0x14ca11bc2bf0566 0x10ec1ab86950c86 0x1dac3188b3b0b2a))))) (q (q (q (q (w 0x2e4c01180311352 0x26ec15f81d1050e 0x1b344d986dd047e 0x271416088ad0a0e) (w 0x119c5a145338586 0x49433186ad040e 0x1fac2f085df024e 0x1f0c42488210f22)) (q (w 0x217c42c835710ae 0x92458f8aed10aa 0x25544ab89bb1372 0x141c36686dd11d6) (w 0x1ab433285dc840f 0x118c10483db022a 0x2b6c38e8127024a 0x21643c788270fd2))) (q (q (w 0x1e0c424881110ae 0x12bc08787850f12 0xbc010820712da 0x1b3406d85070a66) (w 0x75c0ed81d90492 0x1bdc47589551372 0x8fc11182c3138a 0x1b7416088ad02a2)) (q (w 0x9cc14681cb1366 0x11c20ebc6ef05e6 0x3d422782870062 0x1bbc13981d712fe) (w 0x41407f88cf001e 0x8dc505898f020e 0x122c37789bb12ae 0x1a520ebc0cb0542)))) (q (q (q (w 0x1c7459c86430b4a 0x43c3c2884910b2 0x54436680db0a0e 0xa34467897f047e) (w 0x8dc4c781050976 0x22b450586f705e6 0xb0c13989bb138a 0x2d3a0edc4910582)) (q (w 0x42406282870c3e 0x1bb418b804d02ee 0x76c5aa84c3160a 0x76412481d103ae) (w 0x122c13982a10196 0x10ec30a83b283af 0x76e56f846083b3 0x47439e8563131d))) (q (q (w 0xacc15f8a0b047e 0x2ddc5da8b8902fa 0x9cc4dd89c705ee 0x81e5a78a92823b) (w 0x5dc08480c50c3e 0x2c143768317009a 0x4745aa86ef0986 0x9240e8848b03ae)) (q (w 0x25b2065c2a10196 0xbbc18b411d8946 0x13414641d782ee 0xbbe24a89d0846f) (w 0x32a233c8491045 0x111459b40cb8536 0x2dd2245c6c3092e 0x147423745338d8e)))))) (q (q (q (q (q (w 0x80c1798b2a8b2b 0x80a2d2c2c7056e 0x2de22f0c2c7056e 0x39459b47858d86) (w 0x7fc16d47898daa 0x8e4575478f83f2 0x1ae439c47e98bc2 0x208e2da85ea8fd7)) (q (w 0x2c22424c44514b5 0x1b7c17286f7174e 0x1e563e1879490ab 0x255e14a82a11249) (w 0x255c5a48787123d 0x32c4ab8b2f0196 0x1b6c51c40cb852a 0x7661ba81d88f0f))) (q (q (w 0x2aca51ac6f71611 0x28e639e873b0cea 0x1cea2e9c6b50ba5 0xc0e55982030606) (w 0x296e4b7832f1355 0x2c3a56dc553139d 0x190438640498092 0x19f631e867c8e1b)) (q (w 0xdf21c0c3230701 0xc9c2db437d8646 0xdee191837a8b6f 0xd5222cc32508b1) (w 0xc841a843558642 0xd4e190835286a3 0x197a1bfc32306fd 0x18f452b465f8c76)))) (q (q (q (w 0x2bb63908af294af 0x192a326c6330c99 0x62c0dd464b8c66 0x9c60c682708377) (w 0xda219dc31b0675 0x6240cd4369863a 0x19ae31a866a8337 0x19a219cc31b0671)) (q (w 0x6240ce46698c6a 0x29560358a54833b 0x2732579c5f91759 0x1b3459b49cd8dc2) (w 0x28d636f8a34960b 0x2b6a538c6d714e1 0x124c3b84adb8dbe 0x7f60fe8aa68ee3))) (q (q (w 0x279a4f6c3c513d9 0x1d2c54e49e78d96 0x2a9e2808b02953b 0x1992581c6e116e5) (w 0x5cc5a246658c6a 0x27e005809e9613 0x23f9c6e10fe5 0x1d7c00047618ec2)) (q (w 0x763b3801c8003 0x7da061c77b0185 0x1e9c0fb475f8f4a 0x8c63d6823083ef) (w 0xeda138c7af04e1 0x1f5c1db47678faa 0x1e963ed83b68ef7 0xeda3d3c7dd076d))))) (q (q (q (q (w 0x1f8420043b78fbe 0x10063f184008f5b 0x1aca3d7c83d0d65 0x218c11846b3907e) (w 0x7642b801c8463 0x1eb23d7c8570f5d 0x1f0c3c847ad9022 0x30e3e180c28f23)) (q (w 0x1d9a3afc84f0ebd 0x21440fb4767909e 0x1dee428877a83ef 0x1e623bec8410ef9) (w 0x21043e447999082 0x641980008f87 0x1de23d2c8330f49 0x201c4024779900e))) (q (q (w 0x1d8640387608f93 0x1dda3d3c8070f4d 0xefc00747778f7a 0xc96192800e877f) (w 0x3a190c321001d 0x254400747bd91b6 0xc6618c800e8fab 0x3a191c323001d)) (q (w 0xeec0074327864e 0xf161e2800e8777 0x3a3ebc8f7001d 0x251400747db929a) (w 0x1f7e4a3800e8fbb 0x3a3f0c92d001d 0x257400747e392b2 0x201e4a4800e900b)))) (q (q (q (w 0x3a408c94f001d 0x244c00748339296 0x20fe43c800e907b 0xf22007c89b001d) (w 0x1c1e4400d801a 0x2e00583c8800f 0x1dc21e4c7451469 0xef44f647718e96)) (q (w 0x213e0ae8a9c9083 0x1fa2428c5fd1605 0xc04f47e98622 0x1fce2fc87f2813f) (w 0x11d422983450649 0x259242bc51d08de 0xed2431c6090c0a 0x21e621d86210686))) (q (q (w 0x1c005800d1479 0x275c2df489b9376 0x10ec1a383b491b7 0x2b2414648f78c42) (w 0x7b410881b49227 0x24b60e3861d14aa 0x1ae43848b9f05b1 0x6a413a8286928b)) (q (w 0x10ec31683b2928f 0x1b1c36289769293 0x8241eb8a309297 0x8262df85c10c66) (w 0xf5e48a835f123d 0x253630b866d0d21 0x11f422683610eb5 0xcbc4b8436188fe))))))) (q (q (q (q (q (q (w 0x69c143494f935a 0x22fa4acc27312a3 0x27224aec8c70c06 0x27424f6c74f0e92) (w 0x169a51ac6db092e 0x2a762b38a558852 0x2c0e36286c91239 0x2c3e48a86031239)) (q (w 0x7b414683011475 0x19b430b89e903de 0x7142f64b1f838a 0x2cae31185b50cda) (w 0x17843f482fb062d 0x2cbe17983168fd3 0x25fa59bc5e104a6 0x111c5444b3b8956))) (q (q (w 0x36c2304a898892 0x13ec06d8468968b 0x2d9625f86ee96ab 0x80a5b9c7010e75) (w 0x294212ec25d04a6 0x14f42c64a518a76 0x2de6430858c96eb 0x16325c4c105119d)) (q (w 0xbdc4694ba78a76 0x13bc5ba4bad85ea 0x27e44ea846296eb 0x163440588091436) (w 0x2ede2b6889a976b 0x2dca2ddc5bb1075 0x43bf4bbb85fa 0x2e9e2798ba68eff)))) (q (q (q (w 0x28921f3c3e70121 0x34c3b04bbd8a4a 0x2c00687e0977f 0xcbc1cb4bc1800e) (w 0xb9c3974bc380c6 0x2f1e08288b8978b 0x2f2643587950271 0x26f25e5c4f90b25)) (q (w 0x2f3631986390e2e 0x11ba5e7c6390e29 0x1bec38c4bd1897a 0x2cfe0838b3e8df7) (w 0x8a611282290e59 0x2f4e18f831b08bd 0x19325eac6610d29 0x2f5e31987671052))) (q (q (w 0x108e21187670fc9 0x1f1a3f2c371091d 0xc6c00d83390ec6 0x1f1e1828b528673) (w 0x2a2a5a9c30916e5 0x28e25ecc63d047e 0x1f8a5edc2f7057e 0x2f3a5eec10701fe)) (q (w 0xcd454f4bcf8c66 0x1dfc0734a9f8c8a 0x2f7e1fe85da8eff 0xb044574be187f2) (w 0x19b434b4be38586 0x2f9e2d985bc97cb 0x200406a80d30a19 0x34e3ec87a50eb6))))) (q (q (q (q (w 0x1caa286c44f17a1 0xce23d2c6390c6a 0x89c09d433988ba 0x19b439e4225844a) (w 0x11762278472844f 0x2eaa400c43d075d 0x18c1ca4bab8db2 0x16441fa872a97a3)) (q (w 0x191c38b4be98a8a 0x2fb6018832097d7 0x2e725f7c421072d 0x3d43f14bf18db2) (w 0x113c079847297e7 0x2f0649e8bc097eb 0x2fde3a9874d1281 0x2fe631986370b79))) (q (q (w 0x2fee23883e30a61 0x105a5fec673150d 0x28c216866f06ee 0x3419145738ae6) (w 0xf341e889d297ff 0x1e9c415864a93a7 0x20ae41b86688c97 0x17b2600c4190765)) (q (w 0x201a601c6710396 0x263400680070016 0x301e05580b8980b 0x1644541ca83072d) (w 0x302e35a873e9813 0x1cea606c33d0759 0x303e38082cd148a 0x1cc2223c44708bd)))) (q (q (q (w 0x28e2398c7330d42 0xbc45dc473385e2 0xe4a5dcc25f04aa 0x2d5c2de4c118666) (w 0x1b2c32283cd0e2a 0x12f422787e49827 0x305637b8aaa8fcb 0x10c444d4c178e86)) (q (w 0xf8c1a94c19884e 0x3b460dc46f08e2 0x90c1814c1d800a 0x307e1668b73150e) (w 0xa3433a8107039d 0x2722610c2730e7a 0x17c2611c8d10a92 0xca41c94c258ce2))) (q (q (w 0x305e2a48c16984f 0x17b2614c4870ddd 0x184c33687370d6a 0x1cdc35a85ea9857) (w 0x30ac33685e9185b 0xc2c51c4c2b8c26 0x30c61658acb185f 0x30ce2a2853b0f4d)) (q (w 0x2ed627d80db1769 0x30d622784bf08dd 0x2c2459082431415 0x13e42c64b0982e6) (w 0x30de280858c9643 0x30e612f82550405 0x2aac61dc6f50e71 0x2a0e5418588987b)))))) (q (q (q (q (q (w 0x30fe07980f5001d 0x2ffe1b5837317fd 0x27fa620c2570175 0xd041da4c43889e) (w 0x30fe0768c3e988b 0xeaa2dbc63f0b6d 0xeaa623c3b3004a 0x3b42384c4986aa)) (q (w 0x313650e84629897 0x10cc1d64c4f8b1a 0x2e72219c06f0682 0x21843954c518cc2) (w 0x1bdc39548618b1a 0x31563398ab098a7 0x27d262bc6750e71 0x2ea62cc6550a4a))) (q (q (w 0x1ce262dc2570142 0x2d7a62ec6750616 0x18a453e4c5f860a 0x81c076810894fb) (w 0x19d429b8c3c840f 0x30f615f8a0b0e66 0x2fba630c629099d 0xfe42c84bef80c2)) (q (w 0x2c12631c41b071e 0x19142de4c6581b6 0x25b2633c6cb065a 0xd4a634c4b7096a) (w 0x2f842c84c6b87ca 0x2074521845e97c3 0x191460985bd0d52 0xfc42ed43cd879a)))) (q (q (q (w 0x2f865f083f587ea 0x2b42609c82f0cd5 0x7c05d4c6d8d96 0x1b2c1e64c6f817a) (w 0x31c60de828c879b 0x66a639c56d091d 0x37c2304c75841a 0x1b1c4244c77866e)) (q (w 0x1cfc33085dc98f3 0x31ee38c86f50d4e 0x31f635186a9108d 0x20343508a4b0dd1) (w 0x17b263fc58d1556 0xdea2f4c5eb0bd2 0x3206027840b091a 0x320e24f85431555))) (q (q (w 0x2402642c0cf08b1 0xef42974c878c3e 0x150c45a452f8a6a 0x3226407884a8a6b) (w 0x11f41af8a7d11f1 0x5ac21085909917 0x2f400f8090991b 0x12a43ac4c8f8176)) (q (w 0x104c02380aa8eb3 0x324620583808827 0x293624b84451499 0x1c92649c5fd0dd1) (w 0x325e3818c958c9e 0x29e264cc6131205 0x211452186e910ba 0x12b43744a799436))))) (q (q (q (q (w 0x32763368bb89937 0xe4a64fc2f7062d 0x10c5834ca1865e 0x328e3288698960f) (w 0x2c1a652c41f0cc9 0xd7c23e4ca78b6a 0x163a655c9db1953 0x1aa423f458f93c6)) (q (w 0x283e507847e93c7 0x18a447c4cad8b1a 0x32c64ed847e995f 0x32ce57586750bc1) (w 0x2a9e2a486f7154d 0x273c37b8a8d10c9 0xf640934a8d8a02 0x32d664486e887b3))) (q (q (w 0x32b229ac53511f9 0xb0c4854cb78dbe 0x1bbc484874d1973 0x32f665a87589977) (w 0x292c38a86a10dd1 0x32fe405880d13c2 0x330647c85fd1205 0x172e01885cb0365)) (q (w 0x2e7c36085c70365 0x1aa465645c7850e 0xd140ee4cc39556 0x1d3465c88f283bb) (w 0x1f1419d4cb98ea6 0x2e7c0d9433b8eae 0x14dc39d47c5850e 0x1ba46448588998b)))) (q (q (q (w 0x2bf2663c6db0a86 0x27a41464cc98b6a 0x2b9e57389cc9997 0x173a666c6c310a1) (w 0xbba667c653035a 0x9fc2e042ef93b6 0x1b4450d89d708ca 0x2aee3688aba84ff)) (q (w 0x173a668c9cd140e 0x1ae439d4cd38b6a 0x28411980b499ab 0x336636f89ce99af) (w 0x110c26581dd08e1 0x1b841af847f11f2 0xa3423e81cb1206 0x2b2c5498b9f060e))) (q (q (w 0x140447d889301e6 0x241c24f858d09f2 0xa44478827302da 0x202c3fa829f1212) (w 0x2c862558b2099b7 0x124425a8caf0de1 0x337e14f890919bb 0x3ec0808bed08e5)) (q (w 0x2e2c23f88b50886 0x338648686df0dee 0x2a4c61a88fd19b6 0x13b4280889301e6) (w 0x2c8447d8cdf0b1a 0x5b43fa880b10ca 0xa7c484829111e2 0x2e5e1218b9699b7))))))))) (q (q (q (q (q (q (q (q (w 0x6bc07d81010fad 0x1b2c5d88901116a 0x191c4804cdf8d3e 0x1f5c1708665035e) (w 0x3ec3958cd91206 0x1fec45a886918be 0x23d446a847f1762 0x338e37b86df04e6)) (q (w 0x323443982570d25 0x11cc26585cb11f2 0x23f424f8a9308de 0x40445a4ce5986a) (w 0x33942218bb119c6 0x1bdc66f87170c86 0x13c466d89e1121a 0x2e5c5cf8a9309fa))) (q (q (w 0x106413989071596 0x30d447e849f0b22 0x13b4280889301e6 0xa7c484829111e2) (w 0xa40984ce382da 0x4243eb8149028e 0x339635b84530e7e 0x339423985cb0dd9)) (q (w 0x338c183828d0392 0x3cc61a8b9f1526 0x224c5658b9709da 0x23c413989070a02) (w 0x338e14f89090522 0x33941af8ab508dd 0xa340e581c91206 0x30d447e8a93060e)))) (q (q (q (w 0x241c5658b9701e6 0x242414888f104e6 0x27e423e8ce1053e 0x127c671880913b6) (w 0x3cc5498c3511fa 0x23c427685011126 0x2ad614f89090522 0x338647e849119bd)) (q (w 0x30d65498c3508de 0x170c23886eb19c1 0x145c38686c10b8e 0x9cc16c890d186a) (w 0x7e4186870f03fe 0x2a4c3658901035e 0x23f424f8cde8b87 0x2a4c5d985c3089e))) (q (q (w 0xa44478829f1212 0x3cc16c45c3921a 0x7fc0fc870f0b86 0xb6614888f1061a) (w 0x170e06280f50fad 0x32b434f86a91905 0x23f445a849f0dc2 0x1c622e3c0ff01f6)) (q (w 0x6bc48086cb1876 0x170c54985c70fae 0xa340e581c91206 0x5b45cb82d9060e) (w 0x278414888f104e6 0x243216ccab519b6 0xab43658bb3171a 0x2b245c982031202))))) (q (q (q (q (w 0xc3400180f5173e 0x241c1398acb0e1e 0x240c1568cc8986b 0x2e7c2e381b30406) (w 0x5b42e187d71526 0xb6461a890704e6 0x23c466d89e1156a 0x2d44394c358522)) (q (w 0x43c12480af815e 0x1f043c5807b061e 0x16340688813024e 0x61424f82df1592) (w 0x40402088fd051a 0x30d4083804d008e 0x1e34387816d0b02 0x2b2c4498ab519b6))) (q (q (w 0x241c186827305b2 0x2b2a16cc29111e2 0x118c06d88931732 0x243437a86a9148a) (w 0x241c5cf8bb30e32 0x286c14888f104e6 0x1b342558cdb13c2 0x2ad616c88fb09f2)) (q (w 0x286c55a80d11585 0x1b342558cdb13c2 0xb6616c88fb09f2 0x8d41878185015d) (w 0xc3416f83050482 0x2742057c07b00a6 0x131447c4ab58dc2 0x2d443980610dde)))) (q (q (q (w 0x2ad447e8105030a 0x72c11e82331206 0x1ec057c0af051a 0x276c087812700a6) (w 0x20243e0878b0f22 0x12ac06d858d1026 0xb3c449816d0b02 0x242c48382731516)) (q (w 0xa7c484830d05b2 0x22d205ac29111e2 0x1aa44818b8b18be 0x1b7c47c8cad06be) (w 0x2c64377890d0996 0x20244ed89f908fa 0x23f44838a8b0b1a 0x23f424f827316ca))) (q (q (w 0x5b405a88fb16ca 0xa4447882d91216 0x2bca05ac29f1212 0x2094481828d036e) (w 0x1fe462f83051202 0x1c9423f81090b92 0x23e435b844308a6 0x172c26586df08e6)) (q (w 0x2c6437686ef121a 0x241c5458b9f1526 0x23c41398b6511fa 0x2e6614f89090522) (w 0x2e6261ac1dd08e9 0x23ec5b288fd093e 0x224c05a84ed09f6 0x242414888f1059e)))))) (q (q (q (q (q (w 0x2e6616c890b053e 0x276c08780af024d 0x20243e0878b0f22 0x2a2c27d858d1026) (w 0xb3c01080271126 0x24240b68581120e 0x242c1868273053e 0x23ec25580d105b2)) (q (w 0xa444788b990b86 0x2bc06287d6815f 0x9cc11b40af9732 0xb3c58080b4846f) (w 0xb64485829111e2 0x108405e8872816b 0x20243548cb09603 0x2e6636f8591109e))) (q (q (w 0x2a2c47c82351601 0x127c5cc841914fa 0x10447e88b5030a 0x241c08380470202) (w 0x2bc11b816d0b02 0x23ec167829f1212 0xc3416c890b016a 0x2c64486829111e2)) (q (w 0x23c416c890b120e 0x2c6448540af8522 0x1d2c3a880b5921a 0x241c14888f1015e) (w 0x121c10384ce815f 0x2e1c5ed8629028e 0x242411b86ed164a 0x16044838cb91976)))) (q (q (q (w 0xee41a9420785ee 0x2d342bc84cf08e6 0x2ae4243812d025e 0x1adc3838a390f1e) (w 0x2e340fc8b4104aa 0x241c5bb804d039e 0x18a459286ef05ee 0x23c414c89090dda)) (q (w 0x42402080b8825f 0x51c24381830826 0x1e84101821d05b3 0x2c5c61c86750d0a) (w 0x9dc13c87390e76 0x1bb4377812f0d72 0x23cc17b8581120e 0x23c414c8909015e))) (q (q (w 0xa644848b491603 0x2bc479820711e2 0x2c5e05c8182840f 0x241c17b8cb3040d) (w 0x1a52103c0af11e6 0x2e663218b8d8832 0x2d1261dcb6511f9 0xb044784b45865e)) (q (w 0x1fac5bb4c838532 0x32ee0e5867b1973 0xb043d082f11602 0x33263878907058a) (w 0x2bc47985011126 0x337e31486ec99b7 0x33260578cc911e5 0x30f261dcc3b11f5))))) (q (q (q (q (w 0x1b2c4838a0b05f6 0x336c664889302c6 0x30f605788f3040e 0x1bd439c866d1601) (w 0x278461e871905ee 0x224c0b1858d1016 0x23cc3658cdb1992 0x2c063878207015e)) (q (w 0x1a7c36689cd1875 0xad412e8ab89877 0x30f65928900856b 0x320c4494cc99602) (w 0x171c4814cdb8a02 0x58c50587d70396 0x320c2e188931726 0xa644788273120e))) (q (q (w 0x2bc4798cdb009a 0x118c3548aaa8b8f 0x1d6406d880b1436 0x23cc66d86c302c6) (w 0xb044494c83815e 0x2ddc2e388fb1906 0x242414c88f104e6 0x23cc58089011992)) (q (w 0x2422103c207015e 0x124425b85c78dde 0xb1c1788cb29603 0x2c04103890b120e) (w 0x1632103c0af11e6 0x58c5554a9b9536 0x224c37b86c319b6 0x23c416182c11216)))) (q (q (q (w 0x242414c84b70e8e 0x81c48680af11e6 0x18342da85e89603 0x320e030810e8c1b) (w 0x33261038c151219 0x240c53e8c3b11f1 0x23ec48086610c1a 0x1a6c36686cb10c2)) (q (w 0x81c48686f71992 0x163440489db1602 0x111464588fa8c1b 0x30ec4e68cae9877) (w 0xb244494c3b9602 0x23ec47c8b451917 0x30ec47e8b65098a 0x23cc5808b251202))) (q (q (w 0x1bbc3768c99015e 0x286c4ed860d1216 0x2c042c6880b1012 0x13ec645890a8c1b) (w 0x322e05788f309f2 0x2f5a61dc9db1875 0x16f42e08caf841a 0x1f2c404881518c6)) (q (w 0x224c27984ff1876 0x16cc47a86d30592 0x2d9447e86131206 0x17d43068c8b11f6) (w 0x1c3c05788f31602 0x318c16188f098c7 0x3232631c0af11e6 0x5e461d88731012))))))) (q (q (q (q (q (q (w 0x2bc47989070fa2 0x332658086131206 0x318c48585011126 0x322c47d8b6511fa) (w 0x43a631c60d1602 0x1dec3dc82a301b2 0x20242c8838b0836 0x224c61d84f30f02)) (q (w 0x2bc48288f51992 0x23f430683d50dc6 0xcbc47d8b0116ca 0xa8e5808c9918c6) (w 0xa8e15186ed1601 0xe2e23e8a150bb5 0xa8e58082a31879 0xa8c47c8cdf1601))) (q (q (w 0x18363cc87d88547 0x4223dcc7fb08f9 0x2bf41238143008e 0x1c92390c67f0e42) (w 0xa343908c3b8d72 0x1ee441385df036e 0x178461c85a505e6 0x23f41af8721856e)) (q (w 0x13b464588fb16ca 0x17d405788f3120e 0x16cc31488f90b6e 0x240c36e8b251202) (w 0x1d0c48586ed0c26 0x30f6103890d1602 0x6dc23e8a150bbd 0x241c3904c63851a)))) (q (q (q (w 0x16dc2fa80af11e6 0x1b7459289010b66 0xd7c3778581099e 0x23e4309890311fa) (w 0x1d0c48586ed0c52 0x2c04103890d0546 0x1ee63dc88268e43 0x176c2c586611719)) (q (w 0x1fe44ed88251012 0x9dc61c872308fa 0x3292645c35f18c6 0x176c2c58113022a) (w 0x1e5441288090272 0x2c6c3fe87f913b6 0xbd410188b5040a 0x322c16f82ed05e6))) (q (q (w 0x23cc47a88d5120e 0x24042d985f5015e 0xd7c61e86dd164a 0x23e4309890311fa) (w 0x133c39085291126 0x1bbc2c086ed0c52 0xa8c3a1890b1602 0xe5a390c207121a)) (q (w 0x286c3e784610216 0x42e2c5880b101a 0x4942de820f1685 0x1fb43c8881b024e) (w 0x36c5a282230fe2 0x5cc44988b50bc2 0x107c20d887302f2 0xcbc2d2810b0842))))) (q (q (q (q (w 0x1c845b288fb0da2 0x240c47c85b3187a 0x17d430986291202 0x235448386ed164a) (w 0x2bc479890511ea 0x243415187431216 0x1baa085cb01040e 0x337458042078c52)) (q (w 0x1c86227846c8547 0x224a3e7c6df1091 0x5ac4398163056a 0xa8c0858159116a) (w 0x2be05788f3120e 0xbf439e82390f41 0xb24485410b9572 0x241c085890d0e86))) (q (q (w 0x241c16287328547 0xa8c45a8549121a 0x4ba151c0af0a6e 0x1cf450586b90cda) (w 0x7e417b8b730e76 0x14dc2c089070e66 0xf6c093412f815e 0x17042de820d17ae)) (q (w 0x1fc43f687911036 0x240c1978b450b66 0x17d430986d111f2 0x1bb448084c501b6) (w 0x2d9459286ef11f6 0x15143a387431212 0x4bc4868af90a76 0x160c47a82a31126)))) (q (q (q (w 0x4be05785850b0e 0x1d2c3a880b511e1 0x241c09788f30522 0x133c2e18b9e816b) (w 0xc240828a39046e 0x9cc05785370b02 0x23c437686290dde 0x23cc14f89090522)) (q (w 0xb2c5348892825f 0x1e5c2e0819b002e 0x1fb43b387911036 0x11a423083cd0fe2) (w 0xcbc1028b9f01a2 0x308447d8a4509f2 0x14f42a388fd16ca 0x23e409788b50a86))) (q (q (w 0x18a424885b30d96 0x242c48189010bea 0x30ac59286ed0dde 0x241447a8907181e) (w 0x5b405a80af0a6e 0x242414888f104e6 0x2aca05ac8f3053e 0x291439e873b172e)) (q (w 0x66e2f381ce825f 0x77a106cabf075d 0xcbc52041df898a 0x152408288b48547) (w 0x2d415ac90d15f2 0x152445a40b5815e 0xf3617b82f5121a 0x11a608381010a69)))))) (q (q (q (q (q (w 0x1ae45cb819b16ed 0x66e376873b0e7a 0x14dc1e68469056a 0xad21e6c0b5015e) (w 0x242414c88f117b6 0x2bc29b80b5079a 0x141c06d8848815f 0x1294062846f11f6)) (q (w 0x1b6447e81090d6e 0x14dc2cb85630e72 0x2e5c0e4890302ee 0x2ddc65d8b41025e) (w 0xafc05788ff16de 0x242c36182c11126 0x282c17982730586 0x2e0c47c40b5920e))) (q (q (w 0x240c2fb85fd1202 0x2e5c14681cb0466 0x29c41e6c0af11fe 0xbcc13982c31216) (w 0x2d448689071416 0x14d62638c3488d3 0x23f429dc4bb146d 0x276c29a88f91636)) (q (w 0x240c45a8843050e 0x72c0bb86e90b86 0xa345a083cd0392 0x11a4276850711f6) (w 0x224c15f80af11fe 0xbcc13986c30582 0x242c3a089071416 0x2d448686d70586)))) (q (q (q (w 0xf3658d88b4816b 0x3fc62181070fad 0x12c447e88f911f6 0x2d424884a50972) (w 0x276c5278b1c816b 0x2d45a3890888d3 0xf3229ac0af11fe 0x95447c890303ae)) (q (w 0x276c4838b131692 0x141c22284630fce 0x23f424c86cd01b6 0xf3605788ff164e) (w 0x21cc47c815f1905 0x24343778b5d099a 0x118c3f8878b079a 0x141c06d86cd088a))) (q (q (w 0x23f429a88fb0932 0x242c05a8909164e 0x282c15f82c31126 0x2bc47f89070582) (w 0xf362a98848816b 0x123a29ac43b0d31 0xa642e34583809e 0x12022c2c0b511e2)) (q (w 0x1b841af827f0fea 0x2404481832f0b66 0x12442fa861f0c26 0x23f422284cd11f2) (w 0x23fc5a388fb0986 0x23c414c8909015e 0xa6448486ed016a 0x119205ac0b511e2))))) (q (q (q (q (w 0x16122c3c4450c32 0x5fc59b40b5816a 0x2a4c0c887f28b0b 0x1b44197858701a2) (w 0x321c1af86e1088a 0x2d1c47d84cd11f2 0x2c9c47e86ef0922 0x23c437680af11fe)) (q (w 0x23cc14f89090522 0x2d2448140af816a 0x23cc14f8909015e 0x12bc5a240af816a) (w 0x2e4a2c3c507016b 0x1dd423245c381de 0x129c19784608b8f 0x51c0a481308bcf))) (q (q (w 0x5262258cac8263 0x16b230cc4f10a72 0x1b023bac4c10876 0xbc23748738b6a) (w 0x58c2c948f588da 0x36c27d84609207 0x13ec0b3858c957f 0x2be624985410e96)) (q (w 0x169a580c6750e79 0x11d258ec43b0982 0x1cf259bc0f1068a 0x6c25a0c6730ace) (w 0xd0c2384b458436 0x19cc2bb873c96bb 0x30866238c4896df 0x14d421d84c10caa)))) (q (q (q (w 0x30d63808c5c9857 0x2afa61ec42b0b59 0xf8c2384abf8956 0x2fec2374c4988de) (w 0xac4157873a97f7 0xac616f8316855f 0x2ef262ec4350b5d 0xed2643c44f097a)) (q (w 0x5642c64c8b884e 0x329635b85829933 0x1e4e1bc81c70f25 0x16aa664c5630ee9) (w 0x99434c4cdb8ad6 0x3386229846e99bb 0x294a671c2350d29 0x1c1c2754ce58ab6))) (q (q (w 0x1adc3924ce78aba 0x33a61ee83e108da 0x20ea675c62b0de5 0x11542c14ced8dee) (w 0x33c626286ee99df 0x1a42679c4270d2d 0x33de34c8cf5880e 0x109c31083430755)) (q (w 0x6442ea4cf986d6 0x33f633b869099f7 0x1632318c1d10c61 0xdf42474cff8a86) (w 0x1c861a187209a03 0x1732681c6bb0b99 0x2d1635d85d1168a 0x326a682c1c503d9)))))))) (q (q (q (q (q (q (q (w 0x194c2ea4c9b8d8e 0x34263808c949a0f 0x1eba685c22d0cd5 0x1474236427d84fa) (w 0x343628e89f48f5f 0x178a5fec56717f9 0x194c2e745e3836e 0x34460d48a929a1f)) (q (w 0x344e30e807103d9 0xeac62383e506a9 0xee42148c5486ab 0x1c00687de98ab) (w 0x28aa68ac97d0016 0x9440f74a2b849e 0x1141c04d178382 0x34661d583b5081a))) (q (q (w 0x2bcc1af81d50725 0x13e437b89e483ab 0x6c268dc6cd0e86 0xb3c44b4d1d8062) (w 0x177c11681ba9a3f 0x16d450f4d218bb6 0x9cc07982869a47 0x13e437b88609a4b)) (q (w 0x349e27c8ad090c3 0x3396288845519c9 0x1c9410f82a70405 0x1d4c24e858c9a53) (w 0xa400f81e69a57 0xb401081e6803f 0x31ce22a8c729a5b 0x1642539c6f714e5)))) (q (q (q (w 0x348a697c42102b6 0x1fec4e84d238c22 0x124c36f85410d66 0x34c60c7818d088a) (w 0x237c3f9c4450fe5 0x6245898b4711ba 0xd7c3dc8af28313 0x1ee453e88dc8f73)) (q (w 0x238c2a08d3111be 0x6260c586f70312 0xa32698c5011555 0xd5c23e4d33838a) (w 0x6f45454d358be2 0x34de13988e9051a 0x256269cc4910ddd 0x128c3dc4d3b9a5a))) (q (q (w 0x154c47288dd11ce 0x2384312862f0c36 0x62c020810703de 0x23743dc88e69a7b) (w 0x1bb40c5862f0c36 0x23844728d390aa6 0x1ef407f80c5128e 0x23520c5cd3b1a7a)) (q (w 0x23bc0c588dd8536 0x8d418388d91166 0x2a2c17983050476 0x34dc46e418b91d2) (w 0x62e16188d90316 0x1bb24a3c2131a59 0x237646e8d378c56 0x23bc0cd81471671))))) (q (q (q (q (w 0x23945a786cb0312 0x134145818b11da 0x282c0e588e70466 0x62623b8a9311d2) (w 0x4bc3668c1711dd 0x12fc24388b311be 0x14040b188e9020a 0x238430f81889167)) (q (w 0x238c37686ef1166 0x23b41398d390196 0x224415f81d10316 0x62646e88d90582) (w 0x66c3f38ced11dd 0x21242228537160a 0x1b340c7818d0dc2 0x22cc377418d8a0e))) (q (q (w 0x6344708b2711c6 0x1ef407a88df1a72 0x239c0c480d1018a 0x282c15f88910396) (w 0x23b413988e90582 0x74446e88d90316 0x23a4599804d0516 0x62646e88d904e6)) (q (w 0x282c0c5c2f318e1 0x237446c818911aa 0x16320c4c27311d2 0xa8446a418d8a92) (w 0x66e07a8950831f 0x17023dec4bd1885 0xa7c4754891865e 0x840f648b38312)))) (q (q (q (w 0x8d40f448dd834e 0x23644748a0a91bf 0x22cc46c818b1166 0x14dc23f48b384e6) (w 0x4360e5810c91b3 0x63a470ca2308fd 0x6260c488eb1166 0x63e22784bd16b9)) (q (w 0xd42459c66d15d5 0x150439548e387ca 0x13e455448e58dee 0x31b44228c9a91cf) (w 0x3092474c32f0c06 0x19b43b548ed8382 0xafc5be8a0a91df 0x288e17b8a6292a3))) (q (q (w 0x2aa62f6840d06f5 0x235c14a8d3711a9 0xd0c23948d58312 0x2aa65548a1e9667) (w 0x235c46a829911d5 0x56467f41898312 0x235e3398cf291ab 0xa32475c1a303e1)) (q (w 0x6ac2ea4b3984ee 0x133626686f2969f 0x2df621d84c70b5d 0xd42612c04f06f5) (w 0x10d434c4c438062 0x12ec2ca4c6d8caa 0x19d45754ced889e 0x52e0a5841299e7)))))) (q (q (q (q (q (w 0x21e2209c4bd0e41 0x17dc5d54721898e 0x2eae2fb8bf090f3 0x345a5f8c3df19d1) (w 0x12f467c4ce98c2e 0x23b630b88ec99f3 0x215a420c5151081 0x1c044a24857898e)) (q (w 0x33fe3658bea928b 0x2fba553c743154d 0x12d46464bef896a 0xf0e1e18c54991b) (w 0x2392539c6cf14e5 0x12543f948e58e86 0x24b6001892c8fe7 0x2b425e1c6071785))) (q (q (w 0x1b3454f4ad18d9a 0x293636d8a4c953f 0x32fa53cc6c314f1 0x1a7c63e4c558d86) (w 0x31e636d8c7898fb 0x11a242ac74510a9 0x58c5aa44698dc2 0x274e36689d296ab)) (q (w 0x2382546c7431519 0x58c5da48e18dbe 0x31fe3618c7e976b 0xb62474c4ad11d1) (w 0xf042be42d98b36 0xa74057457b8af6 0x30762298c1c8afb 0x2392539c74314e5)))) (q (q (q (w 0x1b443f948e58dbe 0x24b6035892c8fe7 0x2a7a5e1c4af1785 0x1b1c5264a9f8a06) (w 0x31e624b8c78949b 0x2d5265dc3071975 0x140c4e94b558956 0x2a363678a8c93a7)) (q (w 0x31fa5dac4ab1769 0x1d346664c7f8e9a 0x24240358a3c997f 0x62406b8bbe999b) (w 0x2dee5bd8cc0977f 0x1ae41448cc513a1 0xcee0c4833a8513 0x150c4a18c1f1171))) (q (q (w 0x307e49e85370a82 0xee41e080cb0a59 0x330631588f3059e 0x2b6440d81d50b81) (w 0x2aec3f387ed149e 0x1b442d98495088a 0x2fbc0418122998b 0x148408b893515ba)) (q (w 0x20b45e087570eee 0x2f5c32684d91052 0xfc41b181950326 0x1db42e085bd07a2) (w 0x1fb456c881b1786 0x330425780b501b6 0x225c387892b09da 0x18ac47985f5059e))))) (q (q (q (q (w 0x184c49c85b3125e 0x24c43688629154a 0x45e0c4861f126e 0x1b743af826f0d65) (w 0x2a2c3ab89430446 0x1c9441486f50e02 0x64c321864d1512 0xf441f88363032a)) (q (w 0x2f0c3b685c10b7a 0x1fb45218ad91036 0x24ec49e84af016a 0x1b442d9870f1256) (w 0x32c49a41238312 0x2a9408b812309f6 0x17d416788971262 0x184c49c862b11e6))) (q (q (w 0x18a4497861f126e 0x48e5b28932822f 0x1ff4549878b1659 0xc145a6847d0366) (w 0x318c23b8a8b059a 0x9cc49a8add183e 0xb3c49e80630196 0x1b8449b85b30bea)) (q (w 0x23cc08b812306be 0x184c49c861f0c56 0x48c2518629125e 0x1bb4314892f022e) (w 0x128c2268480822f 0x134a091c6e106be 0x64e2d485ab0876 0x65636d86e11365)))) (q (q (q (w 0x16cc269c35f0bb5 0x1ace38086c08c9b 0x1dde21d84c70b4d 0x131c28f817d0b5d) (w 0x32242c948298876 0x200c2ab482d8dd2 0xd7c24048038ef6 0x1ed422f4b2d8dc2)) (q (w 0x2f5e4f08a1b0a06 0x305a60fc2730335 0x10844164c638a02 0x33061a984729913) (w 0x345e2a485431325 0x345c461854111a5 0x2dc624e8b709a2f 0x2d462f9863d16a1))) (q (q (w 0x34ee21a85230b55 0x1e8a69ec4bb0f5d 0x152c39547a386e2 0x154c47046fd8dfa) (w 0x35062a6847e9a7f 0x6242a585511461 0x351635d84729a87 0xf3e2c883cf0b19)) (q (w 0x2525a1c1891685 0x6245c240958312 0x19960c48664970b 0x1d5a104c1890411) (w 0x62400047578312 0x2a260c48a888003 0x1d6a3b1c1890ec5 0x6243b0475b8312))))))) (q (q (q (q (q (q (w 0x1ea60c487a88ec3 0x1d7a3d5c1890f55 0x6240fb475f8312 0xd860c4836083ef) (w 0xce2518c1891461 0x62406943398312 0x6260c4877e81a7 0x1a623bfc4df0af1)) (q (w 0x18943784d478832 0x352e31580ae9a93 0x6ea6a6c28f015d 0x353e01c87610f36) (w 0x28c2060c0c10271 0x1bc2126c423049a 0x18442f64d518c36 0x1a4a6a9c5b5038a))) (q (q (w 0x1dca6aac21b0422 0x2082032c0650eae 0x16cc326832f04fe 0x13bc627427f8dc2) (w 0x16cc15144ef8a72 0x1c00588328547 0x1a3a3b9c99b001a 0xeda6abc6550862)) (q (w 0x59c61b4d598ec6 0x7bc01181e8986f 0x35764ab80ae9ab7 0x357e25c84af12fd) (w 0x358636b86d9136d 0x27426b1cac50be1 0x1ffc2854d658932 0x7fc169450b8ece)))) (q (q (q (w 0xde42f747ff83f2 0x291439f41c7838e 0x35a61958d589acf 0x11ca6b5c0210759) (w 0x7142f94d6d81ea 0x35c6022837a9adf 0xda26b9c60b0bd9 0x29321b4c7d90f86)) (q (w 0xa8448347c38e9a 0x248a6bac265149b 0xa544914d778532 0x273c2a786649af3) (w 0xb0c491454f8e5a 0x26fe36186c9137e 0xa326bdc1cf0519 0xa544834b15962a))) (q (q (w 0x8dc1398d7a9afb 0x8046be89231af7 0xf1a188c5d70622 0x113c3604d7d8402) (w 0x35fe139863f0c82 0x26c2188c2650621 0x18f42f483110c26 0xc4618889b10c7e)) (q (w 0x17a637b87410e29 0x26ea31fc7ab1055 0xd42188c3111aea 0x32c05747ab805e) (w 0xbc06383229057 0x34f62278d3c818f 0x35d628e844f11e9 0x3606188829f1279))))) (q (q (q (q (w 0x360e6c086ed1375 0x24f2573c35f15cd 0x26ea188c3110536 0xc444838d810c56) (w 0xa6c48343119b06 0x293c5734d81927a 0x124c2c64ae793b6 0x18046624d8389f2)) (q (w 0x361637b8716998b 0xc4431d863d0d21 0x36264ed8b2c9b0f 0x34846c5c7610f35) (w 0x363e3098d869b1b 0x58c6c8c2c11155 0x273435684d29b27 0x239443387f708ce))) (q (q (w 0x35e2233c6dd0a82 0x361c31589071afa 0x233463188aa939b 0xbdc17a82c11386) (w 0xa544918d931af6 0x266c4e686cb096a 0x187c483882b134e 0x361c10089530c56)) (q (w 0x15042c442019b1e 0x16f456a838e9157 0x361c3158906919b 0x7441008d80920f) (w 0xca441c4201920e 0x12c1be483981a2 0x80414c89ba8097 0x20b42808d90920f)))) (q (q (q (w 0x26fc4cd874d1b26 0x26ec4b584b90832 0x190457149538402 0x254c6be46418c7a) (w 0x26ec30b8a4c92a7 0x18ec31e86910402 0x18b4526499b8622 0xc4431d863d0d22)) (q (w 0x248a4e6c2011376 0x17d44e68953120e 0x8044dd86d70d22 0x18f434a86411386) (w 0x241e49e83110c76 0xcbc4d386231055 0xd7c4c68d7f12fa 0x212c55b8395072e))) (q (q (w 0x1b5c6be87410dd2 0x17d44df86411386 0x26ec25c84190d22 0x10fc44380610402) (w 0x18f434a843b12d6 0x241c6bb83110c76 0x26ec49e899b1362 0x14c0f743118402)) (q (w 0x18f627c88e88c77 0x16f2320c541197d 0x1caa443c5c118ea 0xc422a2c5450cc6) (w 0x80610089bb053e 0x2b82188c063072d 0xb843d449078a02 0xbd418b42e185c6)))))) (q (q (q (q (q (w 0x248e2228bd685c7 0x175249ec0f115ed 0x1a521cdc3a10736 0x8bc2ee43a1887e) (w 0x6440f3422b8456 0x188c0da4953836e 0x25f61978a1892d7 0x12024c6c56b16a5)) (q (w 0x20ea4cdc76306ce 0x7d631c81f504e2 0x1f6455a836517bd 0x1114000875b03ea) (w 0x1342000ca4f13b6 0x7d61d883af0876 0x314a138c2c31a3d 0x148c5e049a78e82))) (q (q (w 0xa8405749b18a26 0x5c40be88c49377 0x270e5ed88b0937f 0x249c48d898d1251) (w 0x248c1db498d916e 0x27362a585510dee 0x1a6250cc43b0755 0x2502526c64f0c42)) (q (w 0x7342f74ad584e2 0x2b8e3a0853295c3 0x169237fc6ff1789 0x1d044a045a58402) (w 0x19b44114af78e92 0x8045224bc58c16 0x140c27a87d8948b 0x193c31085d497af)))) (q (q (q (w 0x31d6161892897bf 0x1d342994cbf9392 0x35de17b8b729a3f 0x35ca6bccb531171) (w 0x1cea6b9c5b50cda 0x303c4e04d7d85ee 0x35dc4874d7f8402 0x1ad42e64d819252)) (q (w 0x16d430585cc9b0f 0x247448f8a011b1f 0xbc610082f09b23 0x27a101c2010405) (w 0x80455c409f8402 0x1dae100876a9573 0x2b2a15ec2010579 0x8045054acb8402))) (q (q (w 0x1e8610087a09417 0x1e7a558c2011561 0x8045c3479f8402 0x28ee1008a3a970f) (w 0x17820ebc20103ad 0x80454545e18402 0xc0e10083029517 0x2c7a58cc2011631)) (q (w 0x8040034b1f8402 0x976100825c800f 0x32005c2010015 0x804607400d8402) (w 0x2ee61008bb8981f 0x30c2399c2010e65 0x8046594c318402 0x2c261008b089967))))) (q (q (q (q (w 0x254261cc2011871 0x80464e49518402 0x1fa610087e8993b 0x2ffa3e8c2010fa1) (w 0x8040974bff8402 0x42e100810a825f 0x34a22c2c2010b09 0x8045154d298402)) (q (w 0x23be10088ee9457 0x358a6b3c2011acd 0x8045624d638402 0x243c5dd89288403) (w 0xb044514ac5916e 0x364e0e889ba9777 0x26823e1c4f90f85 0x1c41e4d9597b6))) (q (q (w 0x246c6ca89349b2f 0x16ee38885ba9b2b 0x267c6ccc2c31235 0x36766c089269b37) (w 0x2e7c6b38b971515 0x1f8a6cfc2730e02 0x266c1db4da1801a 0x117c5e980d5066a)) (q (w 0x1b1c2228c7708c6 0x2fda63bc4970db6 0x1b6c36386e917b6 0x2f6c49c4da3892e) (w 0x185c3368c2c9b4b 0x18741d54c2d9b4a 0x12041ab8c2c9b4f 0x210c50d89db18ee)))) (w 0x1b6c2228da3108a 0x14e429f8537092e 0xda39376 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,20740267558423888096876013748756638040286351954392476987473924),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,126033025614159698469126149),(15,792726454290980997),(36,113260906135695),(37,1035941177416278159),(50,178283314408939000453610389508),(74,571691990604895075436296667886447623307281),(79,4422080338314117699579800034803847),(87,1376296),(90,12544240884268099248157),(96,86441664369572614550757395),(97,15975249690491451768851),(99,896324638145159302),(101,1843241),(105,20605184100368234123130393486312914948),(133,1148539963723473053),(134,1071984270167023791),(139,1139547607808778304),(140,9408830389920510238877),(142,1117002666804453463),(143,544759509646406076895413289100),(145,1540287703248609299),(148,837758051981418645),(151,140202632167596),(152,8228238736214193242252),(164,2596440612436604691931938643697696),(165,14966702223),(196,207993875794555023565875363844),(197,106114818891945),(198,871548477969045276132095819807),(199,1031442526463664276),(201,74961702850860256048349344),(202,136354877857879),(205,959366238378991749),(206,10773348923201055662084),(207,108205022599515166275854434),(221,1324083581899038726),(227,8560329705974398263431),(234,487338849888236706186831970438570788069413),(235,1013416030843011231),(236,8523409190730717003911),(237,27808540860936797768810504),(238,7859218307238809895077),(239,136904701567177),(250,614088385079247602024996962440),(251,1769972931565568044),(254,8781695134059420057773),(256,1040433780048076967),(257,12483674284),(259,136903627808969),(260,3969690553638714945877731433676775144420655140),(262,479156124313813732948671675489898684153888),(274,10551960975468025610271),(275,140203236507838),(276,115457138711704186634248239),(277,108203214755541699262930991),(280,124825649438156246720233486),(283,12752167047),(294,144294679032498808326202026140991415001134),(302,106115355779217),(312,139100368142364),(318,8458066897759923964227587458506773),(319,18278994567687549742903860484079427637),(324,103372566222737596700352597),(337,19275915564526236647572706930163220500),(343,140202632241307),(344,106114684551231),(346,1144006670839177256),(350,16979968157),(363,138551351476380),(364,4523514670462009017169062422265996),(366,972895731307806868),(368,14905541226988472623148),(369,106114684551327),(375,15237542081323005026377),(376,140200686117036),(380,108203214782563847118823494),(385,1148539962448511135),(392,99135754527527676485861417),(396,80273342496835),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(412,28110329535436439895031814),(413,247610980104290664207699984388),(424,954875284611965060),(425,1026932878649892996),(426,586853704731496090487578239174),(432,8052963399303364421297108674953220),(436,2150187984958800258232302042628102),(445,963883583378350214),(446,1035941177416278150),(447,1035945575462789254),(448,1035945575865442438),(453,2393596711475411674350242604179526),(461,8707894637619850805385),(464,1071986468787191953),(475,15053020595190753755202),(477,112709740839044),(479,113809252466820),(481,9408974512256620175567),(482,120406322233476),(483,106115020210300),(484,14093884498192089227295),(486,2576158208575276859684587399536660),(487,106390194929471083827011616),(491,8486403092793753395252),(492,85837127740363340568043540),(499,887303695062114436),(506,108203214755541699263078479),(512,130568047225458517709733902),(521,1031445275377049801),(529,262470492148165809933201719312),(537,7969916788280344584325),(547,102762974726249779869425732),(556,981902380739747986),(558,990910129817288852),(560,12544200349672429617172),(563,314474552969101674194794111049),(564,124825649627337670391423046),(574,1540282755513507910),(577,1540284404713701407),(581,102763306898245296610058260),(614,136904768757961),(617,886400735498763035597200875593),(631,21270000932260551491008913864999043092),(645,2150173130585465956269840052797468),(646,990910129817329812),(663,1135030266232471708),(665,4722911475605470634069),(666,1062977070509400240),(669,1013430876867567764),(674,945824880326280696911385862223),(679,34894779011852227190011069044398328064087014342687),(684,2555846082063747991168796903096350),(697,1040449725315408017),(701,1144037465621446814),(702,11275280449),(705,999917878962176135),(706,139103321989265),(707,12544348975606958465053),(711,115154907121677145612091424),(714,9335065929974743187604),(722,16980123808),(731,15436906723),(733,68623930875785650539425724779484192818),(737,1031423832416821381),(739,59157542118928731860879054290394054676),(741,1049447026616762533),(745,1130533264211607716),(752,16980123822),(753,108205022599515166208704582),(754,136904768757975),(755,102762421346446116274118676),(756,114852638899400975483502684),(774,10810269458237556883522),(780,316950433342788808128879845408),(792,9150634525732254580777),(797,1044931881915957257),(798,316950433453563853661474037833),(799,33551602663459632861003820),(800,38388007003775089955758153),(805,269902968788186869195566759980),(806,886400735498763035597402202185),(814,9335097462319832473764),(815,1135037413527748780),(818,314470321470415540720478142508),(820,1648378493358686254),(821,1648386740299874350),(830,1144045712428351662),(850,1540282755513507891),(857,1148557008368713906),(885,136904768676053),(893,14020102025498824769595),(894,115457138711701987074465879),(895,115457138711701986000461855),(901,1017933926738911410),(902,1144052860663316666),(912,1031448024021803144),(920,14093889002892771967038),(921,140202632290476),(939,1751936540138848260),(940,871548477747684348346891501597),(941,1787965337157812228),(942,93394242494713510253731860),(943,1751958533056086060),(944,1823994134176776196),(945,1842008532686258180),(946,9924825742699498405954),(947,14352044320389790793794),(948,15384998937023700566036),(949,9298230997419579277484),(950,99135643847059385736527913),(951,3547445),(952,38388006895679902000398401),(953,1008926177124515936),(954,1013431976379097248),(955,1013431976714739913),(956,3318031),(957,14499618272979467206722),(958,3252501),(959,8265145769249180598430),(962,38388007003775639510253630),(963,139654620700759),(964,102763306749625409194074141),(965,3547417),(966,3416349),(967,138550546129052),(968,3547421),(969,1040457422433755271),(970,3547423),(972,3252517),(974,35062649212482430412857364),(975,106114684551325),(976,12953436317),(977,8523409192380991725769),(978,14093889002893308944478),(979,14942340130748496445506),(980,1819512527466643500),(981,954875284611965077),(982,129661352860747545828704270),(983,9335065929974743187652),(984,3416373),(985,8412616116498780954676),(986,940873120095352198416701169733),(987,62871263824369476659413128),(988,31133566520766339901628454),(990,968391031363379333),(992,3547457),(993,37783396443450692820705300),(994,8412530547011919970436),(995,8781442908838572581009),(996,3318111),(999,314471832295657679477908611092),(1000,12953321629),(1001,257518127491198472072242298888),(1002,80273342496875),(1003,756685010740740136),(1004,14610298737421724516418),(1005,1026900988382969956),(1006,900800198816596040),(1007,954843394345042004),(1008,864771401797632064),(1009,1134987379439861884),(1010,1040453574143418569),(1012,140204712665248),(1013,140203706007731),(1015,6641476438213530296372),(1017,3800484190580992712740),(1019,3449175),(1021,3514711),(1023,105565197295772),(1024,8560194582591139094664),(1025,2555846082366163931527589801771038),(1026,1143994578694602878),(1027,963850593599782998),(1031,3514721),(1032,1035908187637710950),(1035,12581242475301330321500),(1036,3449189),(1037,3481957),(1039,309521885896220999690804895785),(1041,1071984270167023814),(1042,3481959),(1044,1013427027637182621),(1045,1843368),(1046,21270102396309607776060446783033704480),(1049,1008886589873487968),(1052,972894623742074901),(1053,124826092412252981700476978),(1054,810728206269186100),(1055,657604719426961424),(1056,1139531116745236680),(1059,2596457951153937301134535169900632),(1060,292188911588520834529724375060),(1063,314473646569853334957396074527),(1064,38690090862208159234842697),(1066,38388006850631808615448607),(1067,9335065928324669931654),(1072,21270224108098994920349051613742800928),(1073,1026930674324283433),(1081,1126026915805282482),(1084,13208413748962578186278),(1091,59156568563266547544185103954687098884),(1096,881448370657337264749968695332),(1101,1117012568181407864),(1109,871548477969045276132096270416),(1113,140204712976574),(1118,711649014467035166),(1126,19275996696640531701773554442528407620),(1130,106390194929469984315465759),(1131,1148545462221480112),(1132,12618577314011329257554),(1133,126034796825896133218549796),(1134,8560104494653659848837),(1135,8560149533948669903012),(1136,945889557894546081319138033751),(1137,1067469673342738564),(1138,14093884498193632993367),(1139,841837009926003066741935742996),(1140,316950433453563853661138493513),(1141,8560081978854747472005),(1142,127006881996969),(1143,77078319204407881946759340),(1146,990910679573217413),(1147,8449622214435878797445),(1153,106390194929469984315408413),(1155,106390195055573523063570461),(1161,76169411000695342704590996),(1169,8458081755156237015113465927999565),(1174,8523422693281852891271),(1182,8449599696438547423365),(1186,9408969986663605567636),(1187,779215655408935045),(1188,8302007721203017785480),(1189,125358553636981),(1190,1148547662855143593),(1191,9371972920119111884869),(1192,140200686035104),(1193,792726452276879397),(1195,16644472873),(1196,99517144924293),(1198,8412616104406569263134),(1205,8596993480850920480900),(1214,881448370657337257603008897060),(1222,6641395388264651063326),(1229,67963718160773255231715762719082823684),(1235,115457101809208290205089886),(1240,8302030241949530955840),(1245,1376377),(1247,869283249305419806),(1249,8191223662971395751964),(1253,954873080286290009),(1254,4650260735986674004680959797062793231340314690),(1255,115457138711705835902058558),(1256,12618104422856315822165),(1257,940937193274485733610467500109),(1258,14093889002891698135102),(1259,3416421),(1260,9408812373322977894598),(1261,3383639),(1262,1481735960357691462),(1263,255044061096568090692025655304),(1264,3416445),(1265,12618126954048994869335),(1266,21270183535851542844599138460688384032),(1267,2596457951153199336783898911285280),(1268,1071984270166614182),(1269,140203706269907),(1270,1144052852475240513),(1271,837756402579759253),(1272,1544783052847349768),(1273,9335115471769868869780),(1274,140204713017564),(1275,103065206253218178899132484),(1276,3383679),(1277,3137917),(1278,38388006981251043833683999),(1279,7969952822025367494789),(1280,1067452076055625780),(1281,8006751685094735937600),(1282,115759370139584047006679128),(1283,2810197),(1284,9150310206077084893214),(1285,12953493678),(1286,1013431976714764489),(1287,13023932792477925957714),(1288,103669669072943054303297556),(1289,1116978477548609557),(1290,2941271),(1291,136903694819497),(1292,8560302678878136615108),(1293,3416405),(1294,2892117),(1295,1044962122311188649),(1296,3449173),(1297,140200685936800),(1298,8117540287063797637321),(1299,16711876809),(1300,1130503023950635156),(1301,106115355779241),(1302,8117540287063462060180),(1303,8560320674033514651784),(1304,262470492037476332793191841836),(1305,118760678555720),(1306,1540297599323136085),(1307,990910679707459732),(1308,140202632265900),(1309,105015844151461),(1310,1116972980930379896),(1311,2924885),(1312,19275915559573569796066474858350149652),(1313,3514709),(1314,17114325164),(1315,1044941227764777096),(1316,85837127803393394319007764),(1317,3449209),(1318,1139536613766406320),(1319,3383655),(1320,115457138711701986202050622),(1321,9335052421375286984858),(1322,1013431976714764495),(1323,1144045712428294318),(1324,1071984268623323333),(1325,9298185943824139460677),(1326,316950433453500795569303691284),(1327,1044930232648499336),(1328,8560158544446727987336),(1329,106115624149152),(1330,1139538263033618601),(1331,7748727258272121534195175791452222),(1332,85838345315523856779345932),(1333,12618117935304868028486),(1334,1044941227764793480),(1335,905329639316308104),(1336,4686036011203080978520),(1337,14020097521897922011165),(1338,7969952819276588228756),(1339,7822320306140880773172),(1340,103065649051646487643783256),(1341,8560320698775009566884),(1342,16711852233),(1343,274854729019115366590001463342),(1344,3137879),(1345,21269757543346214512906990909785669640),(1346,21269757543346214365297005674597974024),(1347,140204713033950),(1348,262468981064678267941168398340),(1349,16980025518),(1350,314474553264218049226603929629),(1351,13023977845518911832156),(1352,2596457951153752739105010686230560),(1353,12148048020),(1354,2596462895357238023783994054197280),(1355,103064763441275221303656456),(1356,8560081976655388745861),(1357,21270224100671354205007912149505785888),(1358,1148541614803321039),(1359,126035128849273411341033549),(1360,1139534965237235890),(1361,102762273731957281459183645),(1362,8412616123095850721344),(1363,38388006895680449608409117),(1364,574474002033391393987513073798),(1365,2596457951153752739106110466359328),(1366,130857454665901),(1367,103670111835338168452448288),(1368,9298230997419579539660),(1369,140204578291884),(1370,12618036868861905264725),(1371,3514697),(1372,106114684543133),(1373,102762421323925919114084425),(1374,98966516178965),(1375,1531277205324726301),(1376,1013428677844263072),(1377,7708157487304587255841588087791636),(1378,76472749255711228795715614),(1379,2596457951153752716584813324812308),(1380,76169411045732989051043988),(1381,12148129949),(1382,864790645934915612),(1383,14020102025498824769619),(1384,126035239624308497970798660),(1385,1139538264443338916),(1386,864790642579472412),(1387,900805693085909013),(1388,3481929),(1389,115457138711705833821421599),(1390,105563586043937),(1391,1535775853592608776),(1392,1044962122311188615),(1393,38388007003775639510245461),(1394,287229897655069168270947024904),(1395,8376927351593283010995480424947750),(1396,3449113),(1397,140204713033918),(1398,138004615659676),(1399,8560320698775009263749),(1400,8006751685094735937577),(1401,13208332683068834390054),(1402,316941969976567255590391824416),(1403,1135012667871715449),(1404,106390158035979087915786269),(1405,137454121795731),(1406,137454121820307),(1407,1040437078246555688),(1408,140202632265903),(1409,125356406153333),(1410,102763306749625409193877524),(1411,1044962122310688903),(1412,106115020087441),(1413,12581255987749882593372),(1414,130857454641328),(1415,8412616116501197168692),(1416,8560302678878136598664),(1417,16711950537),(1418,1035932379846656168),(1419,4543774787472993519448473048547464),(1420,17114833077),(1421,12618144960200697258015),(1422,1013431976714756297),(1423,140203236073608),(1424,106390195055573523063545888),(1425,1950107019310694408),(1426,2040037),(1427,16711950551),(1428,2576121061911433025948964503060488),(1429,140203236565161),(1430,12618036865563303231561),(1431,106114684674208),(1432,106114818818207),(1433,8449599694789079015572),(1434,12752167078),(1435,8117540287063193264261),(1436,12752216230),(1437,1117009263874285657),(1438,1121524414547656776),(1439,136353871331448),(1440,140202833731774),(1441,2150128559605231334346751075393563),(1442,70126147096801536703266948),(1443,16711950549),(1444,2040039),(1445,1044962122512515238),(1446,14362591365),(1447,8707908163811694420101),(1448,77077544414117043620905126),(1449,140204712902815),(1450,38689906309189132674957341),(1451,3121509),(1452,13171551798108588245100),(1453,8302007728900404797638),(1454,8449581680390569533588),(1455,127006345150639),(1456,10330573013988818427912),(1457,1148555359034204353),(1458,16711868629),(1459,102762421305909871135719444),(1460,6896583826352857004366684597256212),(1461,2596457951153752698568765346127892),(1462,13245293718063838543942),(1463,140201625632927),(1464,2596448046424512667976128891904082),(1465,140204712902846),(1466,871548476862213607912533917727),(1467,140200686010534),(1468,115759370031484460199510048),(1469,1035937876733272169),(1470,1013430876733251744),(1471,140204511650014),(1472,124806717800596),(1473,1071982620496699568),(1474,386578382959305069783817477890380000296977),(1475,12953493664),(1476,136353871233054),(1477,115457138711704184554004511),(1478,130857722839121),(1479,114852675792889672658231325),(1480,1135012670959091868),(1481,1031423832416747653),(1482,12581251484149852373057),(1483,16040476847),(1484,130853695758417),(1485,140204712542383),(1486,108203214782563847118823462),(1487,99517749108884),(1488,1148555359436939483),(1489,124258908332210),(1490,38388006850642804872568861),(1491,871548477969045275582340005917),(1492,8301827554674377588872),(1493,13208413752811003355174),(1494,106115690905630),(1495,14130737436900499054674),(1496,38388006855147505152696351),(1497,14020097521899197399105),(1498,316951037731911640797694902301),(1499,77078171589914098054824056),(1500,140203706032305),(1501,1008912431550562332),(1502,9335025395928628043977),(1503,1823994134915096582),(1504,981897982156210240),(1505,12101519022650443767849),(1506,140203236565190),(1507,118210385412126),(1508,14130629332913497563162),(1509,871548477895258297638033424416),(1510,1711506405456773227),(1511,14020102025498824892508),(1512,99135754527527676485877801),(1513,12544308438262711230531),(1514,129756332163183),(1515,119688268305299409180672066),(1516,139104261415079),(1517,140202632290485),(1518,138552894587004),(1519,1139536613296603300),(1520,487342838059039030530517150028707184369696),(1521,106115019800604),(1522,1148545463832150192),(1523,107598678076773038438522948),(1524,63477776523861256272513163484692340768),(1525,114852675792889672658362413),(1526,108312969494662),(1527,12101532540045925842961),(1528,1139529467276435661),(1529,76170185763930494244798588),(1530,8117535783463230546077),(1531,1135012667871666273),(1532,13134604256868827963460),(1533,623989487689483388551901184148),(1534,140204712927439),(1535,8043748802220925706372),(1536,8560262138234951237713),(1537,127558852821167),(1538,981902380337037398),(1539,4219251282054889266484086431613062),(1540,21269757543346214365297005674463756296),(1541,1148548762098712766),(1542,65289853509026811628535944),(1543,140204712902837),(1544,812120101569158100485777981445),(1545,1765480330611507246),(1546,2596462903820604245338181943885856),(1547,314474553190431071833998753823),(1548,1117012568382709880),(1549,68916741670855888258367620),(1550,8412688192242479177875),(1551,117110136447109),(1552,574473094970082798742581878982),(1553,9372080983420290474079),(1554,117661570236615),(1555,99139185693987378546917384),(1556,16711934167),(1557,5132024102819174754963721633185968),(1558,77077212246613580292341824),(1559,1148539962515619999),(1560,1148539962918166685),(1561,122408425186410819356295234),(1562,140204712517791),(1563,871548477895258300936769511453),(1564,12953534641),(1565,139104060407987),(1566,8302034751047723122833),(1567,959366236432547868),(1568,7674633752568625479820),(1569,954875284611965093),(1570,70125667467949770584162437),(1571,8560262142083443769477),(1572,972894631594926228),(1573,7969952822025031950483),(1574,106691983639995675218427924),(1575,21270000932261458332952081026183856148),(1576,108207678930658481849278502),(1577,115457138711705835902189662),(1578,874024357973937155575280009304),(1579,140204511314095),(1580,140204712829133),(1581,7674633752569565028492),(1582,1013430876934611104),(1583,127005539819679),(1584,9187528010580400718036),(1585,314474553190431069631217393693),(1586,12544348968460132958237),(1587,107599010100150317097787465),(1588,136352864411737),(1589,1067478469435760772),(1590,1139538264174731440),(1591,7674638256168252850309),(1592,104465551450281),(1593,1148538315999994054),(1594,1144053406526062644),(1595,465562772592098713406242008442857006473294),(1596,4464535454786058362900),(1597,34714656067124385479094888945857960933511700119590),(1598,38690238458679296669712467),(1599,309521583664748079435978833952),(1600,14966915271),(1601,10330573038178879569937),(1602,119861130461395),(1603,1139528917520589001),(1604,174244678830568306901487180046611637338129),(1605,8560262141533687939208),(1606,12987084341976450539537),(1607,515044718053547161499015979150),(1608,1035950524204638342),(1609,930969599633477189230060568649),(1610,139105000005852),(1611,139103590645979),(1612,106390194929471084095537183),(1613,113643749955258445145481289),(1614,140203236270257),(1615,140200685994144),(1616,812120101569158107083049582600),(1617,1044961021591658672),(1618,1130525566757953671),(1619,1044962122512015495),(1620,12618036868861905264713),(1621,15237474527328661594185),(1622,2596440612436604691930289309106208),(1623,37480722203628425615786021),(1624,15237542081323072151634),(1625,140204712665278),(1626,106692426492474328196382808),(1627,2596462895357311828775237493342240),(1628,1148548759816749222),(1629,140203236270255),(1630,174244678830568306901487189053811697385501),(1631,1144020416680919092),(1632,564567156693471053444235296900),(1633,21270183525948022124474214741223071776),(1634,255046176864326375480163336233),(1635,21270102391354220583183144566752149535),(1636,1148541614467653792),(1637,1071984270166704294),(1638,74960817064825511073480744),(1639,1044961022799421613),(1640,17115859209289541455071325853751853129),(1641,1062977070912282788),(1642,140202632265907),(1643,52896666541324006669254792),(1644,115457138711705834291388478),(1645,9408852908468268695711),(1646,1062977069368484009),(1647,2040009),(1648,990910679572709523),(1649,1071986467646464175),(1650,1139534415481462938),(1651,9408852908469007302810),(1652,127005338443912),(1653,16711876777),(1654,1139534415213011092),(1655,999919528296767623),(1656,16711868617),(1657,140204712640687),(1658,1062977069435707568),(1659,129757943029936),(1660,1031442526463713481),(1661,1062977070777794597),(1662,1062977069301235887),(1663,14020102025499227496493),(1664,569519521424225367597751271558),(1665,1062977070777917636),(1666,1044962118485704840),(1667,1044961020786090148),(1668,140204712960220),(1669,1648386740299874343),(1670,1148557009039925461),(1671,1044961022799356068),(1672,125906229469332),(1673,8523301078498788278405),(1674,981901280825409620),(1675,1144031963700273247),(1676,591805464962424588981524570308),(1677,314474552895283167754157989920),(1678,887308094182588581),(1679,37783396443450693290483797),(1680,7261830582517546880698291272876038),(1681,127008962560169),(1682,117110136406173),(1683,1032480683002443306715843305540),(1684,1139548159443722414),(1685,871546361242042795309518037024),(1686,792726454291046533),(1687,871548476862227118710610714641),(1688,2596457951153752739106110197465117),(1689,127006345150633),(1690,846822926517796851447824580695),(1691,2039977),(1692,2039897),(1693,1013431975707672733),(1694,1139534415213011140),(1695,945889557894546081318735372319),(1696,103367511418528140333039647),(1697,2576128491667288936085707345477676),(1698,1022438075987951764),(1699,129757942775889),(1700,136904567357609),(1701,16712015912),(1702,11274821685),(1703,19948973304261589441044484),(1704,136904701575337),(1705,130857387729065),(1706,1071984268623061157),(1707,1139541563179376841),(1708,262470492037476332790507159556),(1709,1044931881915957381),(1710,16644473000),(1711,136353669652553),(1712,139653412757623),(1713,71939646596761015184359593),(1714,1540295950055694421),(1715,1148555359906676908),(1716,17614096571487847391846150224063021060),(1717,65289669010057028514783365),(1718,8117526774614708363397),(1719,1071983720075411625),(1720,963883583378350217),(1721,140203236565158),(1722,9335065929974877429893),(1723,140204712902849),(1724,9408979010356272168990),(1725,1035932380047982760),(1726,140204511576257),(1727,1139532763663155307),(1728,9335052399378812108852),(1729,871548477895258300936702566432),(1730,14020102026598940573804),(1731,1130533264413204676),(1732,15237474524030059561033),(1733,1328598175166021636),(1734,487303957653347351237809703411875531767812),(1735,129757876101316),(1736,7231934393003637768244),(1737,991273),(1738,8265141213414830899252),(1739,65894058146388948185825332),(1740,1139533863979843636),(1741,1008912427725357108),(1742,8191165085937522180148),(1743,1148557008100040852),(1744,76170370343991457789018236),(1745,23295492485240820491775694966183465729525046485056),(1746,9408875427564104761408),(1747,69823436013043914066395305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756097,get4 s2756097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286c4ed8c77136d 0xa344228843038a 0x1d3413982f50dd2 0x368c4e48d171286) (w 0x125c36d86c708ee 0x31de29c853f1376 0xfe41fe8b6d05f1 0x117c5e983351006)) (q (w 0x125c36d86c7088a 0x16f4322875496db 0x120418e8803066a 0x11142ab87c910da) (w 0x16cc24b86db0d8e 0xfe41fe82f8866b 0x206c42286e9066a 0x1fb450d89db149e))) (q (q (w 0x1b6c3638b6d0fce 0x2eb41134335892e 0x9cc184828c87fb 0x36941fe88b915fe) (w 0x14dc19a8d9307fb 0x155e13282e2866b 0xb04447475582ee 0x30c444b47c98eaa)) (q (w 0x1f2606d87c91172 0x2dda401c17714c5 0x1cf433085dd036e 0x6dc628486d975a) (w 0x22e4184828d0e7a 0x293c41d826b10da 0x11143e484630fce 0x16cc24b86db0d8e)))) (q (q (q (w 0x136c1fe827b1b2a 0x9ae29b8d93066a 0x250c19ac177170d 0x26ec13589a111a6) (w 0xafc097426b98ee 0x30e08880c287fb 0xebc53083e50cbd 0x99421d862d0d32)) (q (w 0x1f2606d8acc89b7 0x1a5c0f48661033d 0x1e74497843b0c5a 0x1f9c52786db0b66) (w 0x111424b86c708c6 0x276c2408357185a 0x96c3e484630fce 0x111409781f90342))) (q (q (w 0x9cc24b86db0d8e 0x26ec29b8bdb126a 0x12020cfc26b0a86 0x25c44ed84db06ae) (w 0x118c02980610fce 0x5fc06d8ae5111a 0xb045c389c3029e 0x125c36d86c7088a)) (q (w 0x150c0cf89a11286 0x26ec2dc853704d6 0x22dc0b88a62833f 0x249a135c0e1157a) (w 0x9ac3e4c7c30532 0x9ae0cf89bb175a 0x9ac48780e10f91 0x200c48d426b833e))))) (q (q (q (q (w 0x26ec5d68299116e 0x243a135c26b033e 0xa6449447c98532 0x20ee12787a09007) (w 0x21b60be82f7062e 0x22360708abd1236 0x2ddc48f81b71739 0x1cf435c866d0cc2)) (q (w 0x293c14c82f71afa 0x150c44684630fce 0x67c3e4880304d6 0x1b6c36384451376) (w 0x2cb20cfc537092e 0x5dc447426b940e 0x2e0a446c9bf1146 0x14c57249bf8cea))) (q (q (w 0x281e0de8a0a9387 0x188c530ca2b03d2 0x26b45b6c2b30352 0x26ec0cf853717b6) (w 0x2eb60058d969707 0x85c6874bd3801a 0x188c6be87330d6a 0x188c0d28d0e985b)) (q (w 0xa64616891c9863 0x14dc4dd8b831006 0x188c0f44b83833e 0x188c0d28d06985b) (w 0x23cc0688d1098a3 0x2e0c49b87c91b26 0x14d44974c77833e 0x96c329879d1a0f)))) (q (q (q (w 0x9cc595812f1272 0x31dc3e189350c46 0x23cc29b86c70f92 0x67c49b89411b26) (w 0x28e20cfcb831286 0x14dc6bb47c3948a 0xb0c4014b83833e 0x28aa5c1c19f1706)) (q (w 0x343eb4c77856e 0x28ac18b4d0f800e 0x365616382b705e2 0xadc2f08a2b165d) (w 0x250c58c87c8965f 0x2c020cfc19f1706 0x2e0e545830b8616 0x297a6cbc1ab03d9))) (q (q (w 0x297e316812f0342 0x36820cfc29f033d 0x21e26d0c0070016 0x21ba6d1c2f91a16) (w 0x193c2ea486f82d2 0x16cc2e04da58c46 0x36ae31685349b53 0x36b6133862d03dd)) (q (w 0x31c26d7c29f112d 0xb2c5668db1948a 0x96c0f34db384e6 0xa340208a450342) (w 0x36c45654db58386 0x26ec1398db78596 0x67c2838bdb1b5e 0xa7c4a04daf8a6e)))))) (q (q (q (q (q (w 0x14dc6d78c0f17b6 0x22dc5a989269b5f 0x67c29b854309f2 0xa7c4874db99b5e) (w 0x116c0c9817d1b77 0x13b429b86e308ee 0x141c44a8db91236 0x36720c9cdaf033e)) (q (w 0x14dc6d78193053e 0xa4c49a41938532 0x94412d82028527 0x36e631681eb1b5f) (w 0x2e1a6dec1010fc5 0x22c427c89a102fa 0x64c494819f0a0e 0xc1417f8202833f))) (q (q (w 0x36fe2d98d2085ff 0x67c6e0c29f1285 0x250a0cfc2990326 0x31dc1714dc3997e) (w 0x67c14c8dc298ef 0x360a0c9c29f0326 0x1b6c363874d196a 0x36c63c419f892e)) (q (w 0x9c45f189409b07 0x249c1648abc9b87 0x31e406d8dc30f92 0x32d20cfc14f033e) (w 0x53c0cf8d2b0ea6 0x67e24b86db0d8e 0x360c13889511281 0x1f246ca8926996b)))) (q (q (q (w 0x347c0cf89bb196a 0x67c3a98532833f 0x13ec27c8dc2833f 0x347e1648894996b) (w 0x13ec65a890f124e 0x64c14f819f09f2 0xbdc659419f8532 0x102c2068736996b)) (q (w 0x10442bc440b8702 0x2a2a695cb7315d6 0x10c46ab86990472 0x15dc5e04d838caa) (w 0x21b44874dc38ade 0x371e5038b769b8b 0x2af406d8273112e 0x246c16089349b93))) (q (q (w 0x4841608db29b97 0x37246e58dc51b9b 0x64c63c89bb033e 0x37166e2891a98f3) (w 0x26ec6e28dcd1375 0x371e1398dc69b8b 0x225c2838b191281 0x13c2054dc99b8e)) (q (w 0x178448a8cbb075a 0x16742cd805300c2 0x16146ca810f10ea 0x249c19481510e02) (w 0x122c232898d1b3a 0x243c55e88951236 0x1e2c50d8dc51b92 0x11dc4e887fd0fea))))) (q (q (q (q (w 0x125c36d86c7088a 0x67c0c98c791376 0x9e441e419f853e 0x10ec31686968817) (w 0x2e0e2b58b82931b 0x30a0cfc299033d 0x1040f340c384da 0x19b412d869084db)) (q (w 0x2c6874c798c2e 0xbb617682029a1f 0x22c4245c0db0915 0x1fd450d8cbf0582) (w 0x24a424b86db13a2 0x67c4a181930532 0x15042994193853e 0x16fa0cfc1930e8e))) (q (q (w 0x36560c88cbf8c86 0x223c45382f51a65 0x27344cd82730582 0x210c4ed8445063a) (w 0x26ec24580df01aa 0x1d0437488451436 0x154c36d84970d8e 0x276c22284810326)) (q (w 0x64c3a086e91086 0x371636d84970d8e 0x266c49c8c5f1599 0x122c06a80df04e6) (w 0x371449588b9139a 0x211450d8553088a 0x1d04374884313b6 0x1b6c24b86c70326)))) (q (q (q (w 0x67c4468b869b8b 0x1d046e28a5d0aa6 0x4043f0488d8326 0x24e4137899a9b93) (w 0x317c2dd86471a86 0xcdc56687170446 0x1b1c2228d11126e 0x1bdc3a084970db6)) (q (w 0x154c45c831b13b6 0x3bc6e4426f84e6 0x22e444b826f01d2 0x297418d89cd111a) (w 0x11146e2846508c6 0x278450d85531376 0x210c37b88451246 0x1b1c0c987410dd2))) (q (q (w 0xa32137c6db092e 0x93c0eb43378d7a 0x20f20ebc7a1058a 0x75c44a45bb818a) (w 0x246c48788b70916 0x154c0cf89bb04de 0x1d0437488451436 0x1b6c24b86c70326)) (q (w 0xbcc0de8b3484df 0x34644c643c7878e 0xf1a446c2650c5a 0x1f821e3c9bb04de) (w 0x2564080892381f6 0x3e41288d2c939b 0xb3c54581bd018a 0xf1c4a088b9139a))))))) (q (q (q (q (q (q (w 0x64c2a989bb08b6 0x5dc63b43c784de 0x249c63bc8b714bb 0x26ec1e3891b121e) (w 0x9bc0c98553033e 0xf1e571819284df 0x29ba6e2c0db17c5 0xf1c6e24dc980d6)) (q (w 0x71452b4dc584de 0x29bc26d8a57837a 0x43a26dc265131a 0x136a6e5c053029e) (w 0x1844b7862d145e 0x5fc087888b00a6 0x267c1328b87029e 0x27443fe878b0586))) (q (q (w 0x64c39384970db6 0x37141e3819f1376 0x2b8c56a44db84de 0x34b44914a2f81b6) (w 0x40454581bd04a2 0x94431d4923939a 0x18b431dc10f037a 0x2b545b481511516)) (q (w 0x79a56ac9411a22 0x6f4128810f00a6 0x9c4545828502a2 0x1fd43c58a1b15aa) (w 0x248c45c89d10ffa 0x136c51783c71282 0x64c24b86db088a 0x249a26dc26f1376)))) (q (q (q (w 0x243c55e8ae30592 0x29bc52b81f49247 0xca448a862d131a 0x43c232805300c2) (w 0x1fd43c58a1b04ca 0x22540af89d10ffa 0x249c2c282c910ea 0x246c4878923078e)) (q (w 0x116c0cf826f09b6 0x1b1c371844508ee 0x64c39384970db6 0x40441e41939376) (w 0x7d60e18a6e833f 0x7ba137c2f305d9 0x249a176c1e712d6 0xcc46b443c78b4a))) (q (q (w 0x2b2c17f8c708663 0xb2e13982cb09b7 0x248e07d81011065 0x35606a80df0ec5) (w 0x19a20c9c29f0325 0x10a42d54669845e 0x28be0d58da492d7 0x361a0c9c2990325)) (q (w 0x295e64a86230c9e 0x2b566ad81b503d1 0x19f2571c4190b21 0xb0c4de4d69884e) (w 0x361e3a487411276 0x371631c86330e2d 0x29746e6c29f1275 0x26644658dc5137a))))) (q (q (q (q (w 0x27e439585410aa6 0x1ba4422884313c2 0x18e424b86db0d8e 0x64c6c989050c6a) (w 0x361e0c989211b0e 0x6dc0e285dd135d 0x373231bc6370c6a 0x210c527863716ee)) (q (w 0x125c36d86c70dd2 0x361c4e08d93120a 0x37160c9892104e6 0x24ec3a78d7f1379) (w 0x14dc6e289c117b6 0x35fe0c989211b0e 0x29143a782cd1379 0x9cc5bb828d1276))) (q (q (w 0x209c3fd8a349b8b 0x35fc2998dc50c6e 0x24846c989050db6 0x64e0c98d871382) (w 0x64a299c17d0fa1 0x20ec3cf41938532 0x1e2428388168c6f 0x20ee1398912902f)) (q (w 0x136e1398b9f09b5 0x244e08080fb1479 0x28565968a1515e5 0x64c6bfcd371249) (w 0x3446e2c4db1b0f 0x133631784cc9b9b 0x22fc3f98b491191 0x34442668191118e)))) (q (q (q (w 0x373e46788b71526 0x1f743ed8a151021 0x40407d81b7038a 0x2a4c41d84cd034e) (w 0x373455e8d111426 0x154c387830d1b9e 0x20ee222819301a2 0x136c6e6c0db1145)) (q (w 0x34441d891b118a 0x234241dc5530a82 0x23466e288b7059e 0x40407d80db001d) (w 0x3441398287034e 0x373e06d888e9b8b 0x20ec4688abd1b8a 0x271a41dc0d10aa6))) (q (q (w 0x26da468c2731b6e 0x26b44b887f31692 0x2b2c0de828d060e 0x234454984cd0322) (w 0x36de0c982731a22 0x361a6e2c04f0bdd 0x345c4d04dd19b6e 0x2b2c0de828d060e)) (q (w 0x24726e9c27309b6 0xe0c50a84cf1a92 0x18bc3764dd588ee 0x247c6ea89151baf) (w 0x116c14681b7038a 0x24a445b8309088a 0x33546e88193124a 0x246c2a188b70612)))))) (q (q (q (q (q (w 0x11dc6e88dd31252 0x84c5224cd58a6e 0x22c26e9c28d03ce 0x2e7c0978dd581b6) (w 0x2af429b80d104e6 0x20ee068883b19aa 0xb3c4e284451761 0xb2c4674cd58326)) (q (w 0x284c165c19319aa 0x3ec0074cd58326 0x361c69b8cd49bb3 0x2aac3508cac99ab) (w 0x36dc4d0816d09f2 0x6f414683071392 0x9cc22282cf1596 0x1b0406783249bb7))) (q (q (w 0xa340e28ddd8b6e 0x37544a28a45046e 0x376c5498b9f034e 0xc3406882731a22) (w 0x37460688dd09bb7 0x33aa6efcb49123d 0x375c23b845b099e 0x33546ed89251ba2)) (q (w 0x376c55e81931076 0x22e241dc83b19aa 0x231226dc4db0582 0x281c3f04cd59246) (w 0x40417f80fb051a 0x136c6e78dd184e6 0x154c5498b9f034e 0x1cba6edc27301a2)))) (q (q (q (w 0x274416f87fb10d2 0x25040de86f7051a 0x1b7c16782c11596 0x281c1464de184e6) (w 0x336428382df112e 0x378e13986f70e32 0x378c06d8be3112d 0x1fd43fd89e110d2)) (q (w 0x1b7c6ed8de113a2 0x18de0be863693a3 0x18dc3778dd7099d 0x2af4487847708b6) (w 0x27464e88ddb924a 0x4841608db31285 0x378e06d88969b67 0x378c0c5c18b1415))) (q (q (w 0x27446ed82731b66 0x233a41dc1931076 0xc1456549d19226 0x2be427d8c4c9bb7) (w 0x25644894af9888a 0xffc353820892b3 0x4ec5c586ff0e62 0x1e544eb8869061e)) (q (w 0x1fec0c882230f82 0x2a2c27b87fd0fea 0x27144248d65050e 0x233c2a982e5174a) (w 0x34444d4816112b2 0x22b436f895504e6 0x1bdc5b542098326 0x6f46d78d2c96d7))))) (q (q (q (q (w 0x27144898a8b0576 0x22b40c9844516d6 0xd46ac4b6b8326 0x1cc400a811107fe) (w 0x43c09c813b08ca 0x1e2c3ca8a1b10d2 0x13dc3fe87f50ff6 0xb944248d650a0a)) (q (w 0x5845b588cf0aa6 0x1b7c16588ad0412 0x64c4aa883b088a 0x3bc6da8a3c802b) (w 0x54468403581d2 0x64c4ac42098326 0x4c1b380008597 0x120438f811107b6))) (q (q (w 0x276c42e8125024e 0x1f9c521854d0f22 0x2c1457288490fe2 0x3212000c4450a0e) (w 0x27143608d9f09ce 0x16cc16588cf0002 0x116c0ca89b30b6e 0x26a44aa827308ee)) (q (w 0x270a000c1931a22 0x6844e28dd30a0e 0xa341838a451516 0x9cc2228001038a) (w 0x58418689450326 0x31ea000c193115a 0x290c29b8a4f10ba 0x141c58288490fce)))) (q (q (q (w 0x64c2228a8b138a 0x6f40e281951366 0x2d34184828d036e 0x11dc22d80c501f2) (w 0x40c988ad04e6 0x64c00a89c70412 0x9b408440019076 0x6f41468ddb046a)) (q (w 0x3a414282731596 0xa8c6eb89708027 0x82630d86ec802b 0x26b400a82cb936e) (w 0x28a46ee4015948a 0xbfa273c1bd038a 0x22a6c28b128e 0x5414640019a6e))) (q (q (w 0x9cc5cf8d11088a 0x34442738a930322 0x5654981a704e6 0x18bc4db82a312e1) (w 0x28ec4d681ef0c36 0x70c02082a7148a 0x2e7c0c88015046e 0x9cc2228d111526)) (q (w 0x31400180f8802b 0x23465458ac889cf 0x251e14682df15b5 0x136c6d985531bc1) (w 0x136c23b801289b7 0x2ddc4e340138002 0x282c38c81bd0dee 0x2c14521885d04e6)))))))) (q (q (q (q (q (q (q (w 0x22b416189c50a0e 0x136e2228193127e 0x24d450d84cd16d1 0x21246b284fb0fea) (w 0x1b7c6e888b90aa6 0x2a4c00a8b9f034e 0x225c13984451a22 0xd5c56e820c802b)) (q (w 0x18bc2668481126a 0x286c49789db1016 0x141c582879d0fce 0x2a2c49c89410dc2) (w 0x153414681bd038a 0x42407c8021005e 0x225c00a80c509ce 0x9cc222847708b6))) (q (q (w 0x9cc0c5401589b6 0x400980150317 0x13e442440019076 0x12640008d868027) (w 0x3e431188dc8003 0xb3c0de8d11018a 0x31466640159516 0x74431388dd03da)) (q (w 0x8360de81a91a22 0x34dc4e280151351 0x116c0c986cd0da2 0x136e1c083ae802b) (w 0x26a44b6820d1515 0x69432e420d938a 0x400a8d7e89cf 0x1cc6d640018326)))) (q (q (q (w 0x153633885ec802b 0x10ae21584371135 0x285221bc5691135 0x33a44d987f312a6) (w 0x1a52317c251088a 0x1c8c128865d8cee 0x15bc44d483b9516 0x11141358aba92a7)) (q (w 0x193c31185ce84d7 0x270e1de857e92b3 0x238a50eca1d1575 0x238e2e885cf005e) (w 0x32514c1591959 0x117a51dc5130a46 0x150c51449f793ee 0x2254164890e9453))) (q (q (w 0xd460d583509577 0x36da5b4cc2f0605 0x1d144e38035806a 0x141c4568637127e) (w 0x1f3a5b5c2730326 0x284c5048ba58aa6 0x1d1449f8637170e 0x28f2617c6cd133a)) (q (w 0x9cc01a4c4d8386 0x25b201ac193138e 0x21243ce853714be 0x14c58f81951366) (w 0x22b4509816115ca 0x271c6e3893f006a 0x11143668b6b185e 0xd61398193133a))))) (q (q (q (q (w 0x43c4d98d890f01 0x79c0f480530c2e 0x26cc2d8854c94bf 0x18bc1518a4103ca) (w 0x6440d489a9065e 0x2a2c6d781bd14be 0x7960c984450576 0x297c36881a91351)) (q (w 0xaec6d7844503ca 0x7960c98a8b037a 0x43c2d988db0f05 0x64402986431366) (w 0x7a40f785350ce2 0x25b4368862d131a 0x36bc0de81e5041a 0x284c0b082bb1516))) (q (q (w 0x64c4e282cf115a 0x64c4e282c3127e 0x226c214883a83cb 0x792151c5110a42) (w 0x34dc0c9899d006a 0x1f9c52782f8806b 0x126401a800083cb 0x24fc6e389c6806b)) (q (w 0x271a317c7510e86 0x18bc4e2874b1632 0xb0c49f483b8326 0x64c31789c51076) (w 0x600080351a6e 0x26cc2da861111c5 0x175201ac96d06be 0x226a308c651067e)))) (q (q (q (w 0x254a317c55d0ace 0xcbc4fb483b8aee 0xb1433a876a91b7 0x46bf49538f42) (w 0x28ec5d640018326 0x14845e949f78a26 0x100c1c04a418a22 0x252fc3b1076a)) (q (w 0x19e41bd4b6b8522 0x6ac1a385d4975b 0x10bc44d4c2f8c4e 0x1a845554c7b884a) (w 0x361e0278322990b 0x36f2668c44519a1 0x7146654d9f81f6 0x64c5b5893e9997))) (q (q (w 0x39428387ce9b5b 0x39636a87d1115a 0x3926d9c4291ae1 0x271c2ab88cf0aa6) (w 0x141c456817d0326 0x1d5446785530f9e 0x38436a8193138e 0x36d60308ae481cb)) (q (w 0x5fc45688890a0e 0x394511814f02fa 0x38436a8193088a 0x16243308b9881cb) (w 0x1bdc2a088e50e2a 0x320c4444b998e86 0x1e2c2ab814f02e6 0x111407084630fe2)))))) (q (q (q (q (q (w 0x1b54072899d09f2 0x162a641c1930002 0x5642418ae50712 0x202c64188cf0a86) (w 0x118c3f38a1b13b6 0x1114072899d09f2 0x407086d50326 0x205c0eb88ac81cb)) (q (w 0x1b5432189c70dee 0xac439a41d7888a 0x154c6b287fb10d2 0x22b40be81d7119e) (w 0x1e1c4e386f7102e 0x190c13286d5088a 0x1bd429b8d7c83af 0x22b428388171092))) (q (q (w 0x19b40ca8a2302fa 0x14d4330864303ae 0x38436a8445131a 0x1f0a0ebc62d04ca) (w 0x7c42c582170a6e 0x1a62158c0530162 0xac408743898862 0x5cc456888914d2)) (q (w 0x1e2c2ab814f02e2 0x2e644e387f10f22 0x286c4058a4310ba 0x38423187e713f2) (w 0x75c4ce84f9088a 0x18b413286d5138a 0xd5c0298c008563 0x5642418ae50b16)))) (q (q (q (w 0x202c15888cf0a86 0x118c3f38a1b13b6 0x75c4ce84d109f2 0x116c072896d0c5a) (w 0x271436a844508ee 0x40708dad0326 0x1f9a072cd370932 0x194c34c41d785de)) (q (w 0xbbe3218d468563 0x35622abc4290cf9 0x226a1b2c36706ca 0x2d4c4e3465b8cb6) (w 0x1ad44ac47358a82 0x157432d4959992a 0x80a32dc7250ace 0x14dc39a4a698a9a))) (q (q (w 0x2e666bb89c68e6b 0x36aa600c5370aa6 0x1abc2df8643062a 0xba43d481970502) (w 0xedc04b813b05ce 0x1843b1876112da 0x275c087805500b2 0x1e2c3ca876f0186)) (q (w 0x141427b87fd0fea 0x111436f87cf1aca 0x407089550daa 0x161444482c9115a) (w 0x233c6008b2f029e 0x3945b5893f14ba 0x1ac0f346af8326 0x9fc51e81b512da))))) (q (q (q (q (w 0x2e6c4d98b4d04f2 0xc54330867b037a 0xbdc39c82c70bc2 0x16e435789c70e02) (w 0x413d844508ee 0x2dac49f8b2f14ba 0xcea13fc0e50326 0x119402a805900c2)) (q (w 0x1e2c0618a1b021e 0x359428287fd0fea 0x1b5422286df0f9e 0x196c6bb405581c2) (w 0x26a402a89c70e02 0x22b44aa800104fe 0x53c2c288890592 0x29744678c01165e))) (q (q (w 0x64c0728b6b127e 0x165c3e78b988187 0x233c60080c309da 0x39436a8a5d165e) (w 0x2dac49f800101c2 0x30e0c9899d0326 0x9fe2a18735119d 0x65419dccbb0bc1)) (q (w 0x13ec3e78849138e 0x1b5413f82c9115a 0x24fc061827f81c2 0x394000819316d6) (w 0x3965218aa28187 0x1bbc22d858118c1 0x2ee2232c4770dda 0x10445b9465b8d0e)))) (q (q (q (w 0x33ca357c7010e72 0xb4415e8735948a 0x1dbe309891e85a3 0x243a551c5b91401) (w 0xa540574b99822e 0x1bbc63086ec9737 0x972630c47708b6 0xbd40b98317056e)) (q (w 0xc6e18d833084bb 0x11945cd882b1b31 0x34dc5cd43319a6e 0xcc45cccb9908cb) (w 0x134e37084d28663 0x2e6a641c66f0be1 0x19bc34b4cbb83a2 0x173c1638d1c99e7))) (q (q (w 0x16d4327860b0b9a 0x351e27d88ac9a3b 0x17426bbc2330be1 0xa321a3c347035e) (w 0x2ba6ccc26f04f2 0x28ac0f74dad852e 0x36f633d85ec9b6f 0x371e48e860511e1)) (q (w 0x2dec48082c31a39 0x37460e28a6e9a3b 0x2e1609380811709 0x255a6e9c26f0519) (w 0x33326ebc3310586 0x28ac6db8d5b1b32 0x375c484861d0402 0x26cc4b682c7056e))))))) (q (q (q (q (q (q (w 0xcc44ab4d998662 0x293621d8a4c92af 0x300402989f11569 0x6f40a78a0903de) (w 0x28ac2fa827f165e 0x26e46eb89090186 0x2af42f082b71b32 0xcc416189250592)) (q (w 0x375e02080769b33 0x376e2c281ef1ab6 0x28d256ac1bd15a9 0x7bc0a7805313e2) (w 0x193c348823f0b4a 0x2af40c985f515aa 0x1dc5268cd49bbb 0x7bc6ad80410166))) (q (q (w 0x193c34c81bd0b4a 0x37742a9854115aa 0x2bc51581930bea 0xb2415b82c70bc2) (w 0x2432059c2a10586 0x19d440147358e6a 0x28ac56a864f0d22 0x64c2fa85e10e6a)) (q (w 0xb0c15b82c70542 0x2672059cd990166 0x99413f81c51bb6 0x17d41c185f91366) (w 0x152061c9b90186 0x282445688891802 0x2cbc31b8585029e 0x2424061827f133a)))) (q (q (q (w 0xcc44aa892512ae 0x19c42f040558166 0x247c50082650d22 0x347414c85f50e1e) (w 0x64c30486030bfa 0x2cc1c180550187 0x32d44e340558586 0xe0c06180550662)) (q (w 0x320a02ac2c30166 0xa6449f40b386da 0x9fe32b8c788187 0x15419887c9127d) (w 0x80c1008dbc8e6b 0x255e2138cf29007 0x33a2600c6550d31 0x9446b18697073a))) (q (q (w 0x2a2c15d82cd0ce2 0x181447987350bea 0x17dc49c8603125e 0x154198893f0326) (w 0x1a441cc8d7698f3 0x173454586710d1e 0x17fc49789390b6a 0xe6632785f50c12)) (q (w 0x1a645ec83a31b71 0x17f4128892f0d22 0x16d449c8a8b0576 0x23cc0d48da50b9e) (w 0x31e449b864f0732 0x15449f81930bea 0x25b202ac7350662 0x1a42198c6130c2a))))) (q (q (q (q (w 0x109c5e943998466 0x184e33b868e8747 0x2d4a1ccc23f0731 0x58445147359076) (w 0x190c1ab88cc96a7 0x300c10148cd8832 0x31e63058cd297b3 0x320e21285690b4d)) (q (w 0xf9a3d2c9f90f49 0x13043d143e78056 0x334e25d8d748f47 0x2ca308c6210c21) (w 0xf5419c40b38c2a 0x1bf636f86fc8673 0x17a24d3c6d7134d 0xc7c54445e98d86))) (q (q (w 0x235624f88d49513 0x193266ac44b1a81 0x1d4461b464d8dc2 0x33ce3878d90986f) (w 0x1c7a2a2c6dd0a89 0x12541354d1d8d9e 0x349e3668d2684d7 0xda2573c6e115cd)) (q (w 0xb0c4e64369863a 0x2be62498af8939b 0x334240bc6cf102d 0xc741b24cd18926) (w 0x29365268c2a86cb 0xe2a430c74310c1 0x1b6c5b8438b8dc2 0x13be22584ee96e3)))) (q (q (q (w 0x28a231ec74d0c79 0x17e40ea4a29893e 0x266e370899a83ab 0x3312326c5f90c99) (w 0x124c2774c2b865e 0x254e164895289df 0x1525b3c32f16cd 0x14442d34cc58536)) (q (w 0x33140574d418abe 0x2b9e0db8ae69aeb 0x11dc6bbc4cf0ddd 0x1da63b488209b23) (w 0x366621386770d2d 0x35d26dcc29100a9 0x10da6bac4991a6e 0x12646dc44378abe))) (q (q (w 0x2d9a2afcd75124a 0x75e3c3844503ae 0x354c691840d1849 0x36e616788ac96cf) (w 0xe0c10686d115f2 0x154484855f0e1e 0x351c54a420d9aea 0x6a46888035059e)) (q (w 0x116c4b681d71352 0x271c3a58541088a 0x157c02a8d7502da 0x26746628909041a) (w 0x20ac01acd75138e 0x1e2c31d8a8a841b 0x157c222847f0ffa 0x35d43c3820d0c5a)))))) (q (q (q (q (q (w 0x2a560b08db88c77 0x94457ccd5b1225 0x18b4662ca8b037a 0x18ec2a988cf041a) (w 0x35d44e38055152a 0x3314467463b8abe 0x2dac2fa81d70aa6 0x35d44e380551372)) (q (w 0x25b401a882b0abe 0x25620ebcd750c76 0x26a410681a90546 0xd46ba855f03ae) (w 0xd458c855e806b 0xa6c48440358932 0x2674249805503af 0x137c39e420d98c2))) (q (q (w 0x360c348852d046a 0xb3c64a864f0c42 0xa8e3808a8b0cea 0x83669b882b0419) (w 0x83401a82cf1425 0x218c47c40358abe 0x22d430288c6841b 0x83430189008a5b)) (q (w 0x17fc4db420d90c6 0x19d4347455f921a 0x193c151843b1516 0x18ee1ba83228547) (w 0x9fe459827f1489 0x218e6d781fd1005 0x240648e85f7123d 0x1524acc5411961)))) (q (q (q (w 0xd601a8497053e 0x259a02ac1011009 0x268a4b3c6030bee 0x259e4b389650bfa) (w 0x19c46748d711ac5 0x1c1934a9583fe 0x200a5b5c00b001a 0x291414686bd04ee)) (q (w 0x237c1464803838a 0x9cc0d48a8b037a 0x23c4303891c91bf 0x33a614d80ae9963) (w 0x343e28a85251a1d 0x14dc2a085431589 0x245c5a3891a958b 0x1de63bc879a9a8f))) (q (q (w 0x1a5a6b8c1790f3d 0xb423a4d758ce2 0x36e61a78aef1b07 0x18542f083151ae9) (w 0x36f628e843b16fa 0x27d26edcb491ab9 0x148468a49f5843e 0x183c53d4ddd8a22)) (q (w 0x86c0da460f8b6a 0x226a6f0c1e91ab6 0x80a6f1c5150a4a 0x19844704235846a) (w 0x20242f889db13f2 0x150457a859106ae 0x379e69b893e9bcb 0x379c1488ddf1249))))) (q (q (q (q (w 0x226a6f3cddb0bae 0x37a635b8703177a 0x24946f5c291127d 0x2aa60e28aa89bdb) (w 0x9e450f88f50c75 0x31ea31dc6bd0d7e 0x1c447a83b508a2 0x2fb40f34c7b868a)) (q (w 0x187426a8471004a 0x9dc5158d5b1a5a 0xa3407d89130d7e 0x37be0e2810105ea) (w 0x19c6f8c5b51551 0x60c6db8ad500e6 0xb1c15b85e1062a 0x37bc0e28b2f0592))) (q (q (w 0x11dc01a820912fe 0x2b542f040678c2e 0x36f41328b67058e 0x25fc03386171b7b) (w 0x379c01a84770412 0xa7c3e440679bb6 0x16d40d58aee9bcf 0x37d66f380669be7)) (q (w 0x1aa439586611a69 0x27e44ed854112b2 0xc9c1918a1e92b3 0xbfc0d18d049a6b) (w 0x37de08080fb1a6a 0xd4a6fcc2170405 0x36f448b4dfb87ba 0x37f601a84770532)))) (q (q (q (w 0x2c3c2d28dcb14dd 0xa34027840a9b97 0x348c2738df304de 0x372a205c1c50b6a) (w 0x2c0c3744dcb838a 0x1e04421840b1b96 0x245c48d892912b2 0x185c6fe833b0532)) (q (w 0x376c01a81c51bea 0x19e03384a50db6 0x278e5c5855313c5 0x198416f83370be5) (w 0x11f447089d506ae 0xcde4ed89f908fe 0x270a2f9c0eb1079 0x129408e48e18772))) (q (q (w 0x2c0068320823b 0x37aa1a4c34f0692 0x7144ac49c38532 0x2e2e30b89d58dbe) (w 0xa646e5c2c91159 0x19e4e1806701b2 0x19c6edcdbb1249 0x154c63b891a9bd7)) (q (w 0x22da562c30d158a 0x20245714c7782b2 0x246c6f08b8b0d32 0x2cbc6de840b029e) (w 0x71430b8265158a 0x357401a891708ee 0x19c49284a51bd6 0x2b165cd8d370817))))))))) (q (q (q (q (q (q (q (q (w 0x377a533c6df14cd 0x102e562840b0bae 0x2e6a562c29912fd 0x2a1a033c0670412) (w 0xef42bc4ae38aee 0x14945e945798772 0x249419d8dba9717 0xcee20580671252)) (q (w 0xcea205c5151715 0xcee2eb80671bbe 0xae0158025016d 0x1eba05bc44b08fd) (w 0xc5432e47af86a6 0x24925c5c5e10e46 0x340c5ae4dbd9632 0x340e32783430c42))) (q (q (w 0x11b26f5c74b1251 0x1a526fac51508a2 0x19cc5438dfd880a 0x34a432b82131bc6) (w 0x270a6ffc701148a 0xc1c6ff4e01996a 0x31646e1873a9c07 0x2e342c54e058e02)) (q (w 0x2f9a5c6c4ed0e46 0x37f2703c6430652 0x291454387230426 0x2f0469586731a52) (w 0x27bc2374dfd8e02 0x27be381845109d6 0xbb44b680531651 0x60c5a680d9002a)))) (q (q (q (w 0x22b4467827b08ee 0x26cc2c08b2f037a 0xadc61c82c70bc2 0x233c16488ad02aa) (w 0x382613d8d5c9653 0x17d41238ae712d9 0x1a4420484271012 0x1c8c33b8b8b171a)) (q (w 0xadc61c85e11bc6 0x271c5948e088813 0x356c33f89f295cf 0x50c48982471a5a) (w 0x2cbc0de814f0812 0xadc61c85e105ea 0x127c4d98ae71c12 0x102670089c70a82))) (q (q (w 0x1c8c20189ef1135 0x1a4434b8d63161a 0x11dc2bd8e090c2e 0x30e416482c70b02) (w 0x15ee2f08671056e 0x38242c084771bdd 0xa6470084090af6 0x271c3a5893e8813)) (q (w 0x1d4c3a389428af7 0x3804204857b8af6 0x6f400a81828813 0x160416485e1165e) (w 0x160423b8e0909aa 0x6f43168af893df 0xadc2f08c391c12 0x11dc14c89ef09aa))))) (q (q (q (q (w 0x1aca204c4090b02 0x16dc16986b38552 0x14542288d0913ea 0xb443ff8dfd13df) (w 0x9fc62c827b08ee 0x35e24f9c5811b5a 0x31644f981331b86 0x27ce204857b0ea6)) (q (w 0x27d42db86b30405 0x34ac28a84511a12 0x11dc16887ff1bfe 0x380c45946b384f6) (w 0x2dca359c5810d66 0x1cd2573c7011a52 0x27cc359873598b2 0x31d2204c4090af6))) (q (q (w 0x1ace3a38409196a 0x1acc4878b190af5 0x25b2359c7530812 0x36f24f9c88900c2) (w 0x27a57cc6b30812 0xb0c2bd409f808a 0x1024359892515f2 0x22cc4f78d2a8813)) (q (w 0x343c1478bc08d67 0x1ffc3598d290a2a 0x31642c0847705a2 0xaa4360428f8e02) (w 0xa3e69b828e8553 0x195e32b82130d29 0xa9c32b82d105a5 0x19cc54384050d5e)))) (q (q (q (w 0xa3e2048cb5051e 0x2bac33a82bd0d65 0x2a1c202865685a3 0x34a428a8bd30ce6) (w 0x316438087ff05a6 0xb4418382bd054e 0x160423b8cb5051e 0xb4617e8cb2851f)) (q (w 0x2c10183250551 0x15bc2db800d000e 0x1c045b988b316de 0x34244fa8d29186a) (w 0x195e61a8c590e02 0x2b8a357cd4d1c09 0x34dc35746b38ce6 0x14543598bd30612))) (q (q (w 0x102462c82d10cae 0x6dc3dc428f851e 0x4546ac42d1851a 0x43c09c80c10312) (w 0xcb4199878b0f2a 0x1ff40dc87290cc6 0x2c6c3dc838b13be 0xf5c2d985fb00c6)) (q (w 0x2d2453e8ddf122a 0x102424f803502b2 0x24a42a089111242 0x27745e84189851e) (w 0xf5c2fd88750842 0x29f46ef825d122a 0x15040c488b71692 0x2e6c478891d1252)))))) (q (q (q (q (q (w 0xa3c204849f164a 0x2e6c6f5890e8313 0x102469b828f0312 0x295c38183488313) (w 0xb0c08b428f992a 0x2c64486829b022f 0x45a32bc4090312 0x62420486570e96)) (q (w 0x19720c4c4091a6e 0x102615b85e11872 0x62447f82a11339 0x27405c46579056) (w 0x10dc0c0825700d2 0x147423683e7177a 0x131c5be87770876 0xa6448d409d8a3a))) (q (q (w 0x197617e8b6e87cf 0x2674161818907cd 0xa7c49a46af8312 0x624357899d0d67) (w 0x145429287728d5f 0x33f410148b3851e 0x1ad438284e71b5e 0xbb2273c6230c9e)) (q (w 0x6f43168b4d1bae 0x99452e858515aa 0x27762f082ed83f2 0xb0c32b86af08ee) (w 0x140768cc093df 0x114467380058236 0x295c14f8bc094af 0x7fc1678c591706)))) (q (q (q (w 0x29766e0851d1516 0x29744c686751b81 0x29766f38a8b04a2 0x3b4142826d0fc1) (w 0x307c0de835308e6 0x2a2c12883bd08a2 0x2e5c34a426d8a3a 0x195421a8c3b15c7)) (q (w 0x2a2c128826d1782 0x602136c51d0f92 0x8fc5e08d41002a 0x2df4316898d18da) (w 0x94413684c70876 0x1d243e482cf1516 0xdfa52ec51d14ba 0x90404fc417013e))) (q (q (w 0x2e0c39e896b0302 0x10a41e083b90ace 0x2bae1668a8b0cee 0x19dc34b86171b82) (w 0x10a423b8a8b04a2 0x2be628e8de7059e 0x94413382bd0301 0x1ddc6418411131a)) (q (w 0x2be4208c4c716fa 0x23d43d74af98a3a 0x4446ac47af8a3a 0xccc1968039022a) (w 0x1ca42de813b0272 0x1ee41c5879513ae 0x2c6c0a887fd0fea 0xcb61af85b30aa6))))) (q (q (q (q (w 0xdfc0df82ff048d 0x22e42b480a7082e 0x190c30b8939065a 0x94433b86950d2e) (w 0xb3c1668a8b112e 0x24bc25086030f92 0x24ec21483ef08ee 0x1d2449b86c51256)) (q (w 0x29742088a5d15f2 0x1a2c2d5432d8a3a 0xaac169812b1bc2 0xb4c1678a5685a7) (w 0x19d4185873d0476 0x339c57382ab04a2 0x27d444d84510aba 0xb4e28e8c591a1a))) (q (q (w 0x1e6c0308bbf021d 0xe464781bb1112 0x1e2c3ca813b0126 0x26cc58d87b90ffa) (w 0x5844aa81d10c2e 0xe2a049c2e5115a 0x16cc2fc830b86be 0x1a5c33086711366)) (q (w 0x21042cd85990126 0x26a4467857f077a 0x4744e3896d127e 0x88c167847705a6) (w 0x37b41668a8b04a2 0x195c35789ef065a 0x16cc18545998a6e 0x17d430b86611366)))) (q (q (q (w 0x195421a8c6d0d2a 0x14dc2cc84370617 0x94408e896d1352 0x27bc1968ded1516) (w 0x13aa2ccc6570d5e 0x226c3818451000a 0x26a446785530616 0x7fc167811d12da)) (q (w 0x1628e8a8b04a2 0x4fc0a081bd048d 0x16ac3458cc4827f 0x4fe5458251027e) (w 0x1c9409f867f1989 0x1474381845109d6 0xfb46b6808e827f 0x209c55b83930652))) (q (q (w 0x16cc1af84d300c2 0x19840ba89b31112 0x16ac2fa86170d6e 0x10d463687250d2a) (w 0x1409f889b0caa 0xb3454582510b32 0x271c08e8ded059e 0x26a428e896d05a6)) (q (w 0x27bc32b86af065a 0x99c0398c06800b 0x1ffc07b81810012 0x28f2047c12d0876) (w 0x23c54580ed013a 0x1144237812d0122 0x1c9432a889b086e 0x1ddc6f48c7b14ca))))))) (q (q (q (q (q (q (w 0x131c21d8b7d0c5a 0x27bc196851d000a 0x37b2002c6570d5e 0x195c35789ef065a) (w 0x26c3bc8d20811f 0x2094056813b0072 0x1ff43fc81810f2a 0xb9458d80930f72)) (q (w 0x74429b8569119e 0x58421483ef0772 0x6542fa893f115a 0x185c4d9835f0b66) (w 0xee4052809e8123 0x13c1bf40938782 0x24c0c080a7082e 0x2bac4e3809112d6))) (q (q (w 0x19dc08e86970c2e 0xb34545822304a2 0x11dc4b6808f059e 0x195c19689a90a3a) (w 0x1abc002842913de 0x195c4f780050822 0xa3a002c6af0a3a 0x14047cc9509ce)) (q (w 0x1632b86af0a3a 0x3da048c4250b4d 0x10bc2d34093818a 0x6f42f0409d898e) (w 0x34dc14d88fe813f 0x45c14a891a827f 0x6240028d3711fe 0x2d1c0c48005027e)))) (q (q (q (w 0x32d44c14005800a 0x1d4c3a38931027f 0x25fa0a0c035000a 0x144ba81411b22) (w 0x5d64158141806a 0x3454522855d1471 0x1c043928655043e 0xd40c4cbfd1bba)) (q (w 0xb0c48b42d3800a 0x1d24185c9310532 0x14169832d9306 0xd4002897f006a) (w 0x34dc0ba41418282 0x1d1c09f41418282 0x4fe01a800512ea 0x50409f8cdf12fd))) (q (q (w 0x1bb209fc005006a 0x1d4c4bf8175967a 0x5041c1813f1262 0x4fe002803512ea) (w 0x62409f42d39056 0x141968005006a 0xa6448b4189806a 0x624266897e865b)) (q (w 0x4fc0a08005006a 0x13fc2c9400585a6 0x53c2d2413f883e 0x6260b1888e8283) (w 0x80a169c61512ad 0xc7c23d425784ae 0x9c455d431d863a 0x1046334872a863f))))) (q (q (q (q (w 0x292c374869f08fd 0x10be404880d13b6 0x149441686c917a5 0x101c14784ed0a2a) (w 0x99466e86910832 0x26ba147c64f0c46 0x304a21bc6350c9a 0x1934579877b045a)) (q (w 0x299456a4437886e 0xa3c132862d0bc2 0x189c1a183ae899b 0xb346d88a8a89cf) (w 0x11e42ed44ff84e6 0x133448a44798d5a 0x203c2c884191956 0x2c0c37488431096))) (q (q (w 0x127436d8005051e 0xa3e14c890f1376 0x1419d8299123d 0x3672147c29f051e) (w 0x150429b870f0532 0x342c2ef428f851e 0xa7c147447988f2 0xa3c27f89ba851f)) (q (w 0x14c06b810e899b 0x18b423e81ef06ca 0x24bc226878b13b6 0x21445b8884d1086) (w 0x35e24e86db0dd2 0x1b1449b81a91859 0x2a2c6d781bd01ae 0x2e9c16180050576)))) (q (q (q (w 0xb3c1618943112e 0x12741e789bb051e 0x1b6c002842f000a 0x24ea06bc4cd093a) (w 0xa7c14780d70586 0x404076880481af 0x13fc68b8c1f139a 0x35c217c541053e)) (q (w 0x35e23b89bb051e 0x24e202ac0fb00a9 0x2ebc39744cd8586 0x210c374869d0d3e) (w 0xa344a182df066e 0x13fc26681c50586 0x35c24e86db000a 0xa7c14782731376))) (q (q (w 0xa3c4dd8477085e 0x35c0a08de681af 0x35c0b6816304e2 0x5061cc8a6e81af) (w 0x9c61f083dd0b99 0xa3e4ed89f914cd 0xe6649c85f7126d 0xf7649c85fd125d)) (q (w 0xe6416182991201 0xc9c2e6442f81ae 0x341a480070016 0x1a444208bf1080e) (w 0x1336327826519ba 0x17d437184d507ba 0x9bc04f828c8a2b 0x237c2e686bd0f92)))))) (q (q (q (q (q (w 0x193c28a834318a2 0x26ec2c08477085e 0x35d204fc0d70bea 0x1064217ca8b04a2) (w 0x225c4a181631bca 0x1419d82cf0586 0x71406b85f5093a 0xa7c4dd809f04fe)) (q (w 0x247c2fe8914813f 0x9fe0de81e881af 0x46219dc0050675 0x1141d5411988a2) (w 0xc4c6384045876a 0xf9a28ac6bf0bc2 0xf9e04f89350586 0x178423b82c305d9))) (q (q (w 0x91a176c3e71376 0x9b445c80a7060a 0x94427f89431636 0x19840db87c91516) (w 0x26ec497864d15e6 0x210c52789db07ce 0x1b1425283990dd2 0x1436d82ed126e)) (q (w 0x1a647038d18814f 0x243c5458251131a 0x18b4263843b0532 0x1ba442289d7014e) (w 0xbb449b83990d8a 0x1b6c002847707ce 0x1a053c4a51376 0x3042136c4270862)))) (q (q (q (w 0xa7c05342ed80ba 0x13fe1b3847c814f 0x36322b4c44d08fd 0x23a2ccc35f0246) (w 0x33d4459408f8a3a 0x188c327826519ba 0x23c14f809f126a 0x247a04fc9bb014e)) (q (w 0x29e04f82990586 0x27c053829f1271 0x29e14f83e6813f 0xcec04f43e79056) (w 0x187421d842e8b7b 0x10bc2148a948bb7 0x11dc16686171516 0xf9c2de80a7013e))) (q (q (w 0x195e0e28b34885f 0x16f41f385db085d 0x34a04fc0a7013e 0xccc08788d5174e) (w 0x277c3c588090372 0x120c3fe89db0f72 0x9746b888b7112a 0x107c210887504d2)) (q (w 0x24a42a08a850836 0x18c2d2814f196a 0x243c1eb8601093e 0x246c4908911122a) (w 0x2bc5cd891f123a 0x29e67480050e1e 0x34e4ed8a4f0b31 0x24fa053c82b014d))))) (q (q (q (q (w 0x27c48482c30536 0x45a1f3c0a70373 0x29e05383e719d2 0x29c5a481b90676) (w 0x1f402d801c814f 0x760cc833301c6 0x300c2f581fd0405 0x1ce435a87070e12)) (q (w 0x16e17b866d193a 0x1f543de82991241 0x12e44bd8969020e 0x3fc69c89b90962) (w 0x3d45c9407d9316 0x45e0c5893a81c7 0x6e6150829f120a 0x2f9a0fec2991242))) (q (q (w 0x2c644de4333947e 0x179c4d243e789f2 0x4bc5cf80d1164a 0x279442c85371442) (w 0x18cc3668751179e 0xf9e1f382730c72 0xf9c49d848707f9 0x25a44bd8b19137a)) (q (w 0x56437784c5097e 0x248413981051196 0x26e4593899908ca 0x1f44e0898b03fa) (w 0x113c25d848e80fb 0x22140bc88a887cf 0x2adc5218bef157e 0x1b441978bf9103a)))) (q (q (q (w 0x26944b485f512f6 0x337c37685a516ca 0x26643a5893b164a 0x2c9c4cc43fd964e) (w 0xff61fe89bd0e86 0x24ec14c82c31241 0x26e43a08749137a 0x18b441543fd87fa)) (q (w 0x13161978bf8885f 0x1f522ccc66f1045 0x24822dec0ff020e 0xa6414f882b022e) (w 0x45e4c58b271372 0x2f342a487a510a5 0x176e08282c31196 0x24ec14d8d371209))) (q (q (w 0x6e44dc85db0cd3 0x23745c045db9316 0x16f424485ef034e 0x16f66a8861b038a) (w 0xb0c4548c631379 0x41446581590582 0x16f4482829b1276 0x26bc0ef8969096a)) (q (w 0x6e44dc85db0dba 0x27ec38d41df9316 0x26f42a4850118a6 0xb0416188cb1152) (w 0x18d431c8633020a 0x26e40ef869b0cd2 0x262c1fe898b0372 0x2e6c49041b99332)))))))) (q (q (q (q (q (q (w 0x6e40fe89b91a6e 0x34c203ec07d022e 0x6f43d0411782c6 0x20e1ed80828373) (w 0xfd41f986ad08f5 0xaac095811a83bf 0x21020fec13d019a 0xff64bf83db8876)) (q (w 0xd44c7813d19c9 0x14442d485a707fa 0x16f634586f287fb 0x176e38185110e4a) (w 0xff628885a707fa 0x27c30dc29f1261 0xa7c4994639806a 0x144409e85a88cd3))) (q (q (w 0x4f46728668827b 0x16a40bb83fd0c72 0x4ac672413d8a22 0x19a2095c5110b52) (w 0x16a40c0812b006a 0x14442d3843f027a 0x16a40fe8ce48257 0xa6448c41fd8a22)) (q (w 0xd409582c303fa 0x7f42ed898e8257 0x4ac01a85110b4e 0xf6c14f830a8257) (w 0x24c404f893283fb 0x14440fe85a68617 0xaac09441fd8256 0x1c0c228859509d6)))) (q (q (q (w 0x16f42d341298a22 0x7f4094897f0e4a 0x4f428885a90e06 0x171c48e41298256) (w 0x32544b3412b8f66 0x7f66ad882a827b 0xf6e0b4815710e1 0x339406682ab0235)) (q (w 0x2462066c1050592 0x263a155c917006a 0x17240da43fd8532 0x375c275c1ef03ce) (w 0x17840de8b4d0e4a 0x144416182c7062a 0x5fc0bb80cd0e06 0x1ac08445bd9056))) (q (q (w 0xa345a6827909d6 0xc4c18a85e1037a 0x16f41618725058e 0x33438185111056) (w 0x15746be40cd82ee 0x33606685a489d7 0x245c6a3809f1249 0x171e16189dc8b7b)) (q (w 0x20aa047c08f1055 0x23c23b85c78b8e 0x20ac69b8ac48b93 0x17242c082c30b7a) (w 0x17261b5848e8b7b 0x12ec66980f70b29 0x158404845db889e 0x23e04785c68123))))) (q (q (q (q (w 0xb0c31b80ff0bb5 0x25fa047c82b011e 0x25cc1618b27065a 0x25b2047c5bd011e) (w 0x2f4a196c4b11abe 0x91a2dec89b0532 0xc8c003840f081a 0x14842cb85a1091e)) (q (w 0x100c1f080068b8f 0xcb21f0c48f0b4e 0xa6443a432d88b6 0x18414c89148bb7) (w 0x1a2edc9f30bb6 0xf861f085610caa 0xf841df83bb0b79 0x28f21f0c5c7164e))) (q (q (w 0x17d450f8d5b027a 0x356c03b81ee827b 0x190c551812a8b7b 0x2f9a095c2990d8e) (w 0x188c4d44639865e 0x1b5447689b30c72 0x16f4095892512da 0x43c3c18a1b13ae)) (q (w 0x1304244813d0bb6 0x30ec32183e10922 0xa3435c86bd0b8e 0xc542f08515037a) (w 0x2af407f81070626 0x2cbc2c2814f0586 0x23c066870f0c6e 0x103434a40cd964e)))) (q (q (q (w 0x4f61fe89188257 0x23c01a8d370586 0x1722066c82b019a 0xc921f0c5610982) (w 0xf8408380ff188e 0xff6260842506d6 0x145660280351a29 0x30f22c2c43517a5)) (q (w 0x156c09445c78ac2 0x1b1c36489168253 0x143a189c48b93 0x1c6c34e871e8bb7) (w 0x46628b81188cff 0x19e633c83770bd5 0x1abe08380ff0641 0x1afe21e8261017d))) (q (q (w 0x2dca364c4b71675 0x1446b9471b8ac6 0x2e045774051978a 0x92c211471f835e) (w 0x14ee079853a8497 0x1cae1918325091d 0x3a3a5c4ad1941 0x13e428087df17ea)) (q (w 0x64c49947a589da 0xc5c13b8c38904f 0x34dc4154871962a 0x22a60628108910b) (w 0x11dc1c185811aed 0x22cc06589749167 0x22cc69b88fa9167 0xd404f89749167)))))) (q (q (q (q (q (w 0x23763158a469197 0x24544788cb10621 0x2f4a188c9170f66 0xaaa46fc5710ada) (w 0x31e247dc919013e 0x158c54349058c9e 0xfd41ad838e92af 0x25ae1fc8a3087eb)) (q (w 0x118a4bdc40306f9 0x143c2d4498b98fa 0x1b1c4c549998ab6 0x14ee28f853a9317) (w 0xdf420682f70e79 0x12fc23849af8ac6 0x273605087a0937b 0x277616182b30e19))) (q (q (w 0x13b42808c3f08e5 0x27be13986c093bf 0x17aa4fac55b0b05 0x1ad4383870910c6) (w 0x218e5bf866d0c2e 0x1a8635086a90901 0x27ee01a86cd1389 0x236a50fc1c303cd)) (q (w 0x236e35486a70d3a 0x28c6139804d16ed 0xa0435586b1158d 0x117a355c6cd0eba) (w 0x1b4450d89d712fa 0x15c37080d28ebb 0x1de404d40d380ba 0x26e02b80610376)))) (q (q (q (w 0xbb40dd80c11b15 0x1e2c56c8039021e 0x1e5409d83ff0136 0x1ff43fc82df045a) (w 0x120c16887b90716 0x1544698d1702b2 0x16cc2fc835f04e6 0x26b449481d112b6)) (q (w 0x268426589710922 0x260c25f89930992 0x6a40d38ceb0596 0x271a01cc9c71252) (w 0x138c4ee409b9692 0xa6c6b686c11286 0x26b42db8a150886 0x1541468b93036e))) (q (q (w 0x1f1202ac9b705fe 0x154060cb4d164a 0x132c4b886ed0b96 0x2d9437789930922) (w 0x85c14282830136 0x164a02ac90d138e 0x166204dc41f09fa 0xe402a41bb86ee)) (q (w 0x360a01cc9831252 0xd0c5a240558062 0x94e12987a08507 0xed2141c28316b9) (w 0x106c57a42cb84da 0x11944e343ff8a7e 0xc401689bc8b33 0x166401c45cb889e))))) (q (q (q (q (w 0x149c28b80068073 0x1b061bb8b5a8b33 0x20b23bcc51b18b9 0x62c494497d8e9a) (w 0xe41508299121a 0x26f62298c4a921b 0xe601c890d1b81 0x59436185011911)) (q (w 0xd446c7490d8e9a 0x9940f44351920a 0x260c53e8970920b 0x12dc4e349dd896a) (w 0x11ba4eec4ab13ba 0x3b42374a158a2e 0x3241914a3988a6 0x23d404940c9805a))) (q (q (w 0x143c25d846f147f 0x19641c44a4788aa 0x1944311869894af 0xee41e0853094bb) (w 0x1d0c2a08c1494cb 0x2a562558bca94cf 0x2a8e5ff836b000d 0x137c20283df17a5)) (q (w 0x2b162878bd29577 0x80a122c2450155 0xa6c4874ac78486 0x32d4573cd3711e2) (w 0x32d44934aeb924e 0x2ca6407881c95f3 0x249c22d8cf10555 0x29f448a4b35922a)))) (q (q (q (w 0x29a59acb35122e 0x2cd41c18b251a6e 0xaae49384770556 0x300259dc42d17a5) (w 0xccc05a4b3d8872 0x28043d986d10bf2 0xe0c49386430c9e 0x40c07e872a8667)) (q (w 0x2d41948cf29403 0x2f525adc4fb157e 0x74c43a8b9d04d2 0x16cc4488bef0832) (w 0x24743d983110da2 0x206c14d8b25121e 0x1f9c3f68a4f15b2 0x1b7422d84b50706))) (w 0x23c43008aeb1252 0xe9cb351a6e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(2,16979599447),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,2535593389368158013299577647177748),(10,110512261349521),(14,126034243265919892595023877),(15,792726454290980997),(21,7674732831760427630725),(26,16979255381),(28,139649050722388),(34,8560262142083443753095),(36,113260906135695),(37,1035941177416278159),(40,140203236565127),(42,990910679572848773),(45,140203303690433),(50,178283314408939000453610389508),(51,9335092931775592849461),(62,876630),(65,9887945740058032709636),(71,139103321989204),(72,8302025743849005637833),(73,98966516703364),(74,571691990604895075436296667886447623307281),(77,871548477895258297637496496160),(78,8302034753247149400265),(79,139102516093015),(83,9335079439123485098071),(87,1376296),(89,127007486189734),(90,12544240884268099248157),(91,12618104422856517156951),(96,75263528292723614178066580),(97,136352327270453),(99,896324638145159302),(100,896314743211597958),(101,1843241),(102,16980385985),(105,8376892688969767052955846304923657),(106,1842018981268070406),(107,8486403092796035375156),(113,1031441424804364421),(114,129660873218382780596396061),(133,1148539963723473053),(134,1071984270167023791),(139,316950433490448332410413842461),(140,1148538315798208669),(142,136352864346199),(143,544759509646406076895413289100),(145,1540287703248609299),(148,1139534415481471191),(149,1062963875161890992),(151,140202632167596),(152,8228238736214193242252),(158,136353804615766),(159,871548476862200091065532547101),(160,71335183551842962258600072),(164,2596440612436604691931938643697696),(165,14966702223),(186,136903425425480),(196,711654509541335070),(197,12953493673),(198,871548477969045276132095819807),(199,1031442526463664276),(201,66527433515093),(202,136354877857879),(205,959366238378991749),(206,10773348923201055662084),(207,810735353900073012),(220,106114214846621),(221,1044962122512654543),(227,8560329705974398263431),(233,6916918240318048477575554351669300),(234,59489605696771159777096836939048624165),(235,136350717116481),(236,8523409190730717003911),(237,27808540860936797768810504),(238,7859218307238809895077),(239,59489889687644719326815724927789424710),(242,103065280049201673126322246),(250,905329639316062343),(251,1769972931565568044),(254,1044958820420599941),(256,1040433780048076967),(257,12483674284),(259,136903627808969),(260,16711999657),(262,1026930677478531177),(274,10551960975468025610271),(275,140203236507838),(276,115457138711704186634248239),(277,108203214755541699262930991),(280,124825649438156246720233486),(282,105015844151468),(283,12752167047),(290,1076473571243581574),(293,17614096561584327188257083269163917359),(294,144294679032498808326202026140991415001134),(297,106114751635601),(299,102266461061265),(302,139101174227089),(309,3800484193329906098249),(310,119860794826885),(311,12953575596),(312,1044961022799651021),(318,8458066897759923964227587458506773),(319,1044931882318635172),(321,4706086069875033720009534223843460),(324,103372566222737596700352597),(327,124826313813702167562477630),(329,1008911877768216629),(337,77078356097894928780697781),(340,137454121795771),(341,1121495271583965236),(343,140202632241307),(344,1044961021591421101),(346,1144006670839177256),(350,16979968157),(357,70125741290952663082532997),(360,470471015927901549889426481225),(361,127007486189744),(363,138551351476380),(364,4523514670462009017169062422265996),(366,972895731307806868),(368,14905541226988472623148),(369,106114684551327),(374,99135754586078869688205317),(375,127555160875089),(376,140200686117036),(380,108203214782563847118823494),(383,12819202207),(385,1148539962448511135),(389,9335016377178527531072),(396,80273342496835),(397,262470492295739760873408970758),(398,12618104422856315822147),(399,139092516306972),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(406,136352864346197),(408,128108607766600),(409,4807376771960089479085050684669981),(410,123708011618463),(411,8377207144781434183289228743082071),(412,3431418694817707868166),(413,139103724535895),(419,8560320698774204096645),(420,1031444175731146949),(424,626468995025186885150669602985),(425,1026932878649892996),(426,586853704731496090487578239174),(432,8052963399303364421297108674953220),(434,262474421489161483201370275844),(436,262474119257666047147497807878),(445,963883583378350214),(446,1035941177416278150),(447,1035945575462789254),(448,1035945575865442438),(452,1062977069167222960),(453,272378244514564324466952429638),(460,8486529200182671515712),(461,8707894637619850805385),(464,1071986468787191953),(465,8043721780623161327668),(475,15053020595190753755202),(477,112709740839044),(479,113809252466820),(481,9408974512256620175567),(482,120406322233476),(483,869293694867439668),(484,14093884498192089227295),(486,2576158208575276859684587399536660),(487,106390194929471083827011616),(491,8486403092793753395252),(492,85837127740363340568043540),(493,86871082803233),(494,8486403099393105141824),(496,1013428127752904905),(499,1013431976379195590),(506,59489605733910268203474826212166672452),(510,1044958823038181577),(511,316941969755201818707733561376),(512,130568047225458517709733902),(516,1139540462057152705),(517,9335047913926496256052),(520,63478060477595707395899101495392059455),(521,1031445275377049801),(529,262470492148165809933201719312),(533,9150598490336890331256),(535,15638208713),(537,7969916788280344584325),(539,487322567291501352247799435107966036549698),(547,102762974726249779869425732),(556,981902380739747986),(558,990910129817288852),(560,12544200349672429617172),(562,2039861),(563,314474552969101674194794111049),(564,124825649627337670391423046),(572,4081523676618269334249033518881381549005717574),(574,1540282755513507910),(577,1540284404713701407),(581,12544348986602209058845),(610,107598678072269438676803657),(614,626467786025521747980988194985),(617,108202919607636519910301769),(621,4706088545150464936051577227116678),(627,69218862422772157221511304),(629,1148555359034237121),(631,316947712484904400320446332948),(639,12618036868861905264647),(645,2150173130585465956269840052797468),(646,990910129817329812),(650,9335034403677772824780),(662,8412471989218493407262),(663,1135030266232471708),(665,15101075613),(666,1062977070509400240),(669,1013428127954018461),(674,115457138711704185628008527),(678,1044962122311000230),(679,34894779011852227190011069044398328064087014342687),(683,9372022476214332170414),(684,2555846082063747991168796903096350),(687,9371981909726180876393),(692,12618104422856315822099),(697,1040449725315408017),(700,1008928926440464542),(701,1144050657679908961),(702,11275280449),(705,999917878962176135),(706,8302016732800855998516),(707,12544348975606958465053),(711,115154907121677145612091424),(714,9335065929974743187604),(716,995412629462950021),(722,16980123808),(731,15436906723),(733,810729855536627764),(734,70125077028004430244610182),(737,1031423832416821381),(739,8302007728900203085969),(740,116560313131125),(741,1121514519010779269),(745,1130533264211607716),(749,9150166094738910617687),(752,16980123822),(753,108205022599515166208704582),(754,136904768757975),(755,102762421346446116274118676),(756,14020097521899533074524),(761,64381941429492603098791988),(774,10810269458237556883522),(775,1040457422299799716),(776,125907840344228),(777,1062977069368598703),(780,316950433342788808128879845408),(781,116561118437460),(791,9408956494009484279928),(792,9150634525732254580777),(795,123708011520157),(796,881448370804924730888380129353),(797,574474001812039479451226366121),(798,37783396506503287298236489),(799,33551602663459632861003820),(800,38388007003775089955758153),(805,269902968788186869195566759980),(806,13208364209366677250121),(811,127006345175209),(813,140203370487985),(814,140201625657503),(815,1135037413527748780),(818,314470321470415540720478142508),(820,117660630065238),(821,1648386740299874350),(828,9408884439714182652111),(830,1144045712428351662),(831,1711438235534458972),(848,1540298698432110662),(850,1540282755513507891),(853,316950432383517580598452715540),(855,14430019716),(857,123158188204128),(863,7416370328337436999816),(864,8523409190731657134287),(868,136353669718105),(885,136904768676053),(893,14020102025498824769595),(894,14093889002892771942487),(895,115457138711701986000461855),(901,1017933926738911410),(902,1144052860663316666),(909,1148557008301646014),(911,8560320691626036068485),(912,1031448024021803144),(917,8191327264453851922564),(920,14093889002892771967038),(921,140202632290476),(922,9408979024651333394552),(933,812125239614630480494455209992),(938,123708011520159),(939,1751936540138848260),(940,871548477747684348346891501597),(941,1787965337157812228),(942,8458022326779689468425633375223844),(943,1751958533056086060),(944,1823994134176776196),(945,1842008532686258180),(946,9924825742699498405954),(947,14352044320389790793794),(948,13245176624473392578580),(949,9298230997419579277484),(950,99135643847059385736527913),(951,1121524412400320564),(952,38388006895679902000398401),(953,1008926177124515936),(954,1013431976379097248),(955,1013431976714739913),(956,1013428677710028960),(957,14499618272979467206722),(958,3252501),(959,8265145769249180598430),(962,38388007003775639510253630),(963,139654620700759),(964,102763306749625409194074141),(965,3547417),(966,3416349),(967,138550546129052),(968,3547421),(969,1040457422433755271),(970,3547423),(972,3252517),(974,35062649212482430412857364),(975,106114684551325),(976,12953436317),(977,1040455223679312073),(978,4361203391989789400602839052197981),(979,14942340130748496445506),(980,1819512527466643500),(981,954875284611965077),(982,129661352860747545828704270),(983,626466576952128180762808254664),(984,3416373),(985,8412616116498780954676),(986,940873120095352198416701169733),(987,62871263824369476659413128),(988,31133566520766339901628454),(990,968391031363379333),(992,3547457),(993,17114579116),(994,8412530547011919970436),(995,8781442908838572581009),(996,105565196853312),(999,314471832295657679477908611092),(1000,12953321629),(1001,257518127491198472072242298888),(1002,80273342496875),(1003,756685010740740136),(1004,14610298737421724516418),(1005,1026900988382969956),(1006,900800198816596040),(1007,954843394345042004),(1008,864771401797632064),(1009,1134987379439861884),(1010,1040453574143418569),(1012,140204712665248),(1013,140203706007731),(1015,6641476438213530296372),(1017,3800484190580992712740),(1019,3449175),(1021,3514711),(1023,105565197295772),(1024,8560194582591139094664),(1025,1148545463831855273),(1026,1143994578694602878),(1027,963850593599782998),(1031,3514721),(1032,1035908187637710950),(1035,309521886043736398337828888605),(1036,3449189),(1037,3481957),(1039,309521885896220999690804895785),(1041,1071984270167023814),(1042,3481959),(1043,7896071221203576725568),(1044,1013427027637182621),(1045,1843368),(1046,21270102396309607776060446783033704480),(1049,1008886589873487968),(1052,972894623742074901),(1053,9408956492908697215096),(1054,810728206269186100),(1055,657604719426961424),(1056,1139531116745236680),(1059,2596457951153937301134535169900632),(1060,292188911588520834529724375060),(1063,314473646569853334957396074527),(1064,38690090862208159234842697),(1066,38388006850631808615448607),(1067,9335065928324669931654),(1072,2576175540340953888138649257287712),(1073,140203236507817),(1078,1148541612990996637),(1079,702640711069343772),(1080,8486371573099759206560),(1081,1126026915805282482),(1084,13208413748962578186278),(1090,2040033),(1091,59156568563266547544185103954687098884),(1094,4665511347147453021144332090482857),(1096,881448370657337264749968695332),(1101,1117012568181407864),(1108,117658348593286),(1109,871548477969045276132096270416),(1113,1121512861286957129),(1118,711649014467035166),(1125,1139533859148005463),(1126,39382618891470494255621747568169001028),(1128,58035486812987758201766036),(1130,12987084341976316436511),(1131,1148545462221480112),(1132,12618577314011329257554),(1133,304565894498710824090293936201),(1134,1121502421430075528),(1135,9408843898519966613556),(1136,1144036915261579422),(1137,70126147164364328548991125),(1138,14093884498193632993367),(1139,841837009926003066741935742996),(1140,316950433453563853661138493513),(1141,8560081978854747472005),(1142,127006881996969),(1143,77078319204407881946759340),(1146,990910679573217413),(1147,8449622214435878797445),(1149,1139528365549494324),(1152,8486529193585601749044),(1153,106390194929469984315408413),(1154,1044941227764793508),(1155,106390195055573523063570461),(1158,2535600817613114903316371505127441),(1161,136350113235064),(1169,123155973701728),(1174,8523422693281852891271),(1182,8449599696438547423365),(1186,9408969986663605567636),(1187,945839993337898944072457576479),(1188,8302007721203017785480),(1189,125358553636981),(1190,1148547662855143593),(1191,9371972920119111884869),(1192,140200686035104),(1193,9408884438062700298397),(1195,1148557009174143191),(1196,68626101373402802420495594263434428503),(1198,8412616104406569263134),(1203,1035953272043544681),(1205,2150170653798176453410861072367660),(1213,1035942826683719814),(1214,20771641897890264323721519135428575264),(1221,6896336215675021444940383721791508),(1222,1071980419862626473),(1228,8302021240249378316448),(1229,8296352310013491277394382894022660),(1235,14093884498194371297374),(1239,631418941572174998429800865926),(1240,8302030241949530955840),(1245,1376377),(1246,972894630655205523),(1247,9408870925615087616175),(1249,16644571189),(1253,954873080286290009),(1254,869282149794193551),(1255,115457138711705835902058558),(1256,136348301197342),(1257,940937193274485733610467500109),(1258,8377209640308069960310094444560471),(1259,3416421),(1260,9408812373322977894598),(1261,3383639),(1262,139646433239129),(1263,527425932573040667241065750621),(1264,3416445),(1265,7748727258272121534191877189279775),(1266,21270183535851542844599138460688384032),(1267,2596457951153199336783898911285280),(1268,1071984270166614182),(1269,140203706269907),(1270,1144052852475240513),(1271,137454121795765),(1272,1544783052847349768),(1273,1117002668415320073),(1274,8302021240249378291847),(1275,68010231742057156204273716),(1276,3383679),(1277,1116958686137999445),(1278,38388006981251043833683999),(1279,7969952822025367494789),(1280,999917878961758340),(1281,8006751685094735937600),(1282,115759370139584047006679128),(1283,106115020169383),(1284,9150310206077084893214),(1285,12953493678),(1286,1013431976714764489),(1287,13023932792477925957714),(1288,103669669072943054303297556),(1289,1116978477548609557),(1290,8080646798916378140820),(1291,136903694819497),(1292,8560302678878136615108),(1293,3416405),(1294,106691430237673463931879497),(1295,792726454156722311),(1296,3449173),(1297,140200685936800),(1298,8117540287063797637321),(1299,16711876809),(1300,38689980096169276273737759),(1301,106115355779241),(1302,8117540287063462060180),(1303,1139536612960837765),(1304,140200686035079),(1305,118760678555720),(1306,1540297599323136085),(1307,990910679707459732),(1308,990910679572979859),(1309,1013431426018943123),(1310,1116972980930379896),(1311,66498890031626628566843541),(1312,9335065932723052249140),(1313,3514709),(1314,17114325164),(1315,8302021239699488014492),(1316,85837127803393394319007764),(1317,3449209),(1318,626467785877943291241995747504),(1319,3383655),(1320,115457138711701986202050622),(1321,9335052421375286984858),(1322,1013431976714764495),(1323,1044947826982125741),(1324,1071984268623323333),(1325,9298185943824139460677),(1326,1031438677635891369),(1327,574473699433001609407595872390),(1328,8560158547196043927716),(1329,106115624149152),(1330,1135030266232430748),(1331,314474553190431071833999204384),(1332,8560329705972452130982),(1333,12618117935304868028486),(1334,1044941227764793480),(1335,905329639316308104),(1336,4686036011203080978520),(1337,14020097521897922011165),(1338,7969952819276588228756),(1339,7822320306140880773172),(1340,103065649051646487643783256),(1341,8560320698775009566884),(1342,16711852233),(1343,274854729019115366590001463342),(1344,3137879),(1345,21269757543346214512906990909785669640),(1346,21269757543346214365297005674597974024),(1347,140204713033950),(1348,32039670540121858879045636),(1349,16980025518),(1350,314474553264218049226603929629),(1351,13023977845518911832156),(1352,2596457951153752739105010686230560),(1353,12148048020),(1354,106390195055573522459525152),(1355,103064763441275221303656456),(1356,8560081976655388745861),(1357,21270224100671354205007912149505785888),(1358,1148541614803321039),(1359,126035128849273411341033549),(1360,1139534965237235890),(1361,981902929958609095),(1362,8412616123095850721344),(1363,38388006895680449608409117),(1364,70126220951341722898866310),(1365,2596457951153752739106110466359328),(1366,130857454665901),(1367,103670111835338168452448288),(1368,9298230997419579539660),(1369,140204578291884),(1370,12618036868861905264725),(1371,3514697),(1372,106114684543133),(1373,1004424226965717044),(1374,98966516178965),(1375,1531277205324726301),(1376,1013428677844263072),(1377,7708157487304587255841588087791636),(1378,68010231773583454718296116),(1379,131404458836140),(1380,76169411045732989051043988),(1381,12148129949),(1382,864790645934915612),(1383,14020102025498824769619),(1384,126035239624308497970798660),(1385,1139538264443338916),(1386,70126110063690805383889065),(1387,900805693085909013),(1388,3481929),(1389,115457138711705833821421599),(1390,105563586043937),(1391,1535775853592608776),(1392,1044962122311188615),(1393,1062963873215545519),(1394,287229897655069168270947024904),(1395,136902084034612),(1396,3449113),(1398,138004615659676),(1399,8560320698775009263749),(1400,8006751685094735937577),(1401,13208332683068834390054),(1402,316941969976567255590391824416),(1403,1135012667871715449),(1404,1148524019932168244),(1405,137454121795731),(1406,137454121820307),(1407,1040437078246555688),(1408,140202632265903),(1409,125356406153333),(1410,102763306749625409193877524),(1411,1044962122310688903),(1412,106115020087441),(1413,12581255987749882593372),(1414,130857454641328),(1415,8412616116501197168692),(1416,8560302678878136598664),(1417,16711950537),(1418,1035932379846656168),(1419,4543774787472993519448473048547464),(1420,17114833077),(1421,12618144960200697258015),(1422,1013431976714756297),(1423,140203236073608),(1424,106390195055573523063545888),(1425,1950107019310694408),(1426,2040037),(1427,16711950551),(1428,2924897),(1429,140203236565161),(1430,12618036865563303231561),(1431,139101174309024),(1432,106114818818207),(1433,8449599694789079015572),(1434,1121495271583842356),(1435,8117540287063193264261),(1436,12752216230),(1437,8043721780621751754804),(1438,1139538262832316561),(1439,136353871331448),(1440,140202833731774),(1441,2150128559605231334346751075393563),(1442,70126147096801536703266948),(1443,16711950549),(1444,2040039),(1445,1044962122512515238),(1446,14362591365),(1447,8707908163811694420101),(1448,77077544414117043620905126),(1449,1008892084880941089),(1450,38689906309189132674957341),(1451,3121509),(1452,13171551798108588245100),(1453,6896645717306871801906412002902045),(1454,8449581680390569533588),(1455,127006345150639),(1456,10330573013988818427912),(1457,1148555359034204353),(1458,16711868629),(1459,1040457422366900393),(1460,140202632118431),(1461,124809201172684),(1462,125907034874025),(1464,316949224343213745701196062802),(1466,871548476862213607912533917727),(1467,140200686010534),(1468,115759370031484460199510048),(1469,1035937876733272169),(1470,1013430876733251744),(1471,140204511650014),(1472,124806717800596),(1474,386578382959305066760764996040463898279953),(1475,12953493664),(1476,136353871233054),(1479,114852675792889672658231325),(1480,1135012670959091868),(1481,1031423832416747653),(1482,12581251484149852373057),(1483,16040476847),(1484,139104932593728),(1485,1376309),(1487,99517749108884),(1488,1148555359436939483),(1489,124258908332210),(1490,314471832221852688234670448660),(1491,871548477969045275582340005917),(1492,8301827554674377588872),(1493,13208413752811003355174),(1494,77077839584549018143350918),(1496,38388006855147505152696351),(1497,14020097521899197399105),(1498,316951037731911640797694902301),(1499,77078171589914098054824056),(1500,140203706032305),(1501,1008912431550562332),(1504,981897982156210240),(1505,12101519022650443767849),(1506,140203236565190),(1507,118210385412126),(1508,14130629332913497563162),(1512,99135754527527676485877801),(1513,981897982156111924),(1515,119688268305299409180672066),(1516,1044962122311090348),(1517,140202632290485),(1518,138552894587004),(1519,1139536613296603300),(1520,487342838059039030530517150028707184369696),(1521,106115019800604),(1522,1148545463832150192),(1523,107598678076773038438522948),(1524,63477776523861256272513163484692340768),(1525,114852675792889672658362413),(1526,108312969494662),(1527,12101532540045925842961),(1529,76170185763930494244798588),(1531,1135012667871666273),(1533,623989487689483388551901184148),(1537,127558852821167),(1538,981902380337037398),(1540,21269757543346214365297005674463756296),(1541,1148548762098712766),(1542,65289853509026811628535944),(1543,140204712902837),(1547,314474553190431071833998753823),(1548,1117012568382709880),(1549,68916741670855888258367620),(1550,8412688192242479177875),(1552,574473094970082798742581878982),(1553,9372080983420290474079),(1554,117661570236615),(1555,99139185693987378546917384),(1556,16711934167),(1557,31133566511758590756855849),(1559,1062975419631083653),(1560,125909249401001),(1561,122408425186410819356295234),(1563,106390084249006641569603613),(1564,12953534641),(1565,139104060407987),(1567,959366236432547868),(1568,7674633752568625479820),(1569,954875284611965093),(1570,70125667467949770584162437),(1571,8560262142083443769477),(1572,972894631594926228),(1574,9150346260715983110264),(1575,21270000932261458332952081026183856148),(1576,125907236135081),(1577,115457138711705835902189662),(1578,874024357973937155575280009304),(1579,140204511314095),(1580,140204712829133),(1581,7674633752569565028492),(1582,1013430876934611104),(1583,127005539819679),(1584,136904230756437),(1585,314474553190431069631217393693),(1586,12544348968460132958237),(1587,107599010100150317097787465),(1588,136352864411737),(1589,1067478469435760772),(1590,1139538264174731440),(1591,7674638256168252850309),(1593,1148538315999994054),(1595,810734800855269409),(1599,309521583664748079435978833952),(1600,14966915271),(1602,2596457950247058374395138585329696),(1603,1139528917520589001),(1605,8560262141533687939208),(1606,12987084341976450539537),(1608,1035950524204638342),(1609,930969599633477189230060568649),(1610,139105000005852),(1611,139103590645979),(1612,106390194929471084095537183),(1613,113643749955258445145481289),(1614,140203236270257),(1615,140200685994144),(1617,1044961021591658672),(1618,1130525566757953671),(1619,1044962122512015495),(1620,12618036868861905264713),(1621,15237474527328661594185),(1622,2596440612436604691930289309106208),(1623,37480722203628425615786021),(1626,17114833089),(1627,2596462895357311828775237493342240),(1628,1148548759816749222),(1629,434217),(1630,174244678830568306901487189053811697385501),(1631,107603142224867673034735652),(1633,21270183525948022124474214741223071776),(1635,21270102391354220583183144566752149535),(1636,1148541614467653792),(1637,1071984270166704297),(1638,74960817064825511073480744),(1639,1044961022799421613),(1640,255046177048825345263880806473),(1641,1139534415213011077),(1642,12618104421207048380447),(1643,52896666541324006669254792),(1644,115457138711705834291388478),(1645,9408852908468268695711),(1646,1062977069368484009),(1647,2040009),(1648,990910679572709523),(1649,1071986467646464175),(1651,9408852908469007302810),(1652,1376321),(1653,16711876777),(1654,1139534415213011092),(1655,999919528296767623),(1656,16711868617),(1657,9334935305786890158132),(1659,129757943029936),(1660,1031442526463713481),(1661,1062977070777794597),(1663,14020102025499227496493),(1664,569519521424225367597751271558),(1665,9335083944373252595860),(1666,1044962118485704840),(1667,71335183659928803625992256),(1672,125906229469332),(1673,8523301078498788278405),(1674,981901280825409620),(1675,1144031963700273247),(1676,591805464962424588981524570308),(1677,314474552895283167754157989920),(1678,14020102025498287898677),(1679,1139516820676837404),(1680,7261830582517546880698291272876038),(1681,127008962560169),(1682,117110136406173),(1683,126035239624311246749868100),(1686,792726454291046533),(1687,871548476862227118710610714641),(1688,2596457951153752739106110197465117),(1689,127006345150633),(1690,8560329674633686073476),(1691,2039977),(1693,1013431975707672733),(1694,1139534415213011140),(1695,945889557894546081318735372319),(1697,2576128491667288936085707345477676),(1698,1022438075987951764),(1700,136904567357609),(1701,16712015912),(1703,19948973304261589441044484),(1705,130857387729065),(1706,1071984268623061157),(1707,1139541563179376841),(1708,262470492037476332790507159556),(1709,1044931881915957381),(1710,16644473000),(1711,136353669652553),(1712,139653412757623),(1714,1540295950055694421),(1715,1148555359906676908),(1716,9372022476213258363054),(1717,65289669010057028514783365),(1719,1071983720075411625),(1720,106114684526737),(1723,1121519466880598216),(1725,1035932380047982760),(1726,140204511576257),(1727,98967388880948),(1728,9335052399378812108852),(1730,14020102026598940573804),(1731,13355860100),(1732,15237474524030059561033),(1735,129757876101316),(1736,1121519466746282071),(1737,991273),(1738,107603142445550652047007842),(1739,8560320667435773526149),(1740,1044948926493753519),(1741,1008912427725357108),(1742,8191165085937522180148),(1743,138549136490620),(1744,1135026966690889852),(1745,60819442221795472743220150319228502086),(1746,1139536612960837796),(1747,69823436013043914066395305),(1748,107598678058758090038738980),(1749,1062973220607885481),(1750,11275280437),(1753,8301998718401944019081),(1754,2352987321590326626498138821787665),(1755,8560158547195238596744),(1756,70126147164368727669645445),(1757,105565196853300),(1758,1148557009844371508),(1759,7261830582517546880699940540317702),(1762,1044962122310926471),(1763,8412526037911579992116),(1764,905329639316308103),(1765,1139547058119573532),(1766,1008892084881104917),(1767,711654508736004117),(1768,1040442027794571400),(1769,106114818867366),(1770,1144000075715485717),(1771,109960827576452),(1772,716158111652544540),(1773,136352328220724),(1775,136901278089268),(1776,71637415128336662732808358),(1777,9335169515514951745656),(1779,12886376569),(1784,70126220964852521780977798),(1785,8560329707623531487365),(1786,1139531116745236676),(1787,8560329686729857687688),(1788,12483674277),(1789,1026935627428962436),(1796,16644374581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c55f8b250f65 0x2cd41c18ddf0666 0x3da0e9c89509f6 0x24c60d43118006) (w 0x74c5b289168667 0x249c16482ab1232 0x48418f41d395ce 0x290462e8bd28557)) (q (w 0x1612575c1291582 0x32c48d45858852 0x3fc41e41d383a6 0x23c25b7c107166b) (w 0x16a20e9c1d31a6e 0x27de5608d3b13ee 0x16a42d7855b0b09 0x2adc03083948b53))) (q (q (w 0x12843748b739096 0x10fc48a83d710ea 0x247c36e84190876 0x23ec49387410d86) (w 0x87c5634b8388ee 0x2b1e15386990d2e 0x2b1c21d80d71705 0x22144928265062e)) (q (w 0x278438b4b839056 0x190c33089a710ca 0x24541328dab131a 0x5dc45b855310a2) (w 0x1bdc48f882b1706 0x23ec49387410d86 0x2636442892508ee 0x16a456087791589)))) (q (q (q (w 0xd8c1c945a98976 0x95433e40d581aa 0x1a8c22f4ac58d1e 0x219442c872d1442) (w 0xc5c16f8ad10e32 0x1fbc5aa4b838dee 0x98e1318a9896ab 0x80c342821d05b1)) (q (w 0x1cec39c86ef0dda 0x2c5435c827704f2 0x9a46b883170f1e 0x246254cc2f71692) (w 0x1bbc35c82d1090e 0x19d43e187390a6e 0x2c9448e87a1058a 0x2e2e17b8b49123e))) (q (q (w 0x2c5435c81470e75 0xc5c5c5878f0306 0x2a6417b84b51692 0x2a6648d81d30e1e) (w 0x30e412a82771629 0x2d2444282f71532 0x1cc40a78b789533 0x22dc12f85491706)) (q (w 0x1d0c16f82f504de 0x1a8c50e473189f2 0x13e43a188610b1a 0x5543e8889490c3) (w 0x21862a48861029e 0x2ae40b98b551129 0x218434388b7062e 0x1d0c1c187b30e62))))) (q (q (q (q (w 0x1a1e36585b90cc2 0x12fc48c84670edd 0x221448d8687122e 0x12442fa866103a6) (w 0x119c592891c88cf 0x2a6449486ed0dde 0x21d4134869488cf 0x346c20c84210c86)) (q (w 0x1d0c2a481591506 0x245c27c838314ee 0x1cc608288b68d0f 0x119c3d980630d0e) (w 0x245c442891b0706 0x2a6449481d316ca 0x2c94478891f0c02 0x9a417144679692))) (q (q (w 0x163443a88b7029e 0x2a3c24d8c8d11aa 0x1b2c2a087430dee 0x5e43f78a8485c7) (w 0x140444a87d1029e 0x2c9448e806305c6 0x24a42a081d30e86 0x24641eb849b1532)) (q (w 0x247c300838308ce 0x23c4442891b1692 0x1f3a171c9251afe 0x119e2a086cd0926) (w 0x13e43668445189d 0xb8c66f89148d0f 0x295c55942e3924a 0x235c34b8bd30cea)))) (q (q (q (w 0x1dbe38487071872 0x313a3e7c5750215 0x2af425589e50d52 0x1fbe36688950a02) (w 0x1cc2430cac50d31 0x19c43b54a1d8a92 0x2ae412a87a094ef 0x94e129879e9507)) (q (w 0x3572542c74d1641 0x2a3e17181d10dc6 0x178254cc4311945 0x138c57d4ab984aa) (w 0x16d422780c508de 0x2bee3288d8e958b 0x2b140dd8bd30692 0x23c40e38df3107a))) (q (q (w 0x245406b86090b6a 0x2aec1d541bb8bea 0x16ea562c7e506e2 0x16ee1d8807100d6) (w 0x30bc5aac68d03e1 0x2f4c07f83c50356 0xdcc67c8431073a 0xe761a1818f0b76)) (q (w 0xe741da80711669 0xd0c0c785bb06e6 0x2b1448f85ff11e2 0x17d40dd83430826) (w 0x369c62386ae8377 0x356c1e2439d86e2 0x379c13281c501fe 0x10145e9892d0827)))))) (q (q (q (q (q (w 0x371c3f2839d0862 0x17d40dd8b0f1202 0x71c6f98b348377 0x245430488f10bea) (w 0x12f458780d70b6a 0xb423941bb8376 0x194c2f481b109da 0x363c2e889270c86)) (q (w 0x16d42eb85b919e6 0x33bc1be439d8c16 0x1054122440598e6 0x17402b875a848b) (w 0x16ee21d80d6882b 0x1d344948a87124d 0x5bc487475b8e8e 0x167c2d18aea958b))) (q (q (w 0x208c5874aeb91f6 0x2132411c5f501ae 0x16925bcc0611646 0x213c487842d0306) (w 0x1ba448b869d0a52 0x16244068a4b1936 0x12e427684190a92 0x100c2138823122a)) (q (w 0x2bac48d875b0266 0x24a234ecabb080e 0x2aec203869d150e 0x1d6e14f8d808d3b) (w 0x1cc455d869d0dae 0xcbc679469d91f6 0x25ec1c785d70652 0x208e1ab8419122a)))) (q (q (q (w 0x23c2427c1ab1201 0x2c3c304864f06a2 0x208a1a8c91501ae 0x123c2c187ed15b2) (w 0x138455d85d716b6 0x225448d840b122e 0xf7c48a8bd30a32 0x160c4bd48239482)) (q (w 0x20b43a3892918e6 0xd44411891f0db2 0x2aec276841909ae 0x172427088fb0dc6) (w 0x58c20589170952 0x146444a8a411236 0xd461ef869d17a6 0x208e3a387531b01))) (q (q (w 0x379c2d281050305 0x290428c8351087a 0xf7c47d869d17a6 0x17d4209890086a3) (w 0x1c40f84519820e 0x6ac131844104ca 0x3fc08383c50a32 0xf7c29583c10bea)) (q (w 0x379c3718d5d06a2 0x1106085892884c7 0x35945148541116e 0x379c1318919088a) (w 0x10642c9880913b6 0x1d342978abb09da 0x245c48d84a9124e 0x27340a6426386a2))))) (q (q (q (q (w 0x56445b814d85ea 0x5ac43a816d121e 0x14ac2728263029e 0xd4455d852f07be) (w 0xdea131c6e51236 0x35c5878bc500a2 0x2af40af8db480a3 0x24542c28513112a)) (q (w 0xd4449386c309da 0x125c131843f10ea 0x10ec48b8919088a 0x1e8c5e9451984c6) (w 0x104c2c2452f884a 0x18242da88f1038e 0x14642978915161e 0x17d41ef82630b76))) (q (q (w 0x98e2878584838f 0x101c6a94413838e 0x182447883df17a6 0x146658780d7122a) (w 0x15042c489d51011 0x14641e080511252 0x245406b860911e2 0x1d342fa84ed0832)) (q (w 0x246c24e8351124e 0x71c0dd89190826 0x275402d892880a3 0x164c40485f51bce) (w 0x14421e887502ca 0x10642768517112a 0x12741a889270e9a 0x6ec48c84131236)))) (q (q (q (w 0xe744944519838e 0x15f41a1890f00b6 0x202c4f085191b8e 0x10f443a81650b26) (w 0x1d342fa84ed0832 0x246c24e8351124e 0x1440dd89190826 0x71c28b889508a2)) (q (w 0x23942ec8af4873b 0x314439989290a82 0x20244fc85ff11e2 0xd0c24e874d0b26) (w 0x36ec0dd89191236 0x240421e887502ca 0x145c44a839d123e 0x249c55d84ed0832))) (q (q (w 0x71c209891b06a2 0xf7c02883a300a2 0x1ba41ab8b7280a3 0x246436b8741091e) (w 0x2dfc0c984ad1252 0x143c27184e1122e 0x10fc2c2891510ea 0x2aec20c859f0876)) (q (w 0x1441a889270d86 0x23c43058b4e82cb 0x280432183290f66 0x22dc2f4838f17a2) (w 0x212c0ac89e1156e 0x1b5c374882d108a 0x123c1ab8b7f1252 0x135c48a874d0d86))))))) (q (q (q (q (q (q (w 0x1b8c55d84ed0832 0x245c48d8051124e 0x59429584e109c6 0x24a20e3c35107be) (w 0x5ac41686d716fe 0x138c0e3843d10ea 0x2aec27684190a56 0x1d3402886c307be)) (q (w 0xd4449381651236 0x145c0b18894838f 0x15cc0b58874871f 0x152445b838f17a6) (w 0x20b4425880f0b12 0x13b420c86d70dd2 0x1d3402886c307be 0xd4449381651236))) (q (q (w 0x35bc6ae41c7838e 0x2aec2018b7f0d6a 0x71c494866d0dc6 0xe762718b7e871f) (w 0x71c494838f17a6 0x21d20e3c3df1576 0x14c4216810b158a 0x1504494839d17a6)) (q (w 0x22dc425880f0b12 0x1b6c66386e9105a 0x13b420c81c71232 0x14436183df1576) (w 0x249c0b2891b0e9a 0x1f9448b410b86a2 0x12cc2548919122a 0x59448d810b093a)))) (q (q (q (w 0x98c48d410b9576 0x24520e3c4b702cb 0x64c25689190eea 0x246c2d181c7122e) (w 0x71e0288abb096e 0x21d448d816b12f9 0x13b420c843d0876 0x1441a889270d86)) (q (w 0x71c085891f0db2 0x2f4c272814c871f 0x225443a88b7085a 0x379c0b1816b02b2) (w 0x20b40a783df1576 0x144085891f0db2 0x10641a889270d86 0xc6a0a6c1c709da))) (q (q (w 0xe54224836306b6 0x2af4030846308c2 0x27dc43a84d9122e 0x168c21f85850b52) (w 0x2adc0a6891b0b3e 0x1ba4422884b1436 0x2aec27684191242 0x1441a889270d86)) (q (w 0x71c085891f0db2 0x25ea0a6c38f122a 0x161463984e113ea 0x1d0448d89290b3e) (w 0xd44493814d0e9a 0x27620a6c38f0216 0x46459d431b93d6 0x59c45b8875112a))))) (q (q (q (q (w 0x10644168cc702de 0x1b6436183df09da 0x245c0e3810b123e 0x1440a689190326) (w 0x4661a889270e9e 0xbf439e8689062d 0x4640a788b7121e 0x246c3a6882d198e)) (q (w 0x2aec276841904c6 0x1b641a889270d86 0x245c0e3810b123e 0x1440a689190326) (w 0x203c45581648233 0x24a43a086e91096 0x24640c989170232 0x247c36c81c7029a))) (q (q (w 0x249c36180510216 0x146276841906a2 0x42e20384030635 0x249408ccd3719d1) (w 0x53602882e3121e 0x24a40f782111005 0x5964ea81c51a0a 0x379a0b7ca791315)) (q (w 0x24041b888ed0bc2 0x74c49288fb1b8e 0x325c5e941c78e1e 0x2a6434c8d99029a) (w 0x17d455c82118bc2 0x24946dd81c70c9e 0x23ea0e3c70f03a6 0x1c3c0e98925020a)))) (q (q (q (w 0x3f607e883c84c7 0x1c3c0e9857d1249 0x249455c8dba86a3 0x24921c7c70f03a6) (w 0x1c3c0e9839d853e 0xe8c108890e8747 0x8463278621071e 0xe3e2a481590b21)) (q (w 0x10ec2608a410b4d 0x74c49288fb1236 0x31c52944078e1e 0x74c25b8924818f) (w 0x31c55144138e1e 0x245c2278c8708da 0x74c49288fb06e6 0x13b425e850d0e1e))) (q (q (w 0x31e3ac858d122e 0x74c492848d11f5 0x93418744498e1e 0x1bfc1e7859114a2) (w 0x2a1c494854905ca 0x2f842ef8661045a 0x293c4fc880f05f2 0x2134421884b0f82)) (q (w 0x248448887530dd2 0xd5c58181c70706 0xdc448f85b30db2 0x56c2098211123a) (w 0x23ec1b58449080e 0x22dc38781d3124a 0xaac26cc87504c6 0x24a42a480c68557)))))) (q (q (q (q (q (w 0x203c17c8661150e 0x1ba4421884b149e 0x844581891d038e 0xdc448f86d906ae) (w 0x1124203815b0826 0x74c49288fb06d6 0x21d413188b70e1e 0x3372063c2ab112a)) (q (w 0x3602155c8f10c5a 0x101c26c80c70e8e 0x249447d836b0892 0x101a063c70f03a6) (w 0x249447d836b1046 0x3572224c70f03a6 0x9a434b84d98c5a 0xbe433080c7087a))) (q (q (w 0x11243748843149e 0xdac20384131606 0x1b641ab8211123a 0x23ec1b8891f038e) (w 0x138638781d3124a 0xd462708351121d 0x1cc3498d9503d5 0x6dc1a8862d04ce)) (q (w 0x293c17c85df0cc2 0x1ba4422884313ae 0x71c20384130892 0x1b641b583571606) (w 0x23ec1b8891f0b66 0x247438781d3124a 0x1234063843d0422 0x1c3c0e9892511f6)))) (q (q (q (w 0x246c0668dba818f 0x7ae38781d3124a 0x1c3c0e9875b1249 0xaae54782aa86a3) (w 0x203c3ac82bd1129 0x247c36c86e91096 0x1a646ab82390cda 0x10c41088b03038e)) (q (w 0x321c48b84a90caa 0x74c49281eb11f6 0x18b42be42398e1e 0x243c3a9815d0472) (w 0x22dc21886550556 0xd4429b857511be 0x74c49288fb1252 0x3f211cc1eb0e1e))) (q (q (w 0x104c0f540fd8206 0x106426c8c468207 0x41c41e81590b22 0x203c06388fb01fe) (w 0x1d1c08186e91096 0x84458181c703d6 0x74c49282390dae 0x98c45b40c78e1e)) (q (w 0x58c68f40c7818e 0x98e1d1890f03d6 0x245c1318759063d 0xe8c47d80c7097a) (w 0x40c374884b101e 0x2c0c0e381eb0e8e 0x249411c86d70422 0x8e450e870f03a6))))) (q (q (q (q (w 0x74c49288fb03d6 0x15c454340c78e1e 0x104439741038ce6 0x74e2c285a6838f) (w 0x273c33082df1995 0x1b5c40489f9134e 0x1b6c486892683d7 0x846259891911f6)) (q (w 0x37e06f8a8908bd 0x188c14f84cd121d 0x13ec22e89168473 0x2fc5f68179112a) (w 0x1b4696801f03ce 0x7e27680ff107a 0x98e28085e1124d 0x6f413187a11129))) (q (q (w 0x9a43718d5d003e 0x2ccc2e0891c803f 0x3ac19c801904c7 0x4402c883d021e) (w 0x71448f84ff06ca 0x248400089170386 0x6648a84ed08fa 0x3ac073801b04c5)) (q (w 0x1ac0c8883d021e 0x29bc0f48d5b00a6 0x1f64316877d0032 0x34bc1f884ed122a) (w 0x11f42c8858d079e 0x1e2c4eb89db101e 0x245c22186ad089a 0x213442288431096)))) (q (q (q (w 0x2444374800116e2 0xb8c36d82651242 0x66299891b0242 0x2ccc00dcde10d31) (w 0x1ac41e845301d6 0x34bc20c84ed122a 0x246c0a785910b1a 0x7bc0b888b70a66)) (q (w 0x39e2fa82651ab6 0x275449482f7030d 0x2ccc07d89011a66 0x17d413c845301d6) (w 0x61e2c081bb1232 0x1c40f68165109d 0x24642fa8187107a 0x37c458741878376))) (q (q (w 0x6ec2fa818701ae 0x5966538164830f 0x35c0358a6f1b75 0x6ec48c85f502ca) (w 0x24044968b0e82cb 0x139a0b2c18702ca 0x24a20c3c06b06de 0x9943498d3f0ce6)) (q (w 0x279448f86430bb2 0x28a41ab86a91696 0x5c445b84830a86 0x17d40a786c31bce) (w 0x6ec48c874d0db6 0x24040598b0e84c7 0x149c28b8bd304c6 0x27e40b284ed00a2)))))))) (q (q (q (q (q (q (q (w 0x1463a6880913b6 0x245a059c0711b2d 0x28a446a844500a2 0x3ac2394051896e) (w 0x245c0b2c34308a6 0x246402884ed09f2 0x17d4059883d01fe 0x245a028c0c7124e)) (q (w 0x15240f58a8501ce 0x53c480805b1252 0x246c25b8171116e 0x142059c5f502fa) (w 0x246c05680b31b92 0x249c0b888b702fa 0x11145144051818e 0x6e402840b389f2))) (q (q (w 0x2d9c3c985bc80a3 0x35c58781c504ca 0x17d437386e500a2 0x379c3718d5d015a) (w 0x1d3430c801881cf 0x1b6c2a189270d86 0x6e625b891911f6 0x98e29b85491b39)) (q (w 0x33a2155c2690741 0x1b8c171890f19d6 0xc7e07885f2857b 0x1aba19cc51b17a5) (w 0x1ba45818471069e 0x249a1a8c1bb089e 0x22da11cc3430472 0x19844d3854901fa)))) (q (q (q (w 0x249413386230d26 0x8e42f486431236 0xa845f788f110ea 0x6ec1a1834f122a) (w 0x13b419482bd124a 0x29c207ec91b029a 0xd1459a4239896e 0x379a1d0c915020e)) (q (w 0x22dc051802b02e6 0x22540b1858d0a92 0x8e449385290816 0xe0c5f7835310ea) (w 0x13b40a680fd0742 0x27e442289e10376 0x212c4078ab71086 0x246c25b874706a2))) (q (q (w 0xca415e89250dae 0x152464c402b946e 0x13b407ec7310147 0x212c407802b08ea) (w 0x246c25b874706a2 0xae15e89250dae 0x165449381bb14e1 0x53622782bd124a)) (q (w 0x53425c83e11229 0x2494276850f17a6 0x11bc227802b057a 0xae2278c49089e) (w 0x1ba4425880f01f9 0x12dc3a386d70d86 0x146c292891b124e 0xaf449281bb09da))))) (q (q (q (q (w 0x5360bf87b681fb 0x28fa1a8c107063d 0xac227835101fa 0xd4e280823881fb) (w 0x292c3748da51605 0x11b427680a3101a 0x24c45b802f005a 0xac36b844f020a)) (q (w 0x4846ae8747096e 0x24940dd8353124e 0xd4444a43a1857a 0xc421d0c02b0742) (w 0x15845e940098012 0x2de443a43118ab6 0x2454361814d0dd2 0x249c01380210806))) (q (q (w 0x3fc395848f07c2 0x5446ae8de7011e 0x24940dd844f08b6 0x1cc4090800901a2) (w 0x249c28e81d2811f 0xbc6b5414d8e82 0x245455184250126 0x2f4c0a6808f0972)) (q (w 0xac15e89250dae 0x3f41d0891b0622 0x246c0908a470242 0x160c18f408f8742) (w 0x246c188808f112a 0x113c01580fd0742 0x2c0c1a78a2e8057 0x12444068a4b0dd2)))) (q (q (q (w 0x246c3a386d70376 0xac25f89250976 0x28c20c801e811f 0x7e6f38747071e) (w 0x292c49386c30dd1 0x7c047c80d011e 0x124407f8107107a 0x35743a386d70376)) (q (w 0x12ec48d84bf124a 0x204a00fc8b70056 0x23c64640fd9646 0x22dc00f854910ea) (w 0x3fc0838105107a 0x12f448a84911aba 0x246c3a386d70376 0xac25f89250976))) (q (q (w 0x23462d87a0803f 0x1b0c6c2402b82e6 0x7c3e78928811f 0x16a448d8159116e) (w 0x246c0b18895029e 0x2be20a6c14f0b52 0x225400f89290a02 0x25ec4318d5c83a7)) (q (w 0x160c2d3843b0dc6 0x113c25d856307ce 0xaf6171801f1252 0x1cca188c34f08b9) (w 0xb1600f8929058a 0x5e404680ff023d 0xca42438474811b 0x21d421080611812)))))) (q (q (q (q (q (w 0x249c3a684b7011a 0x15d446f856d0592 0x53415e891b0a6e 0xb8c00f89290376) (w 0xc7c23a408d86a2 0x245408384bd067a 0x74c16288df011a 0x7c49482bd1236)) (q (w 0x143c19c408d89da 0x2aaa0a6c2bd023f 0x1bdc28087430d9e 0xb161a286ae83a7) (w 0xbc0f886830ba9 0x69c68886230042 0x77e1f881de8673 0x25dc4a585f70dd1))) (q (q (w 0xa9c1098234869f 0x8d636c834e8427 0x34c21a7c5d7086d 0x180c374435182ce) (w 0xdd61ba8ae0871f 0x2e8a1d0c5b5199d 0xe8e13985b5019e 0x16d40e58ccf0405)) (q (w 0x333c53443f18746 0xe8e2da83a307e2 0x6bc1a388e31725 0x20143b8883287e3) (w 0x1f7c40387e10fc6 0x80c22c8ba2880f 0x173c1bd86530782 0xdee00181af068e)))) (q (q (q (w 0xfc46c38ae1080d 0x101e1d182730b6a 0x102e2da81cd1b89 0x102c32783210b99) (w 0xe8c13985b507e2 0xa7451e4407880e 0x7341f887e10fae 0x101c1ab85ef1a46)) (q (w 0x101e1d182730b6a 0x101c2da8c031415 0x7341bd8322880f 0x16d42f685eb021a) (w 0x43633683a304e6 0x34d4376882b080d 0xfc408683a30816 0x3092086c2730b6a))) (q (q (w 0x2bbc190437b8cde 0xa8451e44078ba2 0x348c205c7d70dda 0x17bc0e68407035e) (w 0x4342da83a306f6 0xc8c0d7840686f7 0x16d42f685eb039a 0x102a086c10d0746)) (q (w 0xdec1ba83471a6a 0x4361d185b5021a 0x2b820e6c1af0815 0x19bc003437586f2) (w 0x17421bcc321069a 0x80c3858379039a 0x348c2f581cb0742 0xdd41d182730bde))))) (q (q (q (q (w 0x2f620e6c5b5021a 0x17441a680070e16 0x9cc1d08323035e 0xddc2da83750746) (w 0x2a82086c10d039a 0x182c08641cd88aa 0x129425c8960821b 0x223a1a6c11d131e)) (q (w 0xd242e6437582ae 0x24940c9891886ef 0xd44c74379922e 0x122c44a437b92fe) (w 0x221d0c927122e 0x1144238846d0a2e 0x101e0bf85c68747 0x368a205c86311e5))) (q (q (w 0x43446444118db2 0x37e06f84608827 0x10964ed8d4308f9 0x8be66c822f18a5) (w 0x10de287851b1135 0x20a221c6c713f5 0x3cc18f4083841e 0x27628d809c841f)) (q (w 0x131218fc0f50e3d 0x1c1c27544498da2 0x2462608090889b 0x42a22cc6211531) (w 0x1d04047410b8ae2 0x117e1798a0a811f 0x1d2a033c00500cd 0x1b4431c44718c06)))) (q (q (q (w 0x131636888908967 0xc6a266c213158d 0x18d431f431b8ae2 0x13960fc8ad489c3) (w 0x77a151c6210545 0x124c34341df8dc2 0xffe1ac83fe89d7 0xd42286c32f0eb9)) (q (w 0xc741b043518ea2 0xd8636f89e2863b 0x92a08bc6cf022d 0x1b7c4ac41f383e6) (w 0x34e03180d28497 0xcda0a9c1531709 0x7cc12643378dbe 0x9364d7837e83e7))) (q (q (w 0xdfe4da85f71355 0x14662838b951609 0x6a42fa82b314c1 0x2c2c24545259056) (w 0x122e37184430a0e 0x122c566825104fd 0x17d401a89410dee 0x14940d481930dce)) (q (w 0x9fe14f882b0326 0x2412245c6f70915 0x71432b826f0342 0x2b6c5408a348a4b) (w 0x62c41545298aa6 0x37dc0388d348a57 0x14a445c80fb0202 0x195c30182df125e))))))) (q (q (q (q (q (q (w 0x14ac4a08399126e 0x20ac2fa803504fe 0x9fe14f81930dce 0xce435a8c511acd) (w 0xe645c983f1005e 0x3ec08086570fc2 0x9cc2fa856b0612 0x70c4548d108673)) (q (w 0x9cc32b828d0732 0x17f43298d0687e3 0x7a457f89390732 0xfc452281a104b6) (w 0x32c2fa89430672 0x11dc13f818b1056 0xa7c415819308b6 0x235c52e8bd284ff))) (q (q (w 0x17d406b85bb04ca 0xbdc1448d328673 0xa2419c89008513 0xe8422687e713b6) (w 0x1b6c14c892910da 0x125c01a819308b6 0x2252144c27f1056 0x18dc14c89270916)) (q (w 0x64c13f86e7006a 0x34ca144c2891056 0x99400d433984f2 0x20ac2fa8b0f0876) (w 0x9fc14487c88037 0x804482427f853e 0x16d466781a90566 0xa261378d328403)))) (q (q (q (w 0x2e821d0c33f15f5 0x291459c43f18e0e 0x194c12d85348917 0x26ac302890a892f) (w 0x14ae52c8ab08a53 0x2f92297c9ed1285 0x8cc2f6456b993a 0x2e422b9c6b51566)) (q (w 0x9fc499457d83f2 0x160a2cac93f1262 0x3ac670459f8ac6 0x16a621f8c408b47) (w 0x269a2ddc56114a9 0x80a1fcc3f907f6 0x16f635e82771862 0x16b22e0c6290bc9))) (q (q (w 0x284459645c78216 0x34dc48545cf888a 0xf8c61045e58196 0x28ac0f443e38756) (w 0xdfa2f4c1a90566 0x23aa1bfc5f50a4a 0x22c35f45eb80e2 0x179413f89c48117)) (q (w 0x249c5b6837e8be7 0xa7c14c80af1282 0x18164e281930542 0x7c2305cdad124d) (w 0x17cc63046398356 0x15bc39d45f38c0a 0xa84485456f8e0e 0x26d4086860a8c0b))))) (q (q (q (q (w 0x14a648585290bfe 0x11fa136c26d0759 0xeb634f869b0a82 0x116c1c1882b099d) (w 0x1bbc4c7460b83a2 0x29b2305c60b0542 0xfac32f463f838a 0x191c04742218442)) (q (w 0x1504117466f93c2 0x247c132894c8d07 0x190c37486d91aba 0x1b8c4068c551496) (w 0x1632343c2e30d86 0x1a2629b857518ee 0x247c37a86d9108d 0x12dc17b82270e76))) (q (q (w 0x89e171874d0d86 0x89a34dc173062d 0x7c49486890376 0xb8c25b808d0e9a) (w 0x1a7636187188d13 0x12dc3a686870d11 0x24a417181bb011a 0x7c4948af9003e)) (q (w 0x1b843568478811b 0x324c6c488428377 0x1b0c36c84b90e9a 0x11e623b88fb124e) (w 0x1dec20a841f0729 0x11e40dd882f1062 0x24842a0853f0a72 0x293c1af85fd1222)))) (q (q (q (w 0x276c091884b156e 0x12e43a68c931086 0x23ec49386c30db2 0x210c4ed8a6b08ee) (w 0x12e436c874d1926 0x23ec49386c306be 0xd2c23a41bb88ee 0x1a1e5cb8b1488f3)) (q (w 0x311212bc26104ad 0x152454d426180e2 0x29ea344c2e502ba 0x1b9635d8b450046) (w 0xb8e37182e315cd 0x71a385c1a31a25 0x15043a086f70dae 0x2aa4038883c8e3f))) (q (q (w 0x34cc080863f0d7a 0x11dc3748d5d0bea 0x249419d89270d86 0x20d438f474b85c6) (w 0x27e44078be90f4e 0x3ec3a588431096 0x175c4888921116e 0x24943a086f70dae)) (q (w 0x249c27e84f105c6 0x20d40e3471f8676 0x27e44078be90f4e 0x1d662a088431096) (w 0x1af413c8b070211 0x35742fa8d330c7e 0x1c7c09987590dd2 0x11dc36b85d705be)))))) (q (q (q (q (q (w 0x1d0437b86c3094a 0xb8c492829f121e 0x13f427889211222 0xda23acc33b124e) (w 0x120c1fb803b070e 0xbd438f403b8276 0x203c2c8803b116e 0x219c43487950fee)) (q (w 0x1d64397878510d6 0x1b5c2eb84f109fa 0x15043a086f7094a 0xcec493829f121e) (w 0xee49082e3124a 0x16342fa81eb1ab9 0x1d04252803b0472 0xb8c492833b124e))) (q (q (w 0xce46ae403b8a82 0x7ae17a82e30e96 0xce63a086f70d39 0x29fc1b4c3f908f9) (w 0x1a0c19c84f109fa 0x27844ed89f911ca 0x22dc0f588451086 0xa7c487803b02b2)) (q (w 0x175c48889210a82 0x249c3a084a50dae 0x24a417189250676 0x7ae0bb8b7c8077) (w 0x210c4ed89f906d1 0x154419d8927094a 0xa2219cc2e3124a 0x6945b3839f0c76)))) (q (q (q (w 0x18fc482801b1696 0x17d44158de7038a 0xfbc08f83390dd2 0x1b0c25284770dae) (w 0x245c19d89270e82 0xce6171892504fe 0x16d4144854d0b79 0x379c482801b034a)) (q (w 0x1d0436186d70dd2 0x71430b82e3124a 0x1e9c322808e8037 0x22dc3aa890f05c2) (w 0x34fc3968205123a 0x198410185bd0dfa 0x1af413b89e90a9a 0x1bdc36b89111242))) (q (q (w 0x71430b83390e82 0x27e44ed884513c2 0xcec493801b1086 0x8161718925094a) (w 0x22da170c2e31bb5 0x8141708755128e 0x71400d884313f2 0xcec4938741094a)) (q (w 0x246c41582e3124a 0x20f200dc9290076 0x99407f8d5b020e 0x24646f38617038a) (w 0x357417189250036 0x185c0f4401b85c6 0x379a01dc1c504b6 0x81641e827916ee))))) (q (q (q (q (w 0x2c7c17189250082 0x6c0e2803b0346 0x19ec640873e8077 0x1af413b820316a2) (w 0xec5228d330d72 0x81201dc1c50036 0x187449688030e16 0xb8c4928b2b0076)) (q (w 0xb8c6ae81c50036 0xee28089028037 0x1cf42b1874d1235 0x35720d1c2e3124a) (w 0x12b4649420585c6 0x164213bc6c70db2 0xf9c48c42e18836 0xe7219cc35707ae))) (q (q (w 0xf4438a433b85c6 0x108a1b4c4fd0b12 0x94c44a438793a6 0x6f41f780aa873b) (w 0x5421180bd0386 0xe7e20c80ad00e6 0x83c08484531665 0x1e840de8a6f0082)) (q (w 0xe7c43a80191202 0x243c488892104ca 0x214448a81330676 0x249c361801b123e) (w 0xb8c492847711f6 0x245c30c83cf1aba 0x164427686d90166 0x6c48f84b702b2)))) (q (q (q (w 0x235428088950a86 0x249423b88fb124e 0x1440dc401985c6 0x225400c817910ea) (w 0x23544288501122a 0x247c36c8d5d02b2 0x150c19d890f0036 0x11dc47d89270d86)) (q (w 0x60a00cc2e3124a 0x21d4171892501ce 0x10f403984e680a3 0x6e6511892881cf) (w 0x176407388e500a2 0x2cc241891706ae 0x24542ff890111e2 0x27e45258c930dd2))) (q (q (w 0x64404880d13b6 0x11dc47d89270d86 0x243c00d891f0db2 0x249425b85810676) (w 0x24a200cc13305c6 0x249c51184f9182e 0x35c2ff80c711e2 0x245c25b801b123e)) (q (w 0x6448c808d0b92 0xb8c492833b121e 0x31c697891481cf 0x12dc19d892704c6) (w 0x23c2107c2e3124a 0x163454785490372 0x212c407820f09f2 0x1b640ad80e70dd2))))))))) (q (q (q (q (q (q (q (q (w 0x245c25b801b123e 0x6448c808d0b92 0xb8c492833b121e 0x243c2a481b882b7) (w 0xe720dcc2050676 0x249425b858d02aa 0x13e40ad887505c6 0x6448c808d122e)) (q (w 0x56e0dc833b121e 0x1b64374815901cd 0x172425b801b123e 0x243c00c8919011a) (w 0x39e17189250676 0x212c407815b078d 0x39e19d890f01ce 0x24544068a4b1925))) (q (q (w 0x249c13180c70b1a 0x12dc00d891f0db2 0x6448c808d0b92 0xb8c492833b121e) (w 0x1a620adc0e7029e 0x9a448a85f5087a 0x190c5258c930dd2 0x1b642c687ef101a)) (q (w 0x172425b801b123e 0x56c0a782e3124a 0x39c0bc889509f6 0x6448c808d122e) (w 0x24020dcc33b121e 0x1ccc21e85f50562 0x247c36c86e904d2 0x243c17189250036)))) (q (q (q (w 0xe1c2c942058676 0x212c50d89e1101e 0x248448a8205108a 0x24942e484b71222) (w 0x13ec0ad814f05c6 0x39c43a8179112a 0x6448c808d122e 0x151c29b833b121e)) (q (w 0x8162a489290a7a 0x24a410285fd044d 0x6c48f85370a92 0x13ec0ad82e3124a) (w 0x39c43a8179112a 0x6448c808d122e 0x21d40dc833b121e 0x1b6402886e882b7))) (q (q (w 0x12dc2c0801b123e 0x246404685c90266 0x249419d890f0032 0x56c05680e705c6) (w 0x6e63b78d7c80a3 0x23c448a89290c5a 0x106421085370a92 0x13e42c9858d151e)) (q (w 0x144425880f041e 0x245c073814f02b6 0x243c00c8919011a 0xb8c49284b70676) (w 0x24a2028c7310033 0x14448c85410372 0x164c20c858d0a6e 0x249c28084b7029e))))) (q (q (q (q (w 0x22dc0b88895018e 0x203c19d890f0032 0x136417189251096 0x13ec48b405185c6) (w 0x10841088593011a 0x2254028891501ae 0x53c0b9817110ea 0x12dc19d890f0036)) (q (w 0x6445b82e3124a 0x1102028c84b101e 0x2492073c5370a82 0x6c48f82e30376) (w 0x5c6082891882b7 0x56e00c88b702b6 0x5ce07d8011033d 0x15144948a231ab9))) (q (q (w 0xd941db847b0d52 0x13fc2b481730ec6 0x247c36c89111242 0x12dc19d890f0036) (w 0x27e44ed82e3124a 0x13c427e80511086 0x31c4938019116e 0x2254073815b122a)) (q (w 0x22dc19d890f0a02 0x245406389270032 0x1bd438c405182b6 0x14dc2a089291afa) (w 0x21144f0833b121e 0x245406389270d86 0x144171892502b6 0x278437b871881cf)))) (q (q (q (w 0x31c49386c3108a 0xb8c492815b122a 0x2254015887482b7 0x15bc5e9816302d6) (w 0x10640ad89290cba 0x144073858d0b12 0xbd41718925096e 0xcec4878019116e)) (q (w 0x22dc0b8884b101e 0x9dc48b402b8032 0x31c47d8915011a 0x6c48f82e3124a) (w 0x146015833b121e 0x20f2046c0710c71 0x2454132808d01f6 0x40448085f51926))) (q (q (w 0x1b0c37485ff11e2 0x1b6425b8051124e 0x249400d891f0056 0x243c00c88b705c6) (w 0x131c5ae40198676 0x42413f80cf122e 0x2dbc049804d1232 0x16f40468755051a)) (q (w 0x35c24b826f0f1e 0x33431b82650bea 0x23c4480833b121e 0x249400d891f0bfe) (w 0xb9c212402b85c6 0x319c4fc8adb0cde 0x134c116884513ae 0x210c5278af30b66)))))) (q (q (q (q (q (w 0x1b0c25086d91926 0x24a417b8cb8809b 0x2bcc33081b7009a 0x16cc4218a4f09a6) (w 0xf5c48e84a11926 0x24843168623122a 0x6c48f86d91222 0xac06689270d86)) (q (w 0x1d5445b82e3124a 0xcec48780191236 0x1ccc35488d8809b 0x1a64321821f0e2e) (w 0x210c2c289e113b6 0x24a4374844d108a 0x994026898d094a 0x1b0c00d891f0db2))) (q (q (w 0x243c49280cd124e 0x6448d802b0676 0x6448d882b05c6 0x18dc5c78894809b) (w 0xb8c49286c31056 0x246c06689270dee 0x245c19d890f0032 0x27840268919003e)) (q (w 0x12c43744051908a 0x1b6400f891700a2 0x249c361801b123e 0x249419d890f019a) (w 0x6448d802b05c6 0x1a6200fc04d1232 0x19cc5e98659085e 0x158c3e182f70e7a)))) (q (q (q (w 0x24645b187091872 0x24a42268585009a 0x246c19d890f003e 0x161c48e40518032) (w 0x23c431b8c31112a 0x243c0668927151e 0x53448b40c78676 0x324c4228a1b018e)) (q (w 0x19cc02889150972 0x158c35a873d0f86 0x7c49482f716c6 0x247c36c804d1232) (w 0x33449386c30036 0xcec48780191236 0x23c200cc2e3124a 0x1d044948a23151e))) (q (q (w 0xb8c49280cd124e 0x7e19d890f0032 0x1a64478862d0499 0xfa45478ca5091e) (w 0x1adc08f8bd306f2 0x1cf46be825f0ce6 0x7c2cb85a10f86 0x161401582f70036)) (q (w 0x249c3a08929089a 0x6419d890f019a 0x2eaa00fc2e3124a 0x6dc48e87b30ed2) (w 0x169c5bb8c310982 0x198435a86b91566 0x141c0d18b630ac6 0x245c1bc8abd0962))))) (q (q (q (q (w 0xac17b801b123e 0x225400f844d0b0a 0x249c3a089290f1e 0x5f400c82e3124a) (w 0x13619d890f019a 0x2f4c3e58c2707d9 0x1984339806108d2 0x245419c821f043a)) (q (w 0x247c3bb87c30e7a 0x161401582f70036 0x24a40bf8875089a 0x6406689270e82) (w 0x24641718925094a 0x243c00f804d057a 0x18b468c40518676 0x19841c583d7067a))) (q (q (w 0x2aca063c919123e 0x31c34a87390cb2 0x2f4c52e891d0b66 0x14429b85670b36) (w 0x13415e8919094a 0x6c48f82650f1e 0x11342c2802b05ee 0x33449387411252)) (q (w 0x7c17189250032 0x20ac19d890f02fa 0x6c511882a8037 0x33449387411252) (w 0xcec48782e3124a 0x2be4494401b8032 0x6c48d87470e9a 0x249419d890f0032)))) (q (q (q (w 0x103c025401985c6 0x7e4a880188037 0x62015ca631055 0xa6400c404b9416) (w 0x26140668990809b 0x32d44c940519266 0x31e06689850e8e 0x33e21d86150ad5)) (q (w 0x4f206bc43b1119 0x1b8c073c82b0316 0x31c4c8874d130a 0xb0c00c40c78cd2) (w 0x4f61ea87b4823f 0x374a0a6c60b12e5 0x3b45f9415b857e 0x11dc13980c082e3))) (q (q (w 0x29f44b740c182e2 0x127c139854105a2 0xc5a0b9c5e5133e 0x5cc4e4812f028e) (w 0x3046cf80e31356 0x2d7c0e48233136a 0x271413981f905e6 0x9cc302815b1416)) (q (w 0x3045b289908183 0x30415089c48183 0x12ec4cc40c19216 0x5ce27d898082b7) (w 0x11e20cfc571176d 0x251400c41a38a36 0x28e447a87e08373 0x26442f989808377))))))) (q (q (q (q (q (q (w 0x83e3a180b2840b 0x118a108cb870031 0x8ec6fc422789f2 0x13341d48a6f11ba) (w 0x99450b8317054e 0x8b61088b9b0c52 0xbdc45f8aa712e1 0x1e3c4b7887105ea)) (q (w 0x34dc2d28b49113a 0x844116827b0fa2 0x257c5b289608477 0x1244255849f144e) (w 0x1e3c438423b8476 0x1f4451182f71692 0x9ec66f89710fd2 0x33ac5cd424d8422))) (q (q (w 0x1a642ab869084c7 0x2e6c132862b0412 0x258422288170c86 0x1bdc13184910986) (w 0x25bc44e878f12be 0x258c06687d1168e 0x8ec1268727045a 0x13aa104c21104f6)) (q (w 0x1a42116c7430a82 0x50211dc6991ad2 0x99434c823b0752 0x1d0c2a08cb68283) (w 0x32b211dc4f9088a 0x1aa454d424d8d3e 0x2aaa131c541195a 0x1bdc3a185010d96)))) (q (q (q (w 0x22744b280a712de 0x15041608b251a6e 0x53c24884c912c6 0x22fc2838ba4814f) (w 0x5f40bb889d15ae 0x133c01a85f30d9a 0x1bbc24880a712be 0x3b43e240a788ee)) (q (w 0x9cc5188b4d0212 0x20ac2678b250563 0x1bbc23b89711a6e 0x641048cdf014e) (w 0x51c39942bd88ca 0x29c4b882bd057e 0x824232801919be 0xaf66148bda814f))) (q (q (w 0x13ec1618c1712dd 0xaf44b882c1113a 0x25943688105117e 0x1244592896312be) (w 0x25845198b2716ca 0x29c66f814f0dc6 0x29e10484650032 0xeaa104c51b1459)) (q (w 0x12a465e42bd86de 0xce650385e885c7 0x23413085eb0cbd 0x20ac132862d0a6a) (w 0x158c3e142618876 0xdbe1f4865e8677 0xde606684c104c1 0xe1e36d86d91311))))) (q (q (q (q (w 0x136a12fc25f14ad 0xc31680711ba2 0x25ca1a0c3410772 0x20aa1c5c4a50962) (w 0xd061bc843b0682 0x260a130c0cd04c1 0x197a1bcc99304fe 0x18b46d585eb011a)) (q (w 0xd0441580cd04ca 0x190c1948cfa8683 0x228413f889e873b 0x301413f8d14873f) (w 0x87c5b6865e878f 0x9946d582990032 0xeaa1e8c0cd1056 0x41c07f86af0646))) (q (q (w 0x3fc1dd43d58982 0x8221f4c10707af 0x9fc4bc4209898e 0xa2441543ef9312) (w 0x8241f7861504be 0x20aa144c279018a 0x131c60643f79ba2 0x13c02083f707de)) (q (w 0xa2621d82890776 0x24c2bf8a310211 0x146c10481eb018a 0xef41dc8829013a) (w 0x3164a4882a813b 0xf9412f87c310c1 0x620f5c3b9074a 0x10bc1d7420997b6)))) (q (q (q (w 0x31421d859b03d6 0x7ae5c3804c818b 0x13c02080c5818a 0xe0406243a58bae) (w 0x8d2062c5d70772 0x1e2c525810f01b6 0x1d04047885f10b2 0xd542cd873306f2)) (q (w 0x97c1cf814f0c86 0x18dc52e81eb1b56 0x14c41582650c5a 0xe941c0838b018a) (w 0xee421d82890bae 0xfa4066809d040a 0x20aa047c34107a2 0x62c026409d8eaa))) (q (q (w 0x62062c82b009b 0x227414c81eb8582 0x12dc37b8a9b0a02 0x22fc2a4815905be) (w 0x25c43a386d705ea 0xb1c4b7423585ee 0x47a11ac26f046a 0x16d460142898532)) (q (w 0x31fc2fa8b7b041a 0x2f6c29b818b1416 0x2db44b38352841b 0x25c415088f90cae) (w 0x22740b18501041a 0x25bc14c80190582 0x258c25b82350512 0x1d1c555420d818a)))))) (q (q (q (q (q (w 0x58c37b86c3096e 0x13415082b4846b 0x8e211ac727046a 0xad645388a50bee) (w 0xad21a0c159182d 0x149419c82b58582 0x104a1bcc0190c5a 0x22d411c852d0bfe)) (q (w 0x17fc53842398032 0x43416088a71126 0xad400c438b8032 0x282a15ac4b70716) (w 0xde411c82b518be 0x9cc10682350682 0x8d636184b70032 0x8d428082a11125))) (q (q (w 0x376211cc0190582 0x404160889f0336 0x13e4280823904e6 0x11ba0cdc019046a) (w 0x113c25e8107187e 0x28e402a83248473 0x114c08442b588de 0x7740de8a6e86f3)) (q (w 0xad41bc89df074e 0x30fc5cf82871416 0x13b4280823904e6 0x224c03581f483bb) (w 0xb0444f81dd0542 0x8d427c85010336 0x3020cdc019041a 0xdfa0eec2050316)))) (q (q (q (w 0x7d62fa85290672 0x260411ac6c705c5 0x7d40b1818b0182 0x7740828c2317c6) (w 0x1b5c39380190336 0x140444f40c18e8e 0xa8447f419b89f2 0x31406080190316)) (q (w 0x1bc07f88328183 0x88432f80b90af2 0x10f434b86950c42 0xc5433a823d0306) (w 0x51c16082bf1416 0x25445ed8a3116ee 0xf5a0c5c2731342 0x197c05c857900de))) (q (q (w 0x1a5c34a86210442 0x2f6c0a38183087a 0x30e415f82c112a2 0x8fc11e81c90566) (w 0x19240fb41f59416 0xfec335882f0ef6 0x1a9c37c85dd0bbe 0x293c33f87190df6)) (q (w 0x1404422884313c2 0x3584361874d0dd2 0x27244ee88b1136e 0x7d44e0895b0abe) (w 0x9bc1118b5f037a 0x62c13981b71416 0xafc6e982bf0582 0x83406280c104e6))))) (q (q (q (q (w 0x30600c82c30032 0xbcc2f0418b9b5a 0x8e6465898483eb 0x50c023843d0151) (w 0x72c16982470d2e 0x1452054c6150ce2 0x340c08280fb078a 0x11640a081830126)) (q (w 0x546ad806b0c9e 0x36dc6cc84e50152 0x62c3168b2f037a 0xb242f082b704aa) (w 0x30413d820d018a 0x1eec175401583ea 0x38447340a983ee 0x267a0a0c49f0d9e))) (q (q (w 0xd44c241438bca 0x72e459895e8317 0x22820facaaf08f9 0x2d7a0fbc89f006a) (w 0x72c4b9420d85e6 0x148c28980068397 0x1b343658976847b 0x202c0518bc6847f)) (q (w 0x91e1fd84e08147 0x1b342228493044d 0x29a159c0350be6 0x87c32f42b58706) (w 0x2de29c80b6856f 0x28520c5c18b12e9 0x1bdc34442c188a2 0x8f451d83228587)))) (q (q (q (w 0xb8e0038324847b 0xbae25584b512bd 0xc5649880351265 0x522171c00b05c5) (w 0x24d20a4c53909e6 0x24ba19cc7450e86 0x147c2d14379814e 0xe2e0b0886e86ff)) (q (w 0x1c321d2c42d0811 0xd2423643d1855a 0xfa64ef801887af 0x1e605e8c6f00f1) (w 0x621fbc53b0031 0x338c39c40f381e6 0x183444343f98cea 0x103e2ba8b6887f7))) (q (q (w 0xb0a209c53f05c1 0x15b420242c38dba 0x9d400c44058782 0x1096184856e84eb) (w 0x1b343f8885f1585 0x10b43c88126885b 0x68400c44418a0e 0xa1e14380188343)) (q (w 0x3da15fc2bf0031 0x3bc00c40f784f6 0x3a6074801881df 0x62076c0ed0031) (w 0x69c00c40f581ea 0x9ce1398018834f 0x6216dc27b05b5 0xaec00c42b98572)))))))) (q (q (q (q (q (q (w 0x6a60d480188577 0x620d6c1ad0031 0x9ec0d841af835e 0x6d613d81b48363) (w 0xb5216bc27b05ad 0xa1400c42d584f6 0xb361668018850b 0x62231cacd0031)) (q (w 0x2b2c00c42cf859e 0x11e6549801888d3 0x6223dcb9f0031 0x2a2c00c44979592) (w 0x134e5c980188993 0x1e3a26ccb810031 0x303c00c44db84f6 0x139660e801889c3))) (q (q (w 0x62273c9ff0031 0x2c2400c44f397c6 0x8de11b801889ff 0x2d1228ac5c30031) (w 0x1ef400c452584f6 0x14b668880188a53 0x6229ccd250031 0x9ec3ff453b9af6)) (q (w 0x154646880188a7b 0x622abcbbb0031 0x9ec0334347868e 0x157e13d8de680cf) (w 0x62151c2a30031 0xc7c00c456b8cae 0xcd619a8018863f 0x622bacb190031)))) (q (q (q (w 0x9ec04945798f4a 0x161651c80188127 0x622c3c9ef0031 0x9ec1994589937a) (w 0x168651880188667 0x62086c10d0031 0x80400c445f88be 0x16f666780188403)) (q (w 0x221d1c27b0745 0x38c00c400984f6 0x170e13d86e481c7 0x620ddc1bb0031) (w 0x5c400c41dd83ba 0x9ee13d828282e3 0x330a00cc2b10031 0x141c0b74283893e))) (q (q (w 0x1b5c5028c528563 0x111463245c98e82 0x4443ab45d98932 0x113c1eb45dd8f2e) (w 0x13642e843d78976 0x17a62b084368bcb 0x17ae26f83df1135 0x1d0c280858f14e5)) (q (w 0xa0c34f8a288b1f 0xa446de89c50ea2 0x1aa41a8460582c2 0x283c61b460b8d3e) (w 0xdea305c49f0c16 0x233c30589c50e6a 0x233a302c4770c0a 0x27e44ed891306c2))))) (q (q (q (q (w 0x13042278a2486c3 0x23c1308a3c8c17 0x3fc5a384c1020e 0x1c2ad8a0c811f) (w 0x182c22783e10982 0x182e14f8a3c84c3 0x41c13087e10b82 0x153a047c0ff011e)) (q (w 0x113c1f042618dee 0xc8421783aa87c3 0xf8400580070646 0x143c28d80ff0876) (w 0xe3a047c4c1011e 0x15b439b438f8d8a 0xe9c24743e18e0e 0xd42f9439b8736))) (q (q (w 0x30e5a480c28a9f 0x146c06181070375 0x12ec360855b1782 0x143c5e045c1889e) (w 0x157c0dd450f8a36 0x1b042e085830a1e 0x2d2449f844f0976 0x143e16f856a8377)) (q (w 0x34d43018c47125d 0x24dc083848d090e 0x14dc3c2810d01fe 0x132228dcb49127e) (w 0x146c4a08c6d04a2 0x185c21a80c30a1e 0x24fc0dd89310962 0x2f042b189431692)))) (q (q (q (w 0x30e41585610ab6 0x171a0ddc6cd171d 0x344143450f8ac6 0xe7e1cf88ac8a37) (w 0x6360aa87430319 0x173203cc43f00f1 0xcfe19f86510c42 0x36a2165c6210595)) (q (w 0x64428d455f9036 0x129c50d850d0bce 0x13415088fc894f 0x2e6c025404d9266) (w 0x2e6c00c450d8cea 0xc5c286873d028e 0x534376865b05ee 0x29c5928d3711fa))) (q (q (w 0x66499804d131e 0x14c45b5864f06ed 0x2d740108092809b 0x10ec213804d08a2) (w 0xd0c1d883ab07be 0x324439414d8c42 0x32622884e316ba 0x994310808d0125)) (q (w 0x321c6fa804c86ef 0x143667c86210686 0x5fc5ae802100e9 0x324406b85ad0b86) (w 0x1c8421d86210686 0x35e57b852e80eb 0x1c401085c316b9 0x78c0d8451b8686)))))) (q (q (w 0x78e2a48b888363 0x22b44e381630b1e 0x1bac1f089c5133a 0xed42ea84190d02) (w 0xd0c010802d0596 0x63e047818f0c42 0x14340c780ff0645 0x63e14c814d011e)) (w 0xe861dc83a10701 0xe0453280751385 0x14360c7814d00eb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6235476935654773530676),(2,16979599447),(3,119860593524869),(4,85771907293237),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,2535593389368158013299577647177748),(10,1144053406526021704),(12,140202094542912),(13,126457260597391),(14,126034243265919892595023877),(15,140200685862964),(21,123708011692192),(26,16979255381),(28,139649050722388),(29,106390195055573522660851741),(34,8560262142083443753095),(36,113260906135695),(37,12953436212),(38,4706086072293180583723310083834012),(40,963838496421363776),(42,990910679572848773),(45,140203303690433),(50,178283314408939000453610389508),(51,139103723774005),(58,23021416393464169960567693336894791932832008683573),(60,557133470463412461817163792518),(62,876630),(65,1207024624592855044),(69,7416370328338242347144),(70,8560320685028630929541),(71,123709488275657),(72,1013430876867518665),(73,85771907268661),(74,571691990604895075436296667886447623307281),(77,871548477895258297637496496160),(78,15101075615),(79,139102516093015),(81,8438014767369149889875818354245696),(83,16711688264),(84,32038895686787773401235486),(87,1376296),(89,38690238445164649161334815),(90,12544240884268099248157),(91,12618104424505784598615),(96,106110992842804),(97,8523409194579947683904),(98,15101075577),(99,117656402206806),(100,38386103597324376085339312316298338438),(101,1843241),(102,16980385985),(103,1148544913673625793),(105,1022569908321504767206524207113),(106,556756452740108148804240733089520731463688),(107,1144052856703164537),(111,56494542842844045061542538519958290438),(113,1031441424602669108),(114,129660873218382780596396061),(115,1117016417008885846),(116,86321663205428),(118,117107988783156),(119,86321663090740),(121,117108525670452),(122,117107988668468),(123,702643465285042229),(126,1589819049121054728),(129,140204712845519),(133,1148536666665394383),(134,15504023604),(139,316950433490362762367823421469),(140,2039873),(142,136352864346199),(143,16980123700),(145,1540287703248609299),(148,1139534415481471191),(149,1062963875161890992),(151,140202632167596),(152,8228238736214193242252),(158,114852675792889672658165829),(159,871548476862200091065532547101),(160,12544348973408069525557),(161,138555176222816),(164,316948316947814208184923717661),(165,14966702223),(166,567043339114190691243065049141),(169,47189744013587044282319945255830585361),(173,1013430327111753888),(178,8449599694788474675347),(183,316950433453500798318284546068),(184,9298118361792853803060),(185,9298113844446847803421),(186,136903425425480),(195,69218862422775455957721223),(196,711654509541335070),(197,1139533865390080096),(198,871548175663803396179963928605),(199,4645219034023523983684328517320757),(201,66527433515093),(202,136354877857879),(205,954848891298914397),(206,10773348923201055662084),(207,9408956492909435781240),(208,95119098552372),(209,8302007727800557142149),(211,92919806599220),(212,125905424130100),(214,125905692565556),(215,125905155432500),(216,6530922111947993284661),(218,1026915284114505781),(220,9408969986661927780404),(221,14020102025499227365405),(227,7748786679394007250475964538011726),(229,1121513969188143188),(230,1139534965237276850),(233,314474552489441284032781615133),(234,59489605696771159777096836939048624165),(235,136350717116481),(236,8523409190730717003911),(237,27808540860936797768810504),(238,1135024766794563636),(239,886468435123296014099766976591),(241,9150553404306864480351),(242,103065280049201673126322246),(245,12953296948),(249,17614096561584327188257083269163991089),(250,316941969976585270539126882336),(251,1139528367697264668),(254,1044958820420599941),(256,8560329707622189310004),(257,12483674284),(258,138552828133500),(259,136903627808969),(260,140202632290356),(262,127006546477231),(263,38388006990260991867658271),(264,12953321524),(265,1564849),(272,138554371768461),(274,10551960975468025610271),(275,841837009926003066741801500692),(276,115457138711704186634248239),(277,108203214755541699262930991),(278,38388006895679902000087060),(279,945824880326294207709663911983),(280,124825649438156246720233486),(282,2596448046424069914591512599199773),(283,12751790132),(284,1139533865389334624),(285,38388006895680451890552864),(286,8302030241950000717958),(287,125358553669749),(290,131402243891334),(291,4095636590562067726380),(293,8377209640307959279845652187250775),(294,2596440618481344479477275785093152),(297,106113610784913),(299,12483698833),(302,139101174227089),(303,1044947826982265005),(304,4259616578595242566997593294432965046781181983),(305,2596462901704283062216482917695520),(309,3800484193329906098249),(310,65894427067769522454855813),(311,12953575596),(312,1044961022799651021),(313,1466420),(314,12013690932),(315,13872528070709252628553),(317,4706086069875033720002935811768373),(318,8458066897759923964227587458506773),(319,123703179010133),(321,2596457949944826919491481291644960),(322,11074183220),(323,97867541938228),(324,16980123769),(327,124826313813702167562477630),(329,1008911877768216629),(337,9408979014205906165812),(340,137454121795771),(341,1071986468787331217),(343,140202632241307),(344,316950433453500796119059505172),(345,1531277205459083284),(346,16711753921),(347,138554371768524),(348,12550643764),(349,16980074548),(350,70125667467950870096281735),(351,12953428020),(352,986407079945412756),(353,2596462903820124629991165715292191),(354,118211795820741),(357,69219046926241691201503365),(358,16979959860),(359,16979828788),(360,470471015927901549889426481225),(361,127007486189744),(362,1135012671697289269),(363,138551351279669),(364,4523514670462009017169062422265996),(365,1135009372222750773),(366,972895731307806868),(368,871548476862227118711013711904),(369,981900731069595794),(373,116561655111769),(374,99135754586078869688205317),(375,127555160875089),(376,140200686117036),(380,108203214782563847118823494),(383,12819202207),(385,1148539962448511135),(389,9335016377178527531072),(392,8449599695888791535749),(394,1139528367697559616),(396,80273342496835),(397,9408911453064871403718),(398,983027758704023977209119711236),(399,1044961021926613044),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(406,136352864346197),(408,128108607766600),(409,564565947767651436613084414005),(410,123708011438132),(411,1022608294040702414950687768663),(412,1008911878305341565),(413,140202833797292),(415,125909249663177),(416,38388006981253792948486175),(419,8560320698774203703348),(420,1031444175731146949),(422,136353804779609),(423,59485508650031222213458178638443257922),(424,309521886338924840862033125405),(425,4686036011203081019421),(426,586853704731496090487578239174),(432,8377249224466900419495326437269569),(434,262474421489161483201370275844),(436,63145469524914422841368397206182887501),(439,1135037413527888044),(442,711654507393851420),(443,69218419633342798776934453),(444,136902620020800),(445,1139547059529613432),(446,1035941177416278150),(447,1013428677709635731),(448,1035945575865442438),(451,126458199482487),(452,1062977069167222960),(453,85771571175457),(455,113643749955258444944179273),(460,8486529200182671515712),(461,4787215710103102958647505293967497),(462,1044961014946766885),(463,9150598488138068492316),(464,8449572668792664285318),(465,8080646798915438436405),(466,1139540461989929105),(470,12618144967897949864023),(475,15053020595190753755202),(477,112709740839044),(479,113809252466820),(481,9408974512256620175567),(482,120406322233476),(483,68010121097625910757654649),(484,14093884498192089227295),(486,2576158208575276859684587399536660),(487,106390194929471083827011616),(488,139654890217690),(490,8560302678328850587780),(491,69219305198682468769243342),(492,85837127740363340568043540),(493,86871082803233),(494,8486403099393105141824),(496,140203706245335),(497,574473095154568256077478568134),(499,1013431976379195590),(500,527425932572828993108897931316),(503,8486515701484524347494),(504,140203236532443),(506,59489605733910268203474826212166672452),(507,1013428127953821748),(508,1148555359772344495),(509,266401423508530055523232501224598052072099400678440964),(510,1044958823038181577),(511,38689205292383034510221344),(512,130568047225458517709733902),(514,9408875425917187055816),(515,8302007728900203356305),(516,1139540462057152705),(517,9408879931164470018088),(519,140202162356383),(520,7424248318090267605799171332358214),(521,871548476862200096563493675040),(522,1787969188669833225),(529,262470492148165809933201719312),(530,17114554527),(533,9150598490336890331256),(534,130568711447863357375946772),(535,15638208713),(537,7969916788280344584325),(539,9150598491986426708088),(544,316950432235930088071225311244),(545,136347294294101),(547,102762974726249779869425732),(548,13134563722822712729673),(550,140202833830081),(556,125907840344240),(558,990910129817288852),(559,12953575476),(560,12544200349672429617172),(561,864786790262145052),(562,2039861),(563,38388006895682650913808404),(564,11678228532),(568,99136381775375726545518600),(572,11007066164),(573,97868145918004),(574,1540282755513507910),(577,1540284404713701407),(581,140200283308198),(587,76169411045731338307141684),(595,8458205542812530151346862840946740),(601,107598382910852910686052425),(610,107598235323386772274618404),(612,16979968052),(614,15570960575),(617,1031422181135917108),(620,124805576818740),(621,138550210428981),(624,140204712902708),(626,8412688192242478899252),(627,7969952822025367101492),(629,316950432568012044034971533332),(631,316947712484904400320446332948),(633,106111194005532),(639,106113543577652),(645,2150173130585465956269840052797468),(646,343045836589696555742140010509199089909813),(647,9408852906269715587232),(650,1031422181739896884),(652,2576175539735679267542297307488276),(653,574473397201542202146715377717),(658,70126147096801535897665589),(660,968391031362986036),(661,9298230997419579539653),(662,125905423990836),(665,15101075613),(666,1062977070509400240),(668,117108995498036),(669,1035932379578171444),(670,105564861595701),(674,115457138711704185628008527),(678,1044962122311000230),(679,8322211925),(680,58035486799474759088373812),(683,1008912425845948444),(684,2555846082063747991168796903096350),(687,128452648447110443302420516),(692,12618104422856315822099),(695,140202430939295),(697,77078282337941882249027756),(698,17114832948),(700,4361203381411245748106015319760948),(701,1144050657679908961),(702,138551351435420),(705,999917878962176135),(706,990910679572701236),(707,137454121795636),(708,972894630654926900),(711,314474552489441279634735104029),(714,9150598488138068787264),(716,995412629462950021),(719,9408852906269715611783),(720,140200685658164),(721,990910679572783251),(722,16980123808),(724,8301823051074750234764),(731,15436906723),(733,1013430876934693071),(734,1044961022799355956),(740,314474553374984090860693209176),(741,1121514519010779269),(743,287233222201082117352451506196),(745,1130533264211607716),(748,1531292598621872157),(749,9150166094738910617687),(750,88556251396616849887117316),(752,16980123822),(753,108205022599515166208704582),(754,8560320682279046381620),(755,102762421346446116274118676),(756,74961702855364405498650744),(757,9150589484786903531640),(770,42374172700367175382335625749198282781),(773,1116972980930379841),(775,1040457422299799716),(776,125907840344228),(777,1062977069368598703),(780,316950433342788808128879845408),(781,116561118437460),(791,9408956494009484279928),(792,9150634525732254580777),(798,37783396506503287298236489),(800,38388007003775089955758153),(805,269902968788186869195566759980),(806,13208364209366677250121),(814,140201625657503),(815,1135037413527748780),(818,314470321470415540720478142508),(823,15385156583354039836717),(828,9408884439714182652111),(830,1144045712428351662),(831,1711438235534458972),(833,945824880326294207709865238575),(835,1076486767530885288),(845,869299193499607185),(848,1540298698432110662),(850,1540282755513507891),(853,316950432383517580598452715540),(857,123158188204128),(863,7416370328337436999816),(864,8523409190731657134287),(868,136353669718105),(893,14020102025498824769595),(895,115457138711701986000461855),(909,1148557008301646014),(912,1031448024021803144),(917,8191327264453851922564),(921,140202632290476),(939,1751936540138848260),(943,1751958533056086060),(944,1823994134176776196),(946,9924825742699498405954),(947,14352044320389790793794),(949,9298230997419579277484),(950,99135643847059385736527913),(953,1008926177124515936),(955,1013431976714739913),(956,1013428677710028960),(959,8265145769249180598430),(962,38388007003775639510253630),(963,139654620700759),(964,102763306749625409194074141),(965,3547417),(966,3416349),(968,3547421),(970,3547423),(972,3252517),(974,35062649212482430412857364),(975,106114684551325),(976,12953436317),(979,14942340130748496445506),(980,1819512527466643500),(981,954875284611965077),(982,129661352860747545828704270),(983,626466576952128180762808254664),(984,3416373),(988,31133566520766339901628454),(992,3547457),(993,17114579116),(995,8781442908838572581009),(1001,257518127491198472072242298888),(1002,80273342496875),(1004,14610298737421724516418),(1005,1026900988382969956),(1006,900800198816596040),(1007,954843394345042004),(1008,864771401797632064),(1009,1134987379439861884),(1013,140203706007731),(1017,3800484190580992712740),(1019,3449175),(1021,3514711),(1024,8560194582591139094664),(1026,1143994578694602878),(1027,963850593599782998),(1031,3514721),(1032,1035908187637710950),(1035,309521886043736398337828888605),(1036,3449189),(1037,3481957),(1039,309521885896220999690804895785),(1042,3481959),(1043,7896071221203576725568),(1049,1008886589873487968),(1052,972894623742074901),(1053,9408956492908697215096),(1055,657604719426961424),(1056,1139531116745236680),(1060,292188911588520834529724375060),(1066,38388006850631808615448607),(1067,9335065928324669931654),(1084,13208413748962578186278),(1090,2040033),(1091,59156568563266547544185103954687098884),(1101,1117012568181407864),(1108,117658348593286),(1118,711649014467035166),(1126,39382618891470494255621747568169001028),(1131,1148545462221480112),(1133,304565894498710824090293936201),(1136,1144036915261579422),(1138,14093884498193632993367),(1140,316950433453563853661138493513),(1143,77078319204407881946759340),(1146,990910679573217413),(1147,8449622214435878797445),(1155,106390195055573523063570461),(1161,136350113235064),(1169,123155973701728),(1182,8449599696438547423365),(1191,9371972920119111884869),(1193,9408884438062700298397),(1195,1148557009174143191),(1198,8412616104406569263134),(1205,2150170653798176453410861072367660),(1213,1035942826683719814),(1229,8296352310013491277394382894022660),(1240,8302030241949530955840),(1245,1376377),(1247,9408870925615087616175),(1249,16644571189),(1253,954873080286290009),(1255,115457138711705835902058558),(1256,136348301197342),(1257,940937193274485733610467500109),(1259,3416421),(1261,3383639),(1264,3416445),(1266,21270183535851542844599138460688384032),(1267,2596457951153199336783898911285280),(1272,1544783052847349768),(1273,1117002668415320073),(1276,3383679),(1278,38388006981251043833683999),(1281,8006751685094735937600),(1284,9150310206077084893214),(1289,1116978477548609557),(1292,8560302678878136615108),(1293,3416405),(1295,792726454156722311),(1296,3449173),(1299,16711876809),(1300,38689980096169276273737759),(1310,1116972980930379896),(1313,3514709),(1314,17114325164),(1316,85837127803393394319007764),(1318,626467785877943291241995747504),(1319,3383655),(1321,9335052421375286984858),(1323,1044947826982125741),(1325,9298185943824139460677),(1327,574473699433001609407595872390),(1329,106115624149152),(1330,1135030266232430748),(1331,314474553190431071833999204384),(1336,4686036011203080978520),(1337,14020097521897922011165),(1338,7969952819276588228756),(1339,76170886965428709299183788),(1341,8560320698775009566884),(1342,16711852233),(1343,274854729019115366590001463342),(1344,3137879),(1345,12953313437),(1346,106390084357094682296754208),(1350,314474553264218049226603929629),(1352,2596457951153752739105010686230560),(1354,106390195055573522459525152),(1355,103064763441275221303656456),(1358,1148541614803321039),(1359,126035128849273411341033549),(1361,981902929958609095),(1362,8412616123095850721344),(1363,38388006895680449608409117),(1365,2596457951153752739106110466359328),(1366,130857454665901),(1370,12618036868861905264725),(1371,3514697),(1375,1531277205324726301),(1376,1013428677844263072),(1383,14020102025498824769619),(1384,126035239624308497970798660),(1385,1139538264443338916),(1388,3481929),(1390,105563586043937),(1391,1535775853592608776),(1393,1062963873215545519),(1394,287229897655069168270947024904),(1396,3449113),(1398,138004615659676),(1400,8006751685094735937577),(1401,13208332683068834390054),(1402,316941969976567255590391824416),(1406,137454121820307),(1407,1040437078246555688),(1408,140202632265903),(1414,130857454641328),(1416,8560302678878136598664),(1417,16711950537),(1418,1035932379846656168),(1419,4543774787472993519448473048547464),(1421,12618144960200697258015),(1422,1013431976714756297),(1424,106390195055573523063545888),(1426,2040037),(1427,16711950551),(1428,2924897),(1430,12618036865563303231561),(1432,106114818818207),(1433,8449599694789079015572),(1435,8117540287063193264261),(1438,1139538262832316561),(1439,136353871331448),(1440,140202833731774),(1441,2150128559605231334346751075393563),(1443,16711950549),(1444,2040039),(1446,14362591365),(1449,1008892084880941089),(1450,8744801640962185265288),(1451,3121509),(1452,13171551798108588245100),(1454,8449581680390569533588),(1456,10330573013988818427912),(1458,16711868629),(1466,871548476862213607912533917727),(1467,140200686010534),(1471,140204511650014),(1476,136353871233054),(1483,16040476847),(1484,139104932593728),(1491,871548477969045275582340005917),(1492,8301827554674377588872),(1494,77077839584549018143350918),(1496,38388006855147505152696351),(1497,14020097521899197399105),(1498,316951037731911640797694902301),(1500,140203706032305),(1504,981897982156210240),(1505,12101519022650443767849),(1507,118210385412126),(1508,14130629332913497563162),(1512,99135754527527676485877801),(1515,119688268305299409180672066),(1518,138552894587004),(1519,1139536613296603300),(1522,1148545463832150192),(1523,107598678076773038438522948),(1525,114852675792889672658362413),(1526,108312969494662),(1527,12101532540045925842961),(1531,1135012667871666273),(1533,623989487689483388551901184148),(1541,1148548762098712766),(1547,314474553190431071833998753823),(1548,1117012568382709880),(1556,16711934167),(1557,31133566511758590756855849),(1561,122408425186410819356295234),(1565,139104060407987),(1569,954875284611965093),(1574,9150346260715983110264),(1576,125907236135081),(1577,115457138711705835902189662),(1579,140204511314095),(1580,140204712829133),(1581,7674633752569565028492),(1585,314474553190431069631217393693),(1587,107599010100150317097787465),(1588,136352864411737),(1589,1067478469435760772),(1590,1139538264174731440),(1599,309521583664748079435978833952),(1602,2596457950247058374395138585329696),(1605,8560262141533687939208),(1606,12987084341976450539537),(1610,139105000005852),(1615,140200685994144),(1620,12618036868861905264713),(1621,15237474527328661594185),(1623,37480722203628425615786021),(1626,17114833089),(1629,434217),(1631,107603142224867673034735652),(1633,21270183525948022124474214741223071776),(1636,1148541614467653792),(1638,74960817064825511073480744),(1640,255046177048825345263880806473),(1641,1139534415213011077),(1642,12618104421207048380447),(1643,52896666541324006669254792),(1644,115457138711705834291388478),(1645,9408852908468268695711),(1647,2040009),(1651,9408852908469007302810),(1654,1139534415213011092),(1656,16711868617),(1659,129757943029936),(1663,14020102025499227496493),(1664,569519521424225367597751271558),(1665,9335083944373252595860),(1675,1144031963700273247),(1676,591805464962424588981524570308),(1678,14020102025498287898677),(1680,7261830582517546880698291272876038),(1683,126035239624311246749868100),(1691,2039977),(1694,1139534415213011140),(1695,945889557894546081318735372319),(1698,1022438075987951764),(1700,136904567357609),(1701,16712015912),(1703,19948973304261589441044484),(1706,1071984268623061157),(1708,262470492037476332790507159556),(1711,136353669652553),(1712,139653412757623),(1723,1121519466880598216),(1726,140204511576257),(1731,13355860100),(1736,1121519466746282071),(1737,991273),(1740,1044948926493753519),(1741,1008912427725357108),(1744,1135026966690889852),(1748,107598678058758090038738980),(1753,8301998718401944019081),(1756,70126147164368727669645445),(1759,7261830582517546880699940540317702),(1765,1139547058119573532),(1766,1008892084881104917),(1767,711654508736004117),(1769,106114818867366),(1770,1144000075715485717),(1771,109960827576452),(1772,716158111652544540),(1777,9335169515514951745656),(1786,1139531116745236676),(1789,1026935627428962436),(1796,16644374581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb421b80c90099 0x5341d086210a1a 0x1a4a064c18f0532 0x103452f8d550362) (w 0x378c0338c19005a 0x3246fa8d030c9e 0x263c0a686210686 0x1d2064c18f0532)) (q (w 0xd0c064860f17be 0x1d653e818f029a 0x1ac19f87210a61 0x2d74681827b0d76) (w 0x1d400180090746 0x3da004c6210686 0x11d435d84531b72 0x18841a1800908da))) (q (q (w 0x1ac645800a8013 0x11442928325067e 0x11b449e85a30d76 0x1d600486210686) (w 0x14941928427030d 0x18841a1845305c6 0x2c21382bc8193 0x29f414c8a3c81ef)) (q (w 0x3dc0648b5d01d6 0x2403a85270a2e 0xb2a075c3430c42 0x1d428b80eb0a36) (w 0x2631083430012 0xb8c07b8347077d 0x29d45ae82c10d76 0x242c4862101e6)))) (q (q (q (w 0x10ec02640758686 0xefc19283ab08da 0x162431083230776 0x13603a83430012) (w 0x11607b84310089 0x1d61a386bb09cd 0x1d41a180450099 0x361a026c6210012)) (q (w 0x242c4862100ea 0x1d044d040eb8686 0x1d344e440f7933e 0xec207bc0f70e8e) (w 0x1341e280eb0082 0x1884004858900ea 0xbc439e40098686 0x176c3a88039127e))) (q (q (w 0x13407e8592809b 0x263c0b1805f093e 0x27144ce88891212 0xa640d44075915a) (w 0x2d542ea40eb9376 0x26ec1d4862101d6 0xb8a07ec0090686 0x11620a6c45308a2)) (q (w 0x1041d7418784ca 0x194c0d685d4831f 0x9ee0798d448363 0x26ea064c4510191) (w 0x14dc60542bd8a5a 0x63e027818e8583 0x273a165c6210686 0xa6415e42e39a2e))))) (q (q (q (q (w 0xbfc1718038857b 0xc9a171c2df148a 0x3d40758a7b031e 0x3f414c82bd01da) (w 0x22a2075c6210686 0x3f623c831f1226 0x1af40c7c0ed050d 0xaf418f8a3c857b)) (q (w 0x2426580eb0596 0x11e215ec62114f6 0x1e2c165c10f01a2 0x12442a085911026) (w 0x1ce2178c05f02d6 0xbc4484431f948a 0x271c07e85db143e 0x1a343408889063e))) (q (q (w 0xaf420c843d0752 0x267453d85d50d6a 0x132c075898f098e 0x18840d88009097a) (w 0xeb414140fd8686 0x5340ca834307d2 0x20244ed8431084e 0x10f4444816b0b22)) (q (w 0x26742a084190bb6 0x43425e898f098e 0x2424880eb0996 0x14ec0e48dd28507) (w 0xb8c1418af104e6 0x15042c8880913f2 0x18840d884910bb6 0x263c08681950686)))) (q (q (q (w 0x26740b58419097a 0x242421e8889098e 0x3ac26580fd0352 0x72622d83830012) (w 0x24fa13dc51704f5 0x20ec3028183003e 0x22b428087c30a6e 0x26740e489c704f6)) (q (w 0xd0c31081b1098e 0x12f44c7810d032a 0x3ac60c8431087a 0x161a0e4c0090996) (w 0x22b4280807509d2 0x116c38780d101e6 0x278433f4075933a 0x17ac02685931016))) (q (q (w 0x1a0403a8b3309da 0x5ac0e485cd0c86 0x109c60c8889029a 0x124420c843d0862) (w 0x263c263899d08b6 0x2425e84cb01d6 0x6a41a186210362 0x6a40eb404d81fa)) (q (w 0x2426580eb01fa 0x150412689e480eb 0x14040b185db0dee 0x1a1c5dc8696829b) (w 0x117c456814d138e 0x190c03a893f03d6 0x124431083430b9a 0x3f40d484c7133a)))))) (q (q (q (q (q (w 0x263c086819504e6 0x2426584bd01d6 0x9543494075809a 0x43422f853b0d0e) (w 0x1d42e28af104e6 0x188422d8383009a 0x132c07e81a91212 0x2cca026c0eb0012)) (q (w 0x184c2644075850a 0x1d46f1842701fb 0x193c5ef85cd0d76 0x18841a1804d138a) (w 0x13600484cb01d6 0x378c21384091385 0x2426580eb0c9e 0x61c3434075809a))) (q (q (w 0x1ccc3bf883b0e72 0xb6c53382a7138e 0x4840b18a6505ae 0x1b3c276898f133a) (w 0x19dc349414d938a 0x226c4e187a104aa 0x22b428b85271832 0x1af42da85c5029a)) (q (w 0x12f426384910c42 0x2426580eb00ea 0x36620a6c217009a 0x145c44d87a104aa) (w 0x61c15482da830f 0x18840a6833f1386 0x132c075807508d6 0x53610b804d0012)))) (q (q (q (w 0xcfc298818705a9 0x1ad427183d10e12 0x131c3108217029a 0x2426580eb00ea) (w 0x1ccc4e3414d809a 0x14c40b184df14ce 0x13b44ce8187115a 0xb042c64187938a)) (q (w 0x226c4e3880f0ce6 0x145c1538a6710ba 0xb543a8816d1a3a 0x194c0c38a0305ae) (w 0x184453d85d50c86 0x12443108343029a 0x131c4ce845b0706 0x1b3c27684bd131e))) (q (q (w 0x132c0758075138a 0x270a03ac04d0012 0x53602680090996 0x9bc18b812d0125) (w 0x1d422c80c91666 0x6ac1a18c51009a 0x132c704814d04ca 0x132064c04d0012)) (q (w 0x61e00484cb1c12 0xa3404681651899 0x24265826f06ee 0x351435e804d01d6) (w 0x1754329807514f6 0x99431083430192 0x1bfa004c14d030e 0x1b3428c404d8a92))))) (q (q (q (q (w 0x2a8c339831a80eb 0x25b4654898e811b 0x3ae2ad889a8193 0x257a0a6c6e31abd) (w 0x26920a6c14d0962 0x7da0b2c9690892 0xf42384187968e 0x157c3f64037806e)) (q (w 0x1b442f3832f0bf2 0x7263cd8dbe807b 0xe3a0ebc02105b9 0x17e425941f78942) (w 0x66c0b988ae849b 0x17b45d685ee82e7 0x9ee69b80ae8337 0x4644998465023d))) (q (q (w 0xa165e4872e8507 0x2ba00cc0191325 0x8043ed41f183e2 0x18243018811015e) (w 0x29c2100c5f50bfa 0x12b40f5800f0a0e 0x99405742a78402 0x6a60d480ae84cb)) (q (w 0x2ba154c3830181 0x17fc0c942bd9a92 0x7b60f680ae8583 0xb562ef838517cd) (w 0x305a16bca63015d 0x36c15842db8d9a 0x15dc2cc81308563 0x9cc2be8b148263)))) (q (q (q (w 0xb8e263837e85bb 0xdd2178c53705a1 0x55c462431b82c2 0x574447432582da) (w 0x5b45a9415d82ce 0xd0e0b6887e867f 0x11a40118cd70519 0x11ec143808505fe)) (q (w 0xd0c0b6892301de 0x53c139832502d2 0x28404285a8864b 0x244c58980788687) (w 0x4040de82330686 0x9cc182828d0142 0x2214467407988d2 0x286192829f02ae))) (q (q (w 0x2820abc157119d 0xa7c0a7832500f2 0x2d1c3f981ca80f3 0x22040c88b1310f6) (w 0x220c07784d308f2 0x3ec5a4887d107e 0xf6c44481050202 0xa7c139807902d2)) (q (w 0x5844564079864a 0x1e4080831a8143 0x21c0108ba882d3 0x15f417f85510426) (w 0x2d24186827305ba 0x4140c38d371bb2 0xa7c05081610716 0x1e418d833f02d2))))))) (q (q (q (q (q (q (w 0x5dc66d4079829e 0x58630b89ba8143 0x226a0b4c62d015d 0xeec1e2829908ca) (w 0x47c3f04177877e 0x34dc057829b030f 0x176a119c7e302ee 0x17642a742dd8e8e)) (q (w 0x5060a0854e8637 0x7da116c22d0a9d 0xbec62b41f78db6 0xa8e00482a285f7) (w 0x153a129c17904a5 0x126c1ff432589d6 0xd0e233854e867f 0x153a117c6df045d))) (q (q (w 0x9cc6e940b38166 0xdb636f8682868f 0x104a113c6cd044d 0x14040c643758936) (w 0xdde36185c8831b 0x15e21bfc08f1499 0x12542e743858642 0xe8631a8a7e8717)) (q (w 0xb0a1d1c6330c95 0x3c409842c38ea2 0xea62fb84108263 0x3f2131c6df04c5) (w 0x124c07240fd8e46 0x1d0c0dd885d088a 0x9f2072c54f0dee 0x1b84135824d0e22)))) (q (q (q (w 0x75405780010b66 0x5943fc882515b2 0x36a41c583830b72 0x125459687f513ae) (w 0x153c36685f9088a 0x9640574001865e 0x6ee12d80ae82cb 0x2ba0d0c1a1015d)) (q (w 0x189405741d5849e 0x96631180ae849f 0x2ba12dc627015d 0x1874057426b8c2e) (w 0x99e13380ae84fb 0x2ba0f0c1e1015d 0x1cc057425184a2 0x1b603680ae80e7))) (q (q (w 0x2ba035c06b015d 0x6f405741a7834e 0x6fe0df80ae837b 0x2ba0e0c1c1015d) (w 0x69405741c5838a 0x6ae0d580ae834b 0x2ba038c071015d 0x7a405741c38386)) (q (w 0x79e0f380ae83d3 0x73a057c1ef015d 0x7440d941cf83a2 0x74636e82608367) (w 0x1f8c0c382330c15 0x6a42e8418782ee 0x8ce13280ae83df 0x17ba130cb251479))))) (q (q (q (q (w 0x3043f0438b838a 0x20021d6c29f0532 0x1f821d8c16900e6 0xa7c3f043bb8386) (w 0xf163f5828c877f 0x1bca0f7c25903dd 0x9ec51e43d19a96 0x2c9400087da87b7)) (q (w 0x2d244088b130fba 0xe0c26783d087d3 0xf461f4845b08ee 0x30ac3ed861f0de1) (w 0x20441c184cf07a2 0x13e422d84771692 0xf460c383e91066 0xf461e88cdf0fb9))) (q (q (w 0x4221f4c6cb14cd 0x201410483ff828e 0x8440b1850107d2 0x4643f081eb001e) (w 0x11dc0c38b250fb6 0x5dc5a38833093e 0xf4651e83d10fbe 0x3e21f4c1051179)) (q (w 0x13140c8828703d6 0xd8c06f87ed1036 0x2f0c3b6841b083e 0x12ac19784a70f9a) (w 0x17ec3ea87df0d9a 0x2d2440887db0b66 0x29c0c3838504e6 0x2c9c419829b0fc2)))) (q (q (q (w 0xf6c1e88177100e 0x28f45b28a3d04c2 0x1f7207cc3d1100e 0x12c425c87df011e) (w 0x165c108426181f2 0x113c25d846d0e56 0x3e414f87e10642 0x141c0ed43d182ee)) (q (w 0x20fc007806101b6 0x1f840c3817f02fa 0xf443ef832f053e 0xa840f787db075a) (w 0xc9c0bb80f904c2 0xa9c40241db8642 0x1f7c0ed802b05ee 0xeb414f87e107a2))) (q (q (w 0xae07c8177030e 0x5dc0a881eb001d 0x3e41df802b07d2 0xae14f80f8801f) (w 0x31fc40285370411 0x1f841d68201182e 0x41445e81590056 0x61c0bb83850d86)) (q (w 0x3e40078833096e 0x5be068816e8057 0x9ac19383230715 0x112c4cd883683b7) (w 0x293c252834f0752 0x48e4ed812306be 0xf0c1c084c71431 0x20cc04e88bc8403)))))) (q (q (q (q (q (w 0x77c09186411636 0x2adc633839505da 0x275c4ed8a4f01a6 0xc6442288431096) (w 0x1f8430184a5030e 0xd7c3ed85b3053e 0xeb415081db1022 0x48e015880701f2)) (q (w 0x1d3441983350211 0xa7c3f0812303ee 0x5dc0c387db075a 0x48e015880701f2) (w 0x5dc09182a103dd 0x48e07c8321064e 0x214133817b1751 0xa7c0ee8940810b))) (q (q (w 0x3fc01541778532 0x29220bdc0230057 0x7c20c3c8ad1426 0x94410141db8376) (w 0xd3465441df8376 0x3aa0f7c96d131e 0x7145bb40eb8ac2 0x99412c869884c3)) (q (w 0x2ea153c4350ca2 0xcda01fc0bf007e 0x162441940bf838a 0x258c08382990a52) (w 0x261425889750972 0xb1424884a5096e 0x12944c284b912c6 0xb1625b84b112ea)))) (q (q (q (w 0x2ba18cc599166d 0x10e405c43218386 0xc9e13381f08647 0xcd62b687071af9) (w 0x258c25c8b651339 0xe162488a26869f 0xb144ce434f869e 0x23d404942c5869e)) (q (w 0x128c1c289628127 0xb144c284a5133a 0x26745138962858b 0xb144ba84b1095e) (w 0x41c07c42c58922 0x3d42e58478869f 0x9601281d6870b 0x11e20ebc1bb03d1))) (q (q (w 0x9ac05743958352 0x1040f343bf838a 0xa7c08c899c87a3 0xa3410981e88233) (w 0xc9e036832687b7 0xbe4629822b12d5 0x1b742d986650e5a 0x65c2df422b8dee)) (q (w 0x191c5ac86cf0c8e 0x12141d741978d9e 0x100c09543b5876a 0x12c0de83468257) (w 0xfa614c8347857e 0xf7c1fc44038542 0x1c0432a87250992 0x1dcc2b684e087bf))))) (q (q (q (q (w 0x8e4081829307be 0x1d3c3a4899f1342 0xf82149c403126a 0xf7c2648bc10cea) (w 0xfe614c8cb50206 0x7860f0848b03bd 0xed60b480710769 0x9346d483f5195d)) (q (w 0x9cc0e644038b66 0x141fc80c68813 0x8ca208c2930ea6 0x104e03581690386) (w 0x10c10181a103e1 0x1040574043837e 0x109e5fb82650386 0x1040f382170369))) (q (q (w 0xc08381dd0386 0x2fdc213825904ca 0xa5c2d040038e9a 0xa4c208800317ee) (w 0x15b42438bfa8007 0x235c26b810a852f 0x2f941f08b0d1b42 0x814132866d04d6)) (q (w 0x19cc0858696884f 0x2afc14c84f28217 0x296c126881d1486 0x25bc32186511356) (w 0x11460d081e88893 0x2c3433a82990095 0x135c202810b1b42 0x116c213820504ca)))) (q (q (q (w 0xed45ee410b8dc6 0x10c4399869907ca 0x8121dac26514ae 0x368219ac45b066a) (w 0x116c1028335076a 0x42e085826511ae 0x13ca19ac5710411 0xed63e68a1b157e)) (q (w 0x10e434a86750095 0x11241da8bef1116 0x26d413283351b42 0x116c102840512de) (w 0x5a452d84d70532 0x109c08585f504b2 0xf12085c6e308b6 0x1cca19ac675037a))) (q (q (w 0x113c0f582bf052e 0x260414c817103ba 0xa84001874d0216 0xe149841117ee) (w 0x250a085c1070245 0xc07b87530512 0x1532001c2930e8e 0xe2207bc26b0382)) (q (w 0x34007417182d2 0x148428880070016 0x2b4c6368c42801f 0xab435a81df0b9a) (w 0xa2612c864f192a 0x2adc20184f7088d 0x212c50d89d7149e 0x1a5a149c8451086)))))))) (q (q (q (q (q (q (q (w 0x17c42d88691119a 0x70433880f704a2 0x94433e41c184d6 0x32c0b481710d1e) (w 0xab6066893082e3 0x255c12182990991 0x1406382438e36 0x32c14443898006)) (q (w 0x94457142898006 0x7345e086550542 0xa7c00280c704e6 0x275c12641cd8992) (w 0x1c941cb86430f9a 0x2f0443b870300c2 0x73420c8435087e 0x17f4001829f055a))) (q (q (w 0x1a5431881de839b 0x90420b43b58d1e 0x6f4139828d0912 0x10a42dd86770196) (w 0x24dc55281cd0ac2 0xa6426482890b6e 0x14063892f1272 0x534001829f055a)) (q (w 0xed20a6c003019a 0x1c8c15d84c90cee 0x73412c80fc839b 0x10a437182990196) (w 0x14063814d001e 0x32c0e040fd8006 0x43449b8aa50c06 0x24bc25682990992)))) (q (q (q (w 0xc14f82ad0d8e 0x3f600180cd01fa 0x19540b880c31639 0x244094829f1782) (w 0x10ec00280c70982 0x3341c4800301fa 0x5a41fe40918006 0x31c07e800f0542)) (q (w 0x3e0488003000a 0x19f429e84e50215 0x1c940968705076a 0x31ac6fd8c590ef2) (w 0x1b8c2dd83490f5e 0x23c28e8ced089e 0x12ec0948d3d19a6 0xc00280c7001e))) (q (q (w 0x95c0b08b3c8123 0x1c9438287af0302 0x33b42d7812d18d6 0xd246fd85a70aca) (w 0x4a422780910d82 0x12ec69e8cd3011e 0x14063800f0a3a 0x3e00180cd0006)) (q (w 0x96432981bb0d31 0xc06587c30123 0x158c07ec00f01ae 0x42e001800f01ae) (w 0x45400b87650105 0x36c041c125024e 0xfd46338da917ce 0x1e445278ad91036))))) (q (q (q (q (w 0x2b43f887e70fda 0x4842838181016a 0x118c2d9814f0d9a 0x4143e188b903f2) (w 0x24ac00180d70ac6 0x12b400789411276 0x2a9449b85fd0db2 0x35c2b185ab0216)) (q (w 0x24bc14c800f0006 0x1af43d582868217 0x4b60d685bd0362 0x1c4c1b1835b01bd) (w 0x2a7c5278be705f2 0x1f343e58a1b13ae 0x4b45528937072e 0x19d434282af0406))) (q (q (w 0xf840308ce70cc2 0x10fc5e0887708aa 0x42c20c8429086a 0x12b436c85fd0532) (w 0x24bc4a089390d9a 0x158c14f89311276 0x18600780d70006 0x42e12c81a90ba9)) (q (w 0x49400b811507f5 0x206c1fa8da9024e 0x1fb43c88a4f15b2 0x1b3423087f10fce) (w 0x167c680412d8b66 0x206c633414d8ac6 0x2d40a887ed025a 0x118a096c5b301b6)))) (q (q (q (w 0x4b449b416183f2 0x24bc49d892b154a 0x10d43d581b0825b 0x4b407e825908f2) (w 0x1f0c45c81a102c2 0x35c2b180cb020a 0x12b400789410006 0x24bc2fe86d91262)) (q (w 0xdc1b18878825b 0x16cc54f83f501be 0x1b3449d8aa5126e 0x24bc2fe86d9095a) (w 0xa6409640379436 0x184276829f1272 0x158c21d80fc80c3 0x3f6007800301ae))) (q (q (w 0x14ac230866103c9 0x48c0388b110652 0xdcc44b80db01fe 0xf0c1f189b106ae) (w 0x13b421d84c102d2 0xc06b8563163a 0x24c425886d9001e 0xc07e80cb126e)) (q (w 0x18414f89390dce 0x8143a7859480c3 0x3c00186e300c2 0x95c576812a80c3) (w 0x143c5a081450302 0x1cdc3848a9d0a3e 0x113c0a683e7081a 0x158c030808f0976)))))) (q (q (q (q (q (w 0x3f600780d70006 0x3b409183bb07a1 0x11ec0dd81a101ea 0x1f0c14c82730196) (w 0x35c14f80610006 0x1944085412d801e 0x19641da41458692 0xb443308301148a)) (q (w 0x32c0a289370c9a 0x1fe4412829904e6 0x15745e0847d086a 0xd7c09685370ace) (w 0x129414f892f1272 0x3c06b86e30006 0x31e07e80c700c2 0x2426380450401))) (q (q (w 0x15745e0833d085e 0x31c14f812d0ace 0x35c001806101fa 0x2ab42b94045801e) (w 0x102a030c66d17ca 0x11406b80030196 0xc7a063c29f001e 0x19b41358aad00c2)) (q (w 0x31c2b38bc1086a 0x35c02283f1053e 0xc065800f0006 0x1160108076801f) (w 0xf9c39e840d0299 0x31e2b1844f0976 0x48a021c04303d1 0x1e006800b000e)))) (q (q (q (w 0x12ec560815b0ef2 0x3c06280028017 0x85410d81f08007 0x3e4e582c4801b) (w 0x24c206bc1a7050d 0xca469340fd904e 0x4b612c81a90bca 0x24e42fe83f901f9)) (q (w 0x4b20a2c29f125e 0x4b627c800302de 0x250427c80370532 0x212c5278ab7028a) (w 0x17f413b88451086 0xa7c4988939125e 0x3e359800f0006 0x165201bc36301bd))) (q (q (w 0x58206fc6e30486 0x17f425682990562 0x24e419d892f0006 0x24c42ca80df1282) (w 0x3e371800f053e 0x37e17b83350f41 0xb12007c3e9001d 0x78430841458952)) (q (w 0x2d042ae83c708b2 0x10ec0488a450f86 0x16dc204800682c3 0x40e08182a307be) (w 0xeb20b7c1a103b5 0xd5c1d780ff00e2 0x1e9c19488350752 0x10644e985471a4e))))) (q (q (q (q (w 0x4b454a8a85126e 0x2dd40b481031282 0x2784527880f02b2 0x2114421884b1436) (w 0x41c08286e91172 0x24ac49c89350db2 0x1c9c001807d053e 0x1b1c14c800f0706)) (q (w 0x3f2096c1450326 0x4b60968171853e 0x6b614c8103001d 0x361c11e83270301) (w 0x10ec0b483c307c6 0xcec07f81a10122 0x2c746648107020a 0x6b426085630876))) (q (q (w 0x1a0d6c00f0532 0x13042918513011a 0xeb2046c563163a 0x3fc0c081a1064e) (w 0x23408381050676 0x6b4096408d9992 0xf6c0de8468825b 0x6b6139825b0352)) (q (w 0x89a096c12d02e1 0x13e450d89e1159e 0x108c05882ca82e3 0x2c8454a854707a6) (w 0x49408a81711016 0x1104216878b0f22 0x22e444b8add01a2 0x6a408281ad072a)))) (q (q (q (w 0x24d44a0839909f2 0x40c14f892b1276 0x3c1c18003028a 0x23409686c70532) (w 0x17d414c800f0706 0x2c4211408d825a 0x14fc4058a9507a6 0x13bc0b8844115ca)) (q (w 0xe54068884915ba 0x111427c81ad112e 0x24cc49a89410732 0xa7c495893b062a) (w 0x3c1c18003028a 0xe1c09686c70532 0x5844c34103811a 0x40c13f83ef0bee))) (q (q (w 0x236007812d011a 0x40e145821303cd 0x1e82046c08d0c35 0x4b60be831703aa) (w 0x194c0f8839b0ba9 0x15b422a8733034a 0x99446b8459000e 0x295c003416182d2)) (q (w 0x235c17e840f0ade 0x2e41108698834b 0x2ac0c1843d00e6 0x99446b81a502c2) (w 0xa6415440ab82d2 0x3e007808d02c3 0x18433c8435000d 0xfc42b18b7f0d6a))))))) (q (q (q (q (q (q (w 0x98435e838a80c3 0x234027819a811b 0x13e13086bd038a 0xc0452281df08a1) (w 0x9ac13981c5051a 0xa840078299011b 0x1cec3838006801f 0xc420cdc5631682)) (q (w 0x3d406b40f181e2 0x9cc08380ff0246 0x18206bc00f0532 0x1b405c406184d6) (w 0x2440c08333010e 0x291418482f703be 0x6c063800b0602 0x147c1f3859f12f6))) (q (q (w 0x113c030814d153a 0x35a00dc4bb011e 0x121c47a40618542 0x21e22780ff0246) (w 0x57444b81551171 0x5600a892e811f 0x1ad433b8271000d 0x1bb2003c6990d22)) (q (w 0x24c23740c7849e 0x24d427c89408127 0x1a0a6c93101af 0x43a003cc950c9e) (w 0xb2449f41558f06 0x1c0c003415d8522 0x17841328c9504b2 0xa405280b8800f)))) (q (q (q (w 0x8cc0f3889b0d16 0x30ec529806d0caa 0xa34043811b01f2 0x6f40c1810701fe) (w 0x7fc2d2810504de 0x57416385e104ca 0xa4449f84ed052a 0x372a043c44f08ca)) (q (w 0x2674043897f09f6 0x21e1488465127e 0x8aa052c0f1167d 0x16cc2fc86ff032e) (w 0x27e452786f70dba 0xefc01181e881e3 0x3c44d9826b038a 0x94c4448c8d1012))) (q (q (w 0x9943a189551372 0x414467896d167e 0x104c09140f19352 0x267407884bd166e) (w 0x27144bf80a501fe 0xa4449f84ed03c6 0x140445684f109fa 0xa544ce89c509f2)) (q (w 0x24fa052c465010e 0x1404456829101be 0x271c4ce8087138a 0x21e14a8465014a) (w 0x2962ad856107ad 0x25fc25d844f0125 0x271427688ad0a0e 0xa4449f8087019a))))) (q (q (q (q (w 0xa4449f80870a66 0x1e7c0b2826e8127 0x21c593809281e3 0x193c67b8de2810f) (w 0x1e132800704b2 0x11746f187230749 0x6f40f3802d0062 0x2cfc03682650bc2)) (q (w 0x64401e89a8805b 0x1b405781e704b2 0x25b42f08b3f037a 0xb44bf89b3133a) (w 0x169413281050306 0x8cc0de85e0805b 0xb4018c16900e6 0xb62d281050306))) (q (q (w 0x52c21c80890171 0xc8c44d4073833e 0x1c1c10e8673048a 0x1cc6be87330e7a) (w 0x136c0c18b3f00da 0x271c64f810705ee 0x99408288cf154e 0x3644ce802d138a)) (q (w 0x108a039c087115a 0x151408a83d302a6 0x27e41748125024e 0x214c2c78a8d0f22) (w 0x1bdc36e854910be 0x2aa044c74314e6 0x2244e38c9f09b6 0x12d42098105119e)))) (q (q (q (w 0xb44e2807318d2 0x25544dc80871366 0x3644ce816304ca 0x41c0bd402d915a) (w 0x7141df807383d2 0xb6132802d04d6 0x21c60b40898592 0x41446781590d9e)) (q (w 0x9b2049c0df138e 0x1c41a283c106d6 0x31a43648b3f0632 0x2244e280930922) (w 0xa544e1899d005a 0x10dc21585ae805b 0x5fc25d840702b6 0x6ac01281f08113))) (q (q (w 0x7140fe402584b2 0x17e4115409384d6 0x944d480931366 0x2cfc25d89551372) (w 0x224444807f0102 0x27e4527896d04ca 0x454089812710a6 0x217c3c88151024a)) (q (w 0x271436786f70e32 0x233c04380d9019a 0x24fc29988ad013a 0x199c1184089805a) (w 0x6dc17482290132 0x7a43af87570ece 0x1a8c19582590f2e 0x64400b820b033a)))))) (q (q (q (q (q (w 0x1aac3c484611352 0x2244bf8d5f016a 0x49c08981150222 0x2744678151024a) (w 0x21643c889f91442 0x21c38c885f10a6 0x99436789551372 0x14cc45680d912da)) (q (w 0x24fc06689c50dee 0x10742004017805a 0x914155408986ba 0x87410f803f0176) (w 0x5fc18b82f504de 0xadc095403f887e 0x94049837d0772 0x9941f38583167e))) (q (q (w 0x9625d844f019a 0x1ea45a180890ec1 0xba409a811100fe 0x494093872905ce) (w 0x2ba43c6801d012a 0xb5200ec7830f16 0x214c42c8a4f1032 0x79c32181b70e3a)) (q (w 0xd2c013802107da 0x17e459f80550346 0x21c4d986dd0b66 0x12ec37b896d0d9e) (w 0x24c03b4027805a 0x43a02ac3bf020e 0x26a402a8027003a 0x3ac2ce80a50796)))) (q (q (q (w 0x2c01285370bd2 0x25b44aa89b9010e 0x27cc06689c501b2 0x99401f888902be) (w 0x233c00b8533115a 0x2e016893f013a 0xa04230839d0e39 0x1ac43d88a1b13c2)) (q (w 0x1b3c0878ae50f06 0x2b7c05a401784b2 0x5c012c9a9003b 0x1bdc005897f1abe) (w 0x271406c896d010e 0x22240af89f3019a 0x14cc4568265007e 0x92005c02d127e))) (q (q (w 0x66c4bf8d5f054e 0x271c2b182f70036 0x22244f9815f0016 0x14cc45680d9007e) (w 0x994016808712da 0x2fb4588400b927e 0x5a4091807103e2 0x104c00dc0ff002f)) (q (w 0x24fc132800b0982 0xdfa005c295005a 0x13040948c6d1546 0x2e148800a804b) (w 0x1182013c7511389 0x3c4096402d952e 0xbbc2c5405582fa 0x32ec13d800a80ef))))) (q (q (q (q (w 0x22244f98b608017 0x22624f824a810f 0x335466c822f0151 0x2562a589db13f2) (w 0x2bd4210825d1111 0x263c002834d12da 0x266066899d0016 0x271c32e8c591135)) (q (w 0x21040b180990a82 0xb244ce84d5115a 0x24fc005898f019a 0x1e840de87c68133) (w 0x22243308269052a 0x20244348c8d18a6 0x45c4ed87fb115a 0xd3449f85410192))) (q (q (w 0x2644e286f7032a 0x2c4c789b306be 0x2744ce40a592da 0x271c49f80a50153) (w 0x29416e80a8814b 0x2c4c7893f138e 0x14fc1d1871c814b 0x2dc06486a100fe)) (q (w 0x27844ed85f9024e 0x1e0c3c087d30f1a 0x22244f980870842 0x263c1af834d12aa) (w 0x2ae0b1850112da 0x2c05582690d35 0x226c1e582fd0d9e 0x2ae06c865d084a)))) (q (q (q (w 0x197421b84350141 0x2ac54188ac8143 0x109444d80a1133a 0x2644e280a50cba) (w 0x263c4d9819506be 0x266005896d127e 0x4040f480230245 0x9940e2826b077e)) (q (w 0x24fc04c80fb052a 0x16c14a826a8133 0x1e741a189b3138e 0x153c07086d509f2) (w 0xb5a050c00b131e 0xbd40508a09052a 0x4cc49f809912fe 0x1c4119409992da))) (q (q (w 0x178448980a1837a 0xb62052c169127e 0xfac18183ab01f6 0x226c34c825f067a) (w 0x19742b783811832 0x136c2808a67138e 0x263c16b80a5138a 0x9940b482f50016)) (q (w 0x26a4369893f0826 0x22b40b188ad0012 0x2c4c7849f0132 0x1e840508122814b) (w 0x104c0b480a501f6 0xd52050c099127e 0x306444d869908b2 0x271c32e856f0702))))))))) (q (q (q (q (q (q (q (q (w 0xbd44c788ad01ca 0x1344541800b12fe 0x5a413284130142 0x160449f80990016) (w 0x1c448940a1852a 0x28414a8265077e 0x24fc0548099127e 0x1e9c1c681c88133)) (q (w 0xcfc57a81491352 0x25540028007027e 0x3562003c35f1372 0x45408883d30836) (w 0x140409281270b16 0x15c02e8007138a 0x26e44aa80d9021e 0x150c0ac849f127e))) (q (q (w 0x2c4c78099119e 0x162c41c8390800f 0x22244f98421021e 0x94c456405d92da) (w 0xa544bf893f000e 0x20240a0897f00ba 0x1e4450d8ad9104a 0x1fd43fc89db0f16)) (q (w 0x6541af81ef0ffa 0x150c0ac849f1366 0x25b44c78099119e 0x1e005858109aa) (w 0x20d418e8a81038d 0x43c3d387d901ba 0x214c3c0880906d2 0xb74125833f0c32)))) (q (q (q (w 0x271c3c380530dee 0x9ac0e2804f077e 0x24fc4dc895504ca 0x233c2a18159093e) (w 0x1b3c2eb896d0132 0x263c0038067138a 0x60a003c2950016 0x271416485a50062)) (q (w 0x1dc38e4031927e 0xa02027c6cf0a02 0x26e41e783650332 0x176367800b131e) (w 0xb7403bc953138d 0x263c2a1805c8143 0xf3c1b280dd0016 0x1aa402788ad0142))) (q (q (w 0x1a9466a856908fe 0x27844ed88130906 0x1e0c3c0878b0f62 0x150c0ac849f1372) (w 0x26cc1328169119e 0xc449f898f032a 0x2c04c8581000e 0xd140da404f9352)) (q (w 0x7c40c182170762 0x43c4e38053193e 0x127c45680d903a6 0x263c467854302b2) (w 0xc449f826502d2 0x2400580990b02 0x86435f405d800e 0x7c444481b502f2))))) (q (q (q (q (w 0x374087805300b2 0x2844f383650022 0x11fc1ab86a900ba 0x26e42418cd50ad2) (w 0x233c2a18159093e 0x6544d9826502d2 0x1604018893f131e 0x13c4d4800b0132)) (q (w 0x2c5a02cc0070012 0x1ec20c82330092 0x162c02988d7193e 0x140408789c7024e) (w 0x127c45680d903a6 0x263c467854302b2 0xc449f826502d2 0x2c04c8581000e))) (q (q (w 0x1345f586648093 0x1dc36786f711ca 0x1240508619079e 0x1e444f0880910d2) (w 0x1ff43fa89db0ff6 0x244d4804f00b2 0x150c0ac849f12aa 0x26cc1328169119e)) (q (w 0xc449f898f032a 0x2c04c8581000e 0x25fc07080128093 0x65401886cf0092) (w 0x233c2a1849f0b02 0x1c005898f0132 0x22b410687a08027 0x1c46668aa704f2)))) (q (q (q (w 0x271402d83bf138e 0x5a4132801300ce 0x2c4c7849f127e 0xa540038099119e) (w 0x19842f18b76800f 0xbdc6be873d0d72 0x3244e386ad0a6e 0x276c5278b1b165a)) (q (w 0x22b406c80870f02 0x6541af8533007e 0x263c04c88cf1366 0x25b4003899d0016) (w 0x375a009c93f04ca 0xefc01f81e90046 0x994009826b038a 0xa5449f8007133a))) (q (q (w 0x8e22288168027 0xc668c833d056d 0x8c4bf8009098e 0x263c06689c50dee) (w 0x1a5c29a86430016 0x994009843b02d2 0x267449f8533115a 0x166c1d5403f800e)) (q (w 0x226c10f83e50e66 0x113446b8c9f0702 0x104c29a803f138e 0x24fc005816904ca) (w 0x1c4ce80130876 0x86c0da403f852a 0x714049800903d2 0x271437b802312fe)))))) (q (q (q (q (q (w 0x263c06789c7019a 0x99429a86430016 0x4c1c1803f0662 0x8e49f8007133a) (w 0x19c401187a11159 0xcc421d82650d2e 0x267449f803f0706 0x4e14a8013000e)) (q (w 0x2424880cd0061 0x1a5c29a849912fe 0x1c4ce843b04ca 0x4c08e8169127e) (w 0x7a2011c00b131e 0xef432f821b038a 0xb4c21b87770afe 0x99429a8023019e))) (q (q (w 0x25fc004809902d2 0x263c009811d0932 0x1c4ce80cd0016 0x1e1488295127e) (w 0x5a40dd800d0a69 0x3214661400b8f86 0x4e0028026801b 0x2642011c51d06f5)) (q (w 0x1ac09140278506 0x3ec091403180e2 0x34c1c9403f8202 0xa5413d80068093) (w 0x13624f82c4800f 0x13e01a82ad0315 0x1665a48b47132d 0xa3202ec2ad1301)))) (q (q (q (w 0x1cc1194067837a 0x1ce0e2826b04ca 0x24d457f826b0111 0x18449940779272) (w 0x1cc4c9407b9286 0x268202dc26b00b6 0x1a030c98500c2 0xb843d340078532)) (q (w 0x59c09f8ba71866 0xecc22b803080e7 0x130421d80c3091e 0x172043c37104fa) (w 0x8e4028827f013e 0x226007898280a3 0x24e4c280e71265 0x2f9a04cc0c5125d))) (q (q (w 0x24ca050c13d0c8a 0x48a043c939010e 0xc458881d9068a 0xf62052c4c702d2) (w 0xa841a340a98a12 0x2ae003829f1282 0xe5407180ed0245 0xa840038273020e)) (q (w 0xa7c08f830a816f 0x1c22d80ab016e 0x9440218a3c8157 0x38c26482bb01da) (w 0x6a4139839504b2 0x47c49f4043800e 0x2ac4e280430536 0x250a021cb25000e))))) (q (q (q (q (w 0x63a055c0070aea 0x1c0f540b784ea 0x2de00380b68173 0xdb42788cab0741) (w 0x23941b4858d06ea 0x128436180030a82 0x210c4fc884513c2 0x2ee37b884b101e)) (q (w 0x30e0e1804103d9 0x38c09180cf84b2 0xa840d480b704e6 0x33c51e40d3800e) (w 0x6a405b80e3019f 0x36600380d304e6 0x34c13980e3167d 0x2dc06740dd800e))) (q (q (w 0x9cc071829b0352 0x7d2067c00701a6 0x58c1af87430a82 0x1dfc39940df8a02) (w 0x244c51e858514ca 0x135406f89c70b42 0x22b406c80cb133a 0x33c49f81eb057e)) (q (w 0x38c06e898f069a 0x25b408682731366 0x10c38780d30012 0x299a004cb25000e) (w 0x10e0b686cd0956 0x48a067c54f004d 0x5ca034c06900de 0xa1a037c007023e)))) (q (q (q (w 0x1c15f40d3800e 0x37600380f281b3 0x3d2070c00701d9 0x1c13940e3800e) (w 0x39e00382b881cb 0x47a075c007035d 0x1c23140ed800e 0x3ce00382ce81e3)) (q (w 0x11e207ac00708d1 0x1c02540f9800e 0x3ee00382108097 0x125a08ac00708f5) (w 0x1c2644117800e 0x47e00384d28237 0x6e2094c00709b1 0x1c272412b800e))) (q (q (w 0x4d60038208825b 0x7a09ec007046d 0x1c28a401f800e 0x5060038528827f) (w 0x366a0a4c0070a71 0x1c2ab414b800e 0x56e00382ba82a7 0xfda0aec0070ae9)) (q (w 0x1c2c2415f800e 0x59e00385a082cb 0x221a0bcc00708bd 0x1c086417b800e) (w 0x5f600381dc821b 0x3a2060c0070181 0x1c27f40e9800e 0x3be00380ee82ff))))))) (q (q (q (q (q (q (w 0x6c20c0c0070595 0x1c0d4418b800e 0x65e00381a6831f 0x68203cc00700f1) (w 0x1c1ca4199800e 0x67600382cc8337 0x42a0b7c00702dd 0x1c1a3410b800e)) (q (w 0x68e00383848343 0x2eca003c0070119 0x48a046c6cd13c2 0x26fc10141a581de) (w 0x69e21d809103be 0x2120d4c4c30579 0x50c4e2406d80da 0x814067837a810b))) (q (q (w 0x226044897e819f 0x264a030c0611339 0x24fa0d5c98f001e 0x9641ed407b80f6) (w 0x27140d6c11b037a 0xa7c063818f01ca 0xf5403888f6835f 0x25fa0dac43b0363)) (q (w 0x2412c829f0dda 0xb1431081b48373 0x12bc25582bd12da 0x6d614f81b90922) (w 0x4344d982c31711 0x10540f941bb933a 0x44c088830f0302 0x1f640dd8559026e)))) (q (q (q (w 0x4941f983d309ba 0x202c3c8803b1642 0x110421687bf0f06 0x22b427c875102e2) (w 0x66c0688955133a 0x6bc0dc86cd00f2 0x6d423b807d053e 0x9641ed81bd01ea)) (q (w 0x96437680e5031e 0x74403f88888077 0x2cfc467832705ca 0x62c10182a5020a) (w 0x288423083290152 0x10b442c88650f22 0x1d145d9808d0882 0x1b3403c819b01a2))) (q (q (w 0x141c08689b312aa 0xf6c0de80f5115a 0x1fe072818f04b2 0x5bc0d3843f0089) (w 0x271c19d81fb0122 0xec0d4825900fe 0x6bc0cd8107036a 0xb1201dc29f0372)) (q (w 0x190c08540458956 0x217401f867f005e 0xacc5148a43119e 0x267422284f90ea2) (w 0x344086898f032a 0x6bc12c86ed0336 0x1fe0dc803b053e 0x124424c82bd131d))))) (q (q (q (q (w 0x4fc0748122811b 0x1cea048c19b01ca 0x69c266862f0e12 0x9640c7843b0c22) (w 0x2a43ce896c8153 0xe7c2838075138e 0x111412c80c30122 0x434004898f1366)) (q (w 0x1b340cd80d1031e 0xec046807f035e 0xee06381b9053e 0x99402581bd03d1) (w 0x24498825900ff 0x2502046c03b031e 0x63c07281a1035a 0x305c5e340a98076))) (q (q (w 0x141c23b86cd00f6 0x23402280a9112e 0x684048893515ba 0x42e592803b020e) (w 0xf7421d84c10361 0x24fc00184b10562 0x225c12c810b0352 0x43408381a10122)) (q (w 0x2a6054808d0076 0x2b74007822d1285 0x66c0688009127e 0x24cc0618091011a) (w 0x96403f89350152 0x236592803b031e 0x964063807f0b29 0x2a401d818f0012)))) (q (q (q (w 0xb945c4403b811a 0x23614d803a80ff 0x4344db82c1138d 0x24600480890076) (w 0x2ca054c0cb0075 0x13e455540c38ea2 0x153c37b8541018f 0x284c03a88ac8217)) (q (w 0x1b34249810a80eb 0x15f40e7410b8a9e 0x24fc2ff80fc8227 0xa844bf41379272) (w 0xea0c0c03b0012 0x5cc16d418b8542 0x2cfc09f80ed138a 0x263c467899d02b2))) (q (q (w 0x24022818b127e 0x2a40c0808d01ca 0x33c107899c8153 0x240c5897f119e) (w 0x434054819508ee 0x174a054c03b0196 0x4d417d819f0ca2 0xa3401d810d039e)) (q (w 0x47c01780eb02f2 0x39407f81070246 0x6ac03d818b138e 0xbe00480a9011a) (w 0x212406585431339 0x2e450988ad0a0e 0x110c007893f119e 0x65404884990a9e)))))) (q (q (q (q (q (w 0x240548089005e 0xbe046803b021a 0xbc0998b89131d 0x2409b407b8316) (w 0x11dc046803b021a 0x2e4456403b80f6 0x267416e810b02c6 0xec03d802f013a)) (q (w 0x236004818b12fe 0x141c4248537025d 0x244c09f8a13115a 0x1264221808d0122) (w 0x3640c5897f019e 0x1ec23b81950076 0x4340728009005e 0x38c0914009964a))) (q (q (w 0x65c069402f81c2 0x2cfc03dc0e30077 0x39414f897f0536 0x24614f898e811b) (w 0x1ec015408d811a 0x364c054c0e5020e 0x234498893f1266 0x5341a08940811b)) (q (w 0x116c08280f31172 0x71414640cf926a 0x2ed411a82df0732 0x1b1c36b800301ca) (w 0x15245e340e38012 0x33c56e889701c6 0x1b1c14f89350542 0x31a067c08d028a)))) (q (q (q (w 0x233c4e285490dee 0x1b4403c810501e6 0x2ed2063c0091352 0x31c456807f03c6) (w 0x2674368857b008a 0x1c9c067893f1352 0x24ca03fc009011a 0x68403fc07f0122)) (q (w 0x3a40d2408d8542 0x31a40a08b3e8123 0x2344c7899d0d92 0x319c594809a818f) (w 0x2e463188ac8137 0x1b2c0638b8902b2 0x263c4ce89a9138a 0x3b4004807f011a))) (q (q (w 0x23613d807f80fe 0x24ba063c20700fd 0x29c06380cf8536 0xd3a063c08d00fe) (w 0x12fc09686e30346 0x31c1c1800900fe 0x33c678807e818f 0xa6c04640cf811a)) (q (w 0xce469380a281c7 0xcbc5cc80d71282 0xbac07189371262 0x33c1c180c700fe) (w 0x8fc1a040a38012 0x3b400481731302 0xe0c17581051182 0x31c05180b9014e))))) (q (q (q (q (w 0xd0446340cf80fe 0x5cc4d5823f020a 0x36c00e40eb8012 0x217437d40db915e) (w 0x179c40f822b1486 0x22ec6e7888f174e 0xd04405882110ca 0x1bdc3a18d270136)) (q (w 0x41407d814f01b6 0x3ac2d9832f0da2 0x1f4031838305d6 0x2e40b9808d0c02) (w 0x1fc05180a7018e 0x26e05180ed019e 0x23244da880b0319 0x2d408280ed1436))) (q (q (w 0x268c453897909f6 0xe0c17580b90136 0x2d2406380a3014e 0x24d204dc00900fe) (w 0x54a051c09b01c6 0x31e04d80a30242 0x53c00ec5070039 0x373407680fb0286)) (q (w 0x18c4ba80c71146 0xb1405180a716ca 0x23403f809b132a 0xd04461409b8012) (w 0x140425a89870d96 0x24cc05380b91142 0x9c4c2808d0536 0x28e004807f0136)))) (q (q (q (w 0x5fc43e84211521 0x53c45085010146 0x29c25a80fb0172 0x9c36587430dee) (w 0x1fc14d8933130e 0x2404d808d130a 0x1b7c05d838e804f 0x27c0bb407f893a)) (q (w 0x2362a7861b08ee 0x11ca04dc1bd0235 0xbc2298165074e 0x944057806b0062) (w 0x3482035c1690236 0x4243cd88250066 0xd7c2fc80730ff2 0x13544b680c9025a))) (q (q (w 0x20242c684ed00d6 0x1b7c2d983611226 0x255402682dd0a82 0x24fc0b689a91372) (w 0x3cc45680e500f6 0x9c23b837b0136 0x99c05e40338012 0x42444480470082)) (q (w 0x13544b6812d191a 0x1644276841900d6 0xbfc4048263030a 0x26cc14680bf05be) (w 0x394079809b0066 0x27141bd816d033a 0x150423b808d127e 0x24013804d05ba)))))))) (q (q (q (q (q (w 0x454128876a8067 0x225c33080dd01ea 0x24bc1a9837702d2 0x1c3c2a086410bee) (w 0x11e004893701ca 0x3d408a825114ed 0x2024483889701ba 0x11c49c807704d6)) (q (w 0x1c3c013804d0a82 0x75a023c00901ca 0x71414682ff0332 0x2cc2fa83991172) (w 0xa7c023893101fa 0xb7436f847701ca 0x11e0048033004e 0x1c3c0b48b970ed5))) (q (q (w 0x2412880e5022a 0x31ac6fd8ae280e7 0x13b403984d508ea 0x37407a825114ce) (w 0x394013847700f6 0x13e402140738012 0xd44456807312fe 0x26a449f86cb02da)) (q (w 0x13401986f7008e 0x9ec00480270a82 0x24fc04f89408067 0xa6c150893e8087) (w 0x4540d940478066 0x1de14d803280e7 0x11c03b8b991281 0xc145a681b2811b)))) (q (q (q (w 0x3740a4811501ea 0x37c44b80e505a2 0x24e40268a7d125e 0x11dc0468077126e) (w 0x2d2401980270a82 0x316a046c009008e 0x45407a81b30052 0x27e00480e501f2)) (q (w 0x1a409e808b05fd 0x10f404f80e90122 0x53c56e816b10ee 0xde405988b90476) (w 0x25042498cd10e86 0x2e64498814d1272 0x2d240468077126e 0x150436f8033008e))) (q (q (w 0x5f2019c009004e 0x9c019847701da 0x58c280800c808f 0x299a006c6cb0a82) (w 0x1b2c0b180698a02 0x2e40b089a9115a 0x226403f40778012 0x1340348009114a)) (q (w 0xcc06080270d86 0x1fc0ac818880ff 0x39403d81230202 0x3600688ac80ff) (w 0x4b405c807f1352 0x11dc026807709aa 0x11c01382dd0066 0x3203bc2a10012))))) (q (q (q (q (w 0x13403b89a90172 0x9c16e8033008e 0x58c192400d8012 0xa3417a895c80ef) (w 0x25dc0e281930166 0x1fe00480e51346 0xe3c4bc80bf1085 0x150436f807f0c7a)) (q (w 0x58406082a10c82 0x22b4509807680ff 0x25fc05988cf1506 0x34023804d00fe) (w 0x9c2a086df05ba 0xc4c168400d8066 0x1de06889f0809b 0x268c05c80df1149))) (q (q (w 0x13203fc0090936 0x3ec072849b0a82 0x13403488a6809b 0x126c07d80b9029e) (w 0x2d24053807f0d96 0x9c019800d008e 0x24d2019c119001b 0xce00680330296)) (q (w 0x11e00681191269 0x154c58d8337132d 0x48c0e18101118a 0x34162802700f6) (w 0x4b415089db01ca 0xe0c0fb84d51086 0x11dc4ce80030182 0x11c0068995004e)))) (q (q (w 0x6dc598404d8012 0x293c58d8af3118a 0x9c006899513b6 0x1a52034c00901ca) (w 0x9545cb8191197e 0x43c068804b01f2 0x1f2c40a8bd10832 0x53c03180690f02)) (q (w 0x17e407280fb04f6 0x29c4cb85b306be 0x9c023804d1692 0x265401986cb058a) (w 0x19c009001a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,463926292795531337),(1,1056889),(2,16979599447),(3,17114652712),(4,229),(5,9408852909567310364712),(6,15033426017),(7,17114497145),(9,9150166090889076334657),(10,9372085510109460496448),(11,68010047252083025527226408),(12,117656200593472),(13,68010047315147166219026472),(14,2535551290943898756603675431567368),(15,17114341536),(17,9335169517714511937656),(18,9335097460120071250096),(19,15033426006),(21,14429503620),(22,2109598406346506572403574967533576),(23,14295408774),(24,110510717607976),(25,15034130559),(26,16979255381),(27,3791284592382817509654997283036487423246262340),(28,139649050722388),(29,97866468073512),(30,255046177048816334215395442708),(31,1302660),(33,9150544432842005995584),(34,15033114709),(35,15033958527),(36,562200970610843167242080019362588047999042),(37,1581230),(39,9335016388171966111808),(40,9335016339795132284992),(42,123708011421736),(44,136903492681824),(45,1040437625251086376),(46,1013426472713093184),(48,1117015861346697302),(50,178283314408939000453610389508),(51,104465551450152),(53,9335043410326533226536),(54,1013396237553016872),(55,954869234344403037),(56,110510113595432),(57,8412517029064869969961),(58,5030423857385878303047930031521857),(59,1544816591710191624),(60,532513),(61,117109934825512),(62,876630),(65,25942869597531857995722190437812007971596433260560),(66,138546787582048),(67,68009493809187731637010472),(68,136353669955668),(71,864778000343506977),(72,10537312390),(73,1117010361775210560),(74,4605278129172467225692304175525140769391722540),(76,1013419875441901632),(77,16979910696),(78,15101075615),(80,63145550654552837448050096844082815053),(82,8523409189081449644072),(83,16711688264),(84,14430150696),(85,139101106847808),(90,12544240884268099248157),(91,14295531667),(92,1581213),(96,12953002056),(97,37783285731455555479281695),(98,15101075577),(101,1843241),(102,16980385985),(105,11946721428),(106,556756452740108148804240733089520731463688),(107,9298167925025503092800),(108,1581229),(109,41873846230162678171372908795585101832),(110,14295474325),(112,14295408787),(114,179),(115,1532061),(118,2072769),(119,10537312389),(120,105564793733148),(121,2072733),(122,1425565),(123,127008761045032),(125,1581216),(129,105014367420456),(137,76170813002778492546367529),(138,11946795156),(139,9298023809293376258196),(141,2072750),(142,136352864346199),(145,9798992004),(148,15235055764),(149,1148555906574942356),(150,1026939476592099475),(152,77077249207643626689101957),(154,17114579137),(158,1556615),(160,118211795820677),(164,14295531677),(170,1873545825645395976),(171,1116979577060073505),(173,2072763),(174,2089213),(175,123709488275613),(178,120960776315027),(179,17114341511),(180,15638011944),(183,127554959769640),(184,1032480683002443306715843305492),(186,136903425425480),(189,7221260810945623479514783197495300),(190,138552827977852),(195,5760818392849094546946796638437407),(201,66527433515093),(202,136354877857879),(203,11074052136),(204,11611185192),(207,9408956492909435781240),(208,1581096),(213,1117010369560166486),(222,11745419304),(223,96218475716648),(224,4685669932519971897531553169309736),(225,11208286248),(226,15503515688),(229,1121513969188143188),(234,106114751782952),(239,12483698728),(243,792724804889280552),(247,103372308125991633848950878),(251,13872528070709118427209),(258,138552828133500),(262,127006546477231),(274,10551960975468025610271),(279,115457138711705834291388463),(291,4095636590562067726380),(294,13134568225872584286281),(296,11879702568),(306,12953460776),(309,15638257704),(317,2039848),(319,123703179010133),(322,2596462902913983654075109805907994),(327,124826313813702167562477630),(329,282116219997751394394575503988905658453872686991425565),(331,5172638438419049904432238447263892),(344,38690238458679296401252381),(346,16711753921),(369,1013427027636887699),(374,99135754586078869688205317),(376,552178688065216114024270979145),(397,186922815889437),(400,1044931879701110824),(403,1044925283235307560),(406,136352864346197),(413,140202833797292),(434,262474421489161483201370275844),(439,1135037413527888044),(443,38388007003778938716274776),(444,136902620020800),(463,9150598488138068492316),(475,15053020595190753755202),(479,127005405282344),(484,14093884498192089227295),(486,2576158208575276859684587399536660),(488,792724804889272360),(493,1044932981226242088),(506,59489605733910268203474826212166672452),(511,1004420375453515910),(537,7969916788280344584325),(544,316950432235930088071225311244),(574,1540282755513507910),(577,1540284404713701407),(645,2150173130585465956269840052797468),(679,8322211925),(714,9150598488138068787264),(731,15436906723),(750,88556251396616849887117316),(755,102762421346446116274118676),(798,37783396506503287298236489),(815,1135037413527748780),(818,314470321470415540720478142508),(823,15385156583354039836717),(857,123158188204128),(895,115457138711701986000461855),(955,1013431976714739913),(962,38388007003775639510253630),(968,3547421),(970,3547423),(972,3252517),(982,129661352860747545828704270),(988,31133566520766339901628454),(992,3547457),(993,17114579116),(1019,3449175),(1037,3481957),(1060,292188911588520834529724375060),(1066,38388006850631808615448607),(1067,9335065928324669931654),(1090,2040033),(1133,304565894498710824090293936201),(1136,1144036915261579422),(1140,316950433453563853661138493513),(1143,77078319204407881946759340),(1161,136350113235064),(1191,9371972920119111884869),(1255,115457138711705835902058558),(1256,136348301197342),(1259,3416421),(1261,3383639),(1264,3416445),(1273,1117002668415320073),(1276,3383679),(1278,38388006981251043833683999),(1289,1116978477548609557),(1293,3416405),(1296,3449173),(1313,3514709),(1314,17114325164),(1319,3383655),(1342,16711852233),(1354,106390195055573522459525152),(1362,8412616123095850721344),(1370,12618036868861905264725),(1371,3514697),(1384,126035239624308497970798660),(1388,3481929),(1394,287229897655069168270947024904),(1406,137454121820307),(1407,1040437078246555688),(1408,140202632265903),(1417,16711950537),(1427,16711950551),(1439,136353871331448),(1441,2150128559605231334346751075393563),(1444,2040039),(1446,14362591365),(1451,3121509),(1458,16711868629),(1476,136353871233054),(1496,38388006855147505152696351),(1515,119688268305299409180672066),(1556,16711934167),(1647,2040009),(1656,16711868617),(1663,14020102025499227496493),(1695,945889557894546081318735372319),(1703,19948973304261589441044484),(1711,136353669652553),(1712,139653412757623),(1723,1121519466880598216),(1736,1121519466746282071),(1753,8301998718401944019081),(1770,1144000075715485717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x64c30180c10d65 0x9c0198975132a 0x29a026c009001a 0x2d244cb80470002) (w 0x2654013804d133a 0x24006803312ea 0x940ad81de801b 0xa7c0628936804b)) (q (w 0xfa013c009001a 0x26a2019c0e500f6 0x240068027110a 0x1b1400180a0804f) (w 0x2d5c12640478bee 0x6a026c6cb0e2a 0x77a034c4c1020e 0x1fe07f801701ce))) (q (q (w 0x22e498815f112d 0x2502046c0a91261 0x5a4034802504ca 0x1304083807e804b) (w 0xbc42b4069801a 0x27e17180a480ff 0x212050c0e1022d 0x2502051c29f01e6)) (q (w 0x1542c080a301e6 0xfd401b40a38196 0x1f344108a210726 0x1c64568864510b2) (w 0x16cc19786cb009a 0x2adc06a8154806f 0x1e640bd881d13ae 0xcbc3658bd7076e)))) (q (q (q (w 0x13628184f50b66 0xd6c4e787ad10d1 0x155420e80970cc6 0x26cc36e8037009a) (w 0x22244f980f501ee 0x1b44b6832d0252 0x1a4008819701de 0x25fc0ab82e5167e)) (q (w 0xa7c4dc8955119e 0x28c37b815f0e8a 0xaa01bc00d0196 0x2f5c3cc817b0022) (w 0x24ec36585b307ea 0xf6a015c1071256 0x2bfc07f8123032e 0x2adc015893904d6))) (q (q (w 0x212c47489d7149e 0x24bc55288451086 0x39408380690dd2 0x22c00186d70962) (w 0x28c3658037127e 0x34065812100aa 0xa4c49c402b8012 0x2d408d81c10a0a)) (q (w 0x25040128015154a 0x286c495800d0e4e 0x23425886e9108a 0x1b5c01386c50006) (w 0x23425882b10012 0xc00680cb112e 0x5600680c5053e 0x65c069802103cd))))) (q (q (q (q (w 0x46c12881bd167e 0x6a010c0e5010a 0x2d4124896d0982 0x21643e08a21061e) (w 0x1d14283871910be 0x2a4172897f0da2 0x41c4568151127e 0x160406580210dee)) (q (w 0x6e46781a1001a 0x32c013802b002a 0x24a00ac105001a 0x54010c98f053e) (w 0x32c13d800d0b02 0x6840434015801a 0x17dc301829f0132 0x5400680cb004e))) (q (q (w 0x26cc0e283da804b 0x2cfc4b681970bf2 0x3406580e500d2 0x284c00e402b8bea) (w 0x76456897f1abe 0xac00680cb0035 0x540138025020a 0x258200dc00d164e)) (q (w 0x2d2458989890bf2 0x160400a801b0042 0x10a00ac00d004e 0x160402e805102fa) (w 0x91a00dc27f08ee 0x34fc23e86ff045e 0x19bc00a86df0aa6 0x1fc0df806a8043)))) (q (q (q (w 0xec48940258236 0xae07281010122 0xdbc32f88e10eed 0x1c9c21d81690d32) (w 0x27406c8009001a 0x9a01bc265001a 0x5425280030042 0xf2400280848043)) (q (w 0x342c089f9051e 0x34a002c2e50aa6 0x9201dc00900e6 0x1ec48940238046) (w 0xc4190402581ca 0x13b41248165002e 0x9446789fd10aa 0x131c01189c50d96))) (q (q (w 0x32c23b802702d2 0x3400a829f00f2 0x4ec0888d4e802f 0xbb43fe87950272) (w 0x17e41af81ef0f72 0x25b408e895508ee 0x1a5c6d985f08047 0x26cc13583bf0ce2)) (q (w 0xb9400287cb0046 0x233c11182510aa6 0x26c489811b115a 0x1e423b802701e6) (w 0xa7c06580e500f6 0x540068017023a 0xd645a1850a8047 0x1c5c112847d0c8a)))))) (q (q (q (q (q (w 0x214c67f87950fee 0xa1443588670896 0x2ec400289fd10aa 0x16042a982e50792) (w 0x1bdc00a86df001a 0x27443a280270d96 0x4744b68023138a 0xa7c4dc8955002e)) (q (w 0x32c00a845b00f6 0x1603c80e5001a 0x1d45d8802b119d 0x25fc2a784450932) (w 0x32c00a8005053e 0x34065827b001a 0x10c0668084800b 0x199200bc5810036))) (q (q (w 0x27843378095008e 0x211442182e713ae 0x17dc37483770f0a 0x9c36586f70dbe) (w 0x24ec49584a50006 0xa3200dc0150aa6 0x2bfc052809f0142 0xcc45c402381ca)) (q (w 0x8c49c801b004b 0x340658477006e 0x8e00a870f000a 0x32c012801b0041) (w 0x210c4fc89db108a 0x34011809903ee 0x9c00a8003000a 0xe00680cb0342)))) (q (q (q (w 0xc00dc1a1127d 0x340658015002e 0x3140064003800a 0x284c28383cc802f) (w 0x5c4bf88cf0932 0x15404e86cb073e 0xc0278595040a 0x1b7c23b80270b02)) (q (w 0x1400680cb002a 0xe00680cb04f6 0x2d2409e81130519 0x4ac57e400581ca) (w 0xc1c033400d8246 0xbc006401581ca 0x29140cc8102801b 0x340e1828d0082))) (q (q (w 0x54072807b01ea 0x5e0cb8b3e801b 0x271c0068b3f0355 0xc342eb85b7053e) (w 0x2a52010c0090006 0x1e0c405810f0162 0x1143a881710882 0x5bc444833b00c2)) (q (w 0x1e40388169064e 0x22450989a90da2 0x271400b80f5115a 0x16dc00681ab0236) (w 0x271c00a830d0bae 0x240018021053e 0x4942ee817a802f 0x1fb402b87911036))))) (q (q (q (q (w 0xcbc05a801d0fe2 0x4400b896d0bf2 0x22b450985070042 0x233c08d89c501ea) (w 0x255403c81ab020a 0x22436880150b66 0x175c2db89c7001a 0xc14f89a9061a)) (q (w 0x5407a40178012 0x86001829f138e 0x2b9429b80530015 0x22b450985071092) (w 0x2674000896d0042 0x1e401f88cf0186 0x153c0ca89a90da2 0x340448499088a))) (q (q (w 0x175c2db829f138e 0x240018017061a 0xd9c04080648043 0x444572848106ca) (w 0x1b444aa89b9030e 0x11142eb81951352 0x4943f389db0932 0xc6c3f88791024e)) (q (w 0x284c2a788ad0a0e 0x1bd439d40238012 0xc4e383090e32 0x4c005899c804b) (w 0x233c4248537004a 0x1e41c180710046 0x12640ca89a90da2 0x153c2838a130022)))) (q (q (q (w 0x22b418d8a4310ba 0x22400a802101ea 0x16dc14f89c7001a 0xc00b830d0bae) (w 0xcbc024400b8012 0x2c4b685f906be 0xc6c3f387ed15b2 0x5c24c80f5115a)) (q (w 0x16cc00a800d0112 0xa7c4aa89a9138e 0xc18685d70b6e 0x104081400b8012) (w 0x26ca008c0b70246 0x2c14f89c7000e 0xf42003c27b0006 0x48c02581c303aa))) (q (q (w 0x22401c807b016e 0xc07280071286 0x3b431e89c88017 0x180c0c9805b1ac2) (w 0x250c4d689c70182 0x24001800b000e 0x2c06289a08017 0xc0038943138e)) (q (w 0x29140cc80108017 0x39403d81c5051a 0x16dc0d0800c8023 0x2400580890022) (w 0x3c00d400d8006 0x1c005800d08b6 0x2e150800784f6 0x25c40058a7d138d))))))) (q (q (q (q (q (w 0x32c003400d8006 0x2430a88ee8023 0x5614d80068027 0x51c01d81411699) (w 0x59c09a801f005e 0x1c0728a7d127e 0x36006800b002a 0x2c4b6829b06f1)) (q (w 0x2d32006c007001a 0xc1c58080290262 0x52406e80f50076 0x22200bc00701ca) (w 0x36001800d02ea 0x12c01782f30279 0x39400a894301a6 0x4d200dc0030072))) (q (q (w 0xa5a010c2f705e2 0x2e40b38135005e 0x2d9449f4023889e 0xffa011c15d0046) (w 0x59c09a80fb025a 0x24011893f09aa 0x45c03b8482804b 0x24e4002808f06be)) (q (w 0x128c03180e51172 0xea013c0071692 0x9c0b38b4d005e 0x7a013c00701ca) (w 0xc240028135028e 0x8402c4005800e 0x140138995126a 0x642518025002e)))) (q (q (q (w 0x394005815d0046 0x341c1801b002a 0x24c2002c0030012 0x72c614829b026a) (w 0xe0c00280891306 0x32c0018007001a 0x2e22d8005800e 0x1c4a1829d138d)) (q (w 0x5449f400d8006 0x36005800d001e 0x5e00180151285 0x206c07880830499) (w 0x106c210841f0f22 0x179c01687f10fda 0x7e408a80d1007a 0x24bc55287c300c6))) (q (q (w 0x24ec4958cf11852 0x24dc5a489390bf6 0x56402280ab01ae 0x5c00681051172) (w 0x1400a893501ca 0x2c9c0018009000e 0x337c0064017801a 0x3400b8d768037)) (q (w 0x1c065800b0036 0x26b400789a8801b 0x5e00180090016 0x236c40d885b0e39) (w 0x1430386d1049a 0xa844e3401b800e 0x2712010c003000e 0x34010800f01da))))) (q (q (q (q (w 0x2e400640238016 0x12342198182804b 0x4d400f819f090e 0x840078b3f020a) (w 0x263c005800d004a 0x7e0058021001e 0x25b403180b90039 0x2e240ac8023003e)) (q (w 0x3c4ce8017131e 0x1c005800d0042 0x4c55a89b2803b 0x4d4134853701b2) (w 0xc6c3f389db006a 0x284c572805f1112 0x11142a784f9008a 0x58c00b86d1003a))) (q (q (w 0x3c4ce8025115a 0x2c00680050042 0x8340254013800e 0x4c4b680011366) (w 0x3c0728017003a 0x2c002800d0042 0x3e5a480018022 0x106c20f87910105)) (q (w 0xb400d80ad0fe2 0x36c0c185e7007a 0x3b46ea88b100de 0x3ec469814f004a) (w 0x26844a78607020a 0x1144ad89ad136e 0x18c1c1801900fa 0x340028001014e)))) (q (w 0x24003800b0006 0x4d2002c015001e 0x1400680011852 0x364400180150032) (w 0x415a800b0002 0x11001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756097 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z1983,Z2657⟩,⟨⟨Z262,Z3910,Z262,Z262⟩,(R Z1313 u30 30),(R Z2194 u11 11),(R u120 Z2888 120)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4026,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u91 Z1592 91),Z2345,(R u121 Z3132 121)⟩,⟨⟨(R Z824 u76 76),Z4122,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1817,Z2435,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),Z2029,(R u120 Z2685 120)⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u28 (R u12 Z1414 12) 28),Z2231,(R u57 Z2919 57)⟩,⟨⟨Z671,Z4044,Z671,Z671⟩,(R u101 (R u65 Z1692 65) 101),Z2369,(R u94 Z3193 94)⟩,⟨⟨Z920,Z4140,Z920,Z920⟩,Z1854,Z2474,Z3512⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3854,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1169 85),Z2059,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u94 Z1538 94),Z2254,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z753,Z4077,Z753,Z753⟩,Z1751,Z2388,Z3265⟩,⟨⟨Z969,Z4160,Z969,Z969⟩,(R u101 Z1895 101),Z2565,Z3619⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3880,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1224 120),Z2139,Z2806⟩,⟨⟨(R u12 Z475 12),Z3997,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1557,(R u101 Z2307 101),(R u57 Z3013 57)⟩,⟨⟨(R u12 Z789 12),Z4104,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1774,Z2413,Z3325⟩,⟨Z1016,(R u101 Z1934 101),Z2619,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2667⟩,⟨⟨Z286,Z3915,Z286,Z286⟩,(R u91 (R u75 Z1379 75) 91),(R u75 Z2205 75),(R u120 Z2895 120)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4031,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u91 Z1598 91),Z2349,(R u121 Z3144 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1825,Z2456,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u120 Z2690 120)⟩,⟨⟨(R Z348 u69 69),Z3955,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u94 (R u85 Z1478 85) 94),Z2235,(R u57 Z2924 57)⟩,⟨⟨Z698,Z4049,Z698,Z698⟩,Z1712,Z2374,Z3220⟩,⟨⟨Z924,Z4145,Z924,Z924⟩,Z1862,(R Z2484 u128 128),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u57 Z2074 57),Z2773⟩,⟨⟨(R u65 Z440 65),Z3974,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1542 94),Z2261,(R u57 Z2950 57)⟩,⟨⟨(R u75 Z763 75),Z4084,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1755,Z2392,Z3271⟩,⟨⟨(R u91 Z979 91),Z4167,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 (R Z1904 u69 69) 101),Z2580,Z3645⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,(R u120 Z1228 120),Z2143,(R Z2829 u56 56)⟩,⟨⟨Z491,Z4006,Z491,Z491⟩,Z1573,(R u101 Z2316 101),Z3073⟩,⟨⟨(R u12 Z794 12),Z4108,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1788,Z2417,Z3331⟩,⟨(R Z1037 u92 92),(R u101 Z1939 101),Z2630,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2677⟩,⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u12 Z1406 12) 28),Z2223,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,(R u94 Z1634 94),Z2358,Z3166⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,Z1840,Z2460,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,(R u120 Z2049 120),Z2697⟩,⟨⟨Z366,Z3960,Z366,Z366⟩,(R u85 Z1493 85),(R u12 Z2239 12),(R u57 Z2928 57)⟩,⟨⟨Z719,Z4068,Z719,Z719⟩,Z1727,Z2379,Z3235⟩,⟨⟨(R Z930 u81 81),Z4149,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1868,Z2488,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R u120 Z2791 120)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u94 Z1546 94),(R Z2272 u76 76),(R u57 Z2954 57)⟩,⟨⟨(R u12 Z778 12),Z4093,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1760,Z2399,Z3280⟩,⟨Z989,(R u37 Z1908 37),(R Z2591 u122 122),Z3656⟩⟩,⟨⟨⟨Z183,Z3897,Z183,Z183⟩,(R Z1256 u27 27),(R Z2167 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,Z1583,Z2332,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z806,Z4113,Z806,Z806⟩,Z1799,Z2425,Z3341⟩,⟨(R Z1041 u92 92),(R u37 Z1959 37),(R Z2645 u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2011,Z2681⟩,⟨⟨Z319,Z3947,Z319,Z319⟩,(R u28 (R u12 Z1410 12) 28),(R u12 Z2227 12),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z648,Z4040,Z648,Z648⟩,Z1659,Z2365,(R Z3181 u30 30)⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,Z1845,Z2466,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),(R u120 Z2053 120),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,(R u94 Z1532 94),(R u12 Z2243 12),(R u121 Z2941 121)⟩,⟨⟨(R Z747 u11 11),Z4072,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1734,Z2383,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z946,Z4156,Z946,Z946⟩,(R u101 Z1889 101),Z2541,Z3582⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3876,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1219,Z2112,(R u120 Z2795 120)⟩,⟨⟨(R u12 Z471 12),Z3987,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u94 Z1550 94),Z2276,(R u57 Z3001 57)⟩,⟨⟨(R u12 Z784 12),Z4100,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1770,Z2408,Z3318⟩,⟨(R u28 Z1006 28),(R u37 Z1912 37),Z2600,Z3665⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3905,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 (R u91 Z1277 91) 121),Z2181,Z2849⟩,⟨⟨(R Z507 u76 76),Z4022,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1587,Z2341,(R u57 Z3111 57)⟩,⟨⟨Z817,Z4117,Z817,Z817⟩,Z1811,Z2430,Z3388⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2650,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1985 101),Z2661⟩,⟨⟨(R Z270 u5 5),Z3911,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u94 Z1319 94),(R Z2195 u11 11),(R u120 Z2889 120)⟩,⟨⟨(R u75 Z556 75),Z4027,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1595,Z2346,(R u121 Z3137 121)⟩,⟨⟨(R Z825 u76 76),Z4123,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1818,Z2438,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R Z2034 u56 56),(R u120 Z2686 120)⟩,⟨⟨Z335,Z3952,Z335,Z335⟩,(R u28 (R Z1416 u27 27) 28),(R u12 Z2232 12),(R u57 Z2921 57)⟩,⟨⟨Z693,Z4045,Z693,Z693⟩,(R u101 (R u65 Z1698 65) 101),Z2370,(R u94 Z3204 94)⟩,⟨⟨Z921,Z4141,Z921,Z921⟩,Z1857,Z2476,Z3514⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),Z2064,Z2753⟩,⟨⟨(R Z429 u11 11),Z3971,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u94 Z1539 94),Z2255,(R u57 Z2947 57)⟩,⟨⟨(R u75 Z755 75),Z4078,(R u75 Z755 75),(R u75 Z755 75)⟩,Z1752,Z2389,Z3267⟩,⟨⟨(R u91 Z970 91),Z4161,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1896 101),Z2571,Z3620⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1225,Z2140,Z2823⟩,⟨⟨Z476,Z3999,Z476,Z476⟩,Z1562,(R u101 Z2310 101),Z3052⟩,⟨⟨(R u12 Z790 12),Z4105,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1775,Z2414,Z3327⟩,⟨Z1027,(R u101 Z1936 101),Z2620,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u120 Z2674 120)⟩,⟨⟨Z287,Z3916,Z287,Z287⟩,(R u91 (R u75 Z1384 75) 91),(R u75 Z2211 75),(R u120 Z2897 120)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4032,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1599,Z2351,(R u121 Z3150 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1831,Z2457,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2046,(R u120 Z2691 120)⟩,⟨⟨(R Z352 u69 69),Z3956,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u94 (R u85 Z1481 85) 94),(R u12 Z2236 12),(R u57 Z2925 57)⟩,⟨⟨(R u94 Z700 94),Z4065,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1723,Z2376,Z3232⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1865,(R Z2485 u128 128),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z441 65),Z3975,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 Z1543 94),Z2263,(R u57 Z2951 57)⟩,⟨⟨(R u75 Z768 75),Z4086,(R u75 Z768 75),(R u75 Z768 75)⟩,Z1756,Z2394,Z3274⟩,⟨(R u91 Z980 91),Z1905,Z2583,Z3652⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,Z1235,Z2144,(R Z2830 u56 56)⟩,⟨⟨Z492,Z4011,Z492,Z492⟩,(R Z1574 u27 27),Z2325,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z795 12),Z4109,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1796,Z2418,Z3333⟩,⟨Z1038,(R u101 Z1941 101),(R Z2641 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1999 101),(R u120 Z2678 120)⟩,⟨⟨Z300,Z3943,Z300,Z300⟩,(R u28 Z1407 28),Z2224,(R u120 Z2908 120)⟩,⟨⟨Z621,Z4037,Z621,Z621⟩,(R u94 Z1635 94),Z2359,Z3172⟩,⟨⟨Z896,Z4132,Z896,Z896⟩,Z1842,Z2461,Z3463⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,(R u85 Z1156 85),Z2050,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z397,Z3961,Z397,Z397⟩,(R u94 Z1527 94),Z2240,(R u57 Z2929 57)⟩,⟨⟨Z724,Z4069,Z724,Z724⟩,Z1728,Z2380,Z3236⟩,⟨⟨(R Z932 u81 81),Z4151,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1869,(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,Z1216,(R u121 Z2100 121),(R u120 Z2792 120)⟩,⟨⟨(R u12 Z460 12),Z3980,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u94 Z1547 94),(R Z2273 u76 76),(R u57 Z2955 57)⟩,⟨⟨Z779,Z4094,Z779,Z779⟩,Z1761,Z2401,Z3283⟩,⟨(R u28 Z991 28),(R u37 Z1909 37),(R Z2592 u122 122),Z3658⟩⟩,⟨⟨⟨Z186,Z3900,Z186,Z186⟩,(R u121 (R u91 Z1265 91) 121),(R Z2168 u122 122),(R u120 Z2840 120)⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,(R u91 Z1584 91),Z2333,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,Z1800,Z2426,Z3351⟩,⟨(R u21 Z1052 21),(R u37 Z1960 37),(R Z2646 u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2016,Z2682⟩,⟨⟨(R Z323 u5 5),Z3948,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 (R u12 Z1411 12) 28),Z2228,(R u57 Z2914 57)⟩,⟨⟨(R Z665 u69 69),Z4041,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2366,(R Z3182 u30 30)⟩,⟨⟨Z904,Z4136,Z904,Z904⟩,Z1848,Z2468,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z3967,Z403,Z403⟩,(R u94 Z1533 94),Z2250,(R u121 Z2942 121)⟩,⟨⟨(R Z749 u11 11),Z4073,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1735,Z2385,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z957 u27 27),Z4157,(R Z957 u27 27),(R Z957 u27 27)⟩,(R u101 Z1890 101),Z2547,Z3608⟩⟩,⟨⟨⟨Z154,Z3877,Z154,Z154⟩,(R u120 Z1221 120),Z2117,Z2796⟩,⟨⟨(R u12 Z472 12),Z3990,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u94 Z1551 94),(R u37 Z2290 37),(R u57 Z3002 57)⟩,⟨⟨Z786,Z4101,Z786,Z786⟩,Z1771,Z2409,Z3321⟩,⟨(R u28 Z1007 28),(R u37 Z1915 37),Z2615,Z3666⟩⟩,⟨⟨⟨Z247,Z3906,Z247,Z247⟩,Z1288,Z2191,Z2850⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4023,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1588,Z2342,(R u57 Z3112 57)⟩,⟨⟨Z818,Z4118,Z818,Z818⟩,Z1813,Z2431,Z3410⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),Z2651,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3755,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u101 Z1986 101),Z2662⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R u94 Z1331 94),Z2201,(R u120 Z2891 120)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4028,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u91 Z1596 91),Z2347,(R u121 Z3138 121)⟩,⟨⟨(R Z826 u76 76),Z4124,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1820,Z2441,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2042,Z2688⟩,⟨⟨Z336,Z3953,Z336,Z336⟩,Z1447,(R u12 Z2233 12),(R u57 Z2922 57)⟩,⟨⟨(R Z694 u30 30),Z4047,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u101 (R u65 Z1703 65) 101),Z2372,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z922,Z4142,Z922,Z922⟩,Z1858,Z2479,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u57 Z2067 57),Z2770⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3972,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u94 Z1540 94),Z2257,(R u57 Z2948 57)⟩,⟨⟨(R u75 Z756 75),Z4080,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1753,Z2390,Z3268⟩,⟨⟨(R u91 Z971 91),Z4165,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1898 101),Z2574,Z3632⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,(R u120 Z1226 120),Z2141,Z2824⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,Z1563,(R u101 Z2311 101),(R u28 Z3061 28)⟩,⟨⟨Z792,Z4106,Z792,Z792⟩,Z1782,Z2415,Z3328⟩,⟨Z1031,(R u101 Z1937 101),Z2624,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2675⟩,⟨⟨Z288,Z3917,Z288,Z288⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u75 Z2214 75),(R u120 Z2901 120)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4033,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,Z1606,Z2354,Z3155⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1837,Z2458,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u120 Z2692 120)⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R u94 (R u85 Z1482 85) 94),Z2237,(R u57 Z2926 57)⟩,⟨⟨(R u94 Z709 94),Z4066,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1724,Z2377,Z3233⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,Z1866,(R Z2486 u128 128),Z3536⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3864,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1196,(R u57 Z2080 57),(R Z2777 u56 56)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3976,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u94 Z1544 94),Z2266,(R u57 Z2952 57)⟩,⟨⟨Z774,Z4088,Z774,Z774⟩,Z1757,Z2395,Z3276⟩,⟨(R u91 Z982 91),(R u37 Z1906 37),(R Z2588 u122 122),Z3653⟩⟩,⟨⟨⟨Z179,Z3891,Z179,Z179⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R u91 Z1580 91),Z2329,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z796 12),Z4111,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1797,Z2420,Z3337⟩,⟨(R Z1039 u92 92),Z1957,(R Z2642 u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u120 Z2679 120)⟩,⟨⟨Z308,Z3944,Z308,Z308⟩,(R u28 (R u12 Z1408 12) 28),Z2225,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,(R u94 Z1646 94),Z2361,Z3179⟩,⟨⟨Z899,Z4133,Z899,Z899⟩,Z1843,Z2462,Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1157 85),(R u120 Z2051 120),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z3963,Z400,Z400⟩,(R u94 Z1529 94),(R u12 Z2241 12),(R u121 Z2939 121)⟩,⟨⟨Z738,Z4070,Z738,Z738⟩,Z1729,Z2381,Z3237⟩,⟨⟨(R Z934 u81 81),Z4152,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1870,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3874,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R u120 Z2793 120)⟩,⟨⟨(R u12 Z463 12),Z3981,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u94 Z1548 94),(R Z2274 u76 76),(R u57 Z2956 57)⟩,⟨⟨Z781,Z4097,Z781,Z781⟩,Z1763,Z2402,(R Z3288 u56 56)⟩,⟨Z992,(R u37 Z1910 37),(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3901,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1271 121),(R Z2169 u122 122),(R u120 Z2841 120)⟩,⟨⟨Z505,Z4020,Z505,Z505⟩,(R u91 Z1585 91),Z2335,Z3105⟩,⟨⟨Z812,Z4115,Z812,Z812⟩,Z1801,Z2427,Z3372⟩,⟨(R u21 Z1057 21),(R u37 Z1961 37),Z2647,Z3718⟩⟩⟩,⟨⟨⟨⟨Z61,Z3782,Z61,Z61⟩,(R u94 (R u85 Z1110 85) 94),Z2018,Z2683⟩,⟨⟨Z332,Z3949,Z332,Z332⟩,(R u28 Z1412 28),Z2229,(R u57 Z2915 57)⟩,⟨⟨(R Z669 u69 69),Z4042,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2367,(R Z3183 u30 30)⟩,⟨⟨Z906,Z4138,Z906,Z906⟩,Z1851,Z2470,Z3508⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,(R u94 Z1536 94),Z2251,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z751 75),Z4074,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1749,Z2386,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u91 Z967 91),Z4158,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1891 101),Z2562,Z3613⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3878,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1222,Z2135,Z2797⟩,⟨⟨(R u12 Z473 12),Z3993,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u94 Z1552 94),(R u37 Z2291 37),(R u57 Z3010 57)⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,Z1772,Z2411,Z3322⟩,⟨(R u28 Z1009 28),(R u101 Z1932 101),Z2616,Z3668⟩⟩,⟨⟨⟨Z258,Z3908,Z258,Z258⟩,Z1296,(R Z2192 u11 11),Z2858⟩,⟨⟨(R u75 Z551 75),Z4024,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1589,Z2343,(R u57 Z3117 57)⟩,⟨⟨Z819,Z4119,Z819,Z819⟩,Z1814,Z2433,Z3415⟩,⟨(R u85 Z1064 85),(R u37 Z1972 37),Z2655,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1079 21),(R u101 Z1987 101),Z2663⟩,⟨⟨Z285,Z3913,Z285,Z285⟩,(R (R Z1338 u92 92) u122 122),(R u75 Z2203 75),(R u120 Z2892 120)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4029,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u91 Z1597 91),Z2348,(R u121 Z3143 121)⟩,⟨⟨(R Z828 u76 76),Z4125,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1824,Z2445,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1132 21),(R u120 Z2043 120),Z2689⟩,⟨⟨Z346,Z3954,Z346,Z346⟩,(R u94 (R u85 Z1475 85) 94),Z2234,(R u57 Z2923 57)⟩,⟨⟨(R Z697 u30 30),Z4048,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u101 (R u65 Z1704 65) 101),Z2373,Z3211⟩,⟨⟨Z923,Z4143,Z923,Z923⟩,Z1859,(R Z2482 u128 128),Z3519⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3860,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1180,(R u57 Z2070 57),Z2771⟩,⟨⟨(R u65 Z437 65),Z3973,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1541 94),Z2260,(R u57 Z2949 57)⟩,⟨⟨(R u75 Z757 75),Z4082,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1754,Z2391,Z3270⟩,⟨⟨Z972,Z4166,Z972,Z972⟩,(R u101 Z1901 101),Z2577,Z3641⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,(R u120 Z1227 120),Z2142,Z2826⟩,⟨⟨Z484,Z4003,Z484,Z484⟩,Z1569,(R u101 Z2313 101),(R u28 Z3070 28)⟩,⟨⟨Z793,Z4107,Z793,Z793⟩,Z1785,Z2416,Z3330⟩,⟨(R Z1036 u92 92),(R u101 Z1938 101),Z2627,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3762,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1086 21),(R u101 Z1997 101),Z2676⟩,⟨⟨(R Z294 u69 69),Z3940,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1405 28),(R Z2217 u123 123),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u12 (R Z587 u11 11) 12),Z4035,(R u12 (R Z587 u11 11) 12),(R u12 (R Z587 u11 11) 12)⟩,(R Z1630 u30 30),Z2356,Z3158⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4130,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1839,Z2459,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2048,Z2693⟩,⟨⟨Z365,Z3959,Z365,Z365⟩,(R u85 Z1487 85),(R u12 Z2238 12),(R u57 Z2927 57)⟩,⟨⟨(R u94 Z713 94),Z4067,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1726,Z2378,Z3234⟩,⟨⟨Z929,Z4148,Z929,Z929⟩,Z1867,(R Z2487 u128 128),Z3559⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3866,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1213,(R u121 Z2093 121),(R u120 Z2790 120)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3978,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u94 Z1545 94),(R Z2271 u76 76),(R u57 Z2953 57)⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,Z1758,Z2398,Z3277⟩,⟨(R Z985 u81 81),(R u37 Z1907 37),(R Z2589 u122 122),Z3654⟩⟩,⟨⟨⟨Z180,Z3896,Z180,Z180⟩,(R u57 Z1254 57),(R Z2166 u122 122),(R u120 Z2838 120)⟩,⟨⟨Z502,Z4015,Z502,Z502⟩,Z1582,Z2330,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z797,Z4112,Z797,Z797⟩,Z1798,Z2424,Z3339⟩,⟨(R Z1040 u92 92),Z1958,(R Z2644 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 (R u85 Z1107 85) 94),Z2009,(R u120 Z2680 120)⟩,⟨⟨Z309,Z3946,Z309,Z309⟩,(R u28 Z1409 28),Z2226,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,(R (R Z1657 u92 92) u128 128),Z2362,(R Z3180 u30 30)⟩,⟨⟨Z901,Z4134,Z901,Z901⟩,Z1844,Z2465,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2052,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z3964,Z401,Z401⟩,(R u94 Z1530 94),(R u12 Z2242 12),(R u121 Z2940 121)⟩,⟨⟨Z740,Z4071,Z740,Z740⟩,Z1732,Z2382,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z936,Z4153,Z936,Z936⟩,(R u37 (R Z1888 u5 5) 37),(R Z2537 u81 81),Z3570⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3875,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R u120 Z2794 120)⟩,⟨⟨(R u12 Z470 12),Z3983,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u94 Z1549 94),(R Z2275 u76 76),(R u57 Z3000 57)⟩,⟨⟨(R u12 Z783 12),Z4098,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1765,Z2406,Z3317⟩,⟨(R u28 Z994 28),(R u37 Z1911 37),Z2594,Z3663⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3903,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 (R u91 Z1274 91) 121),Z2170,(R u120 Z2842 120)⟩,⟨⟨(R Z506 u76 76),Z4021,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u91 Z1586 91),Z2336,(R u57 Z3106 57)⟩,⟨⟨Z813,Z4116,Z813,Z813⟩,Z1808,Z2428,Z3380⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),Z2649,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 (R u85 Z1111 85) 94),Z2022,(R u120 Z2684 120)⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,(R u28 (R u12 Z1413 12) 28),(R u12 Z2230 12),(R u57 Z2917 57)⟩,⟨⟨(R Z670 u69 69),Z4043,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2368,(R Z3184 u30 30)⟩,⟨⟨Z908,Z4139,Z908,Z908⟩,Z1853,Z2472,Z3509⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z3969,Z405,Z405⟩,(R u94 Z1537 94),Z2252,(R u121 Z2944 121)⟩,⟨⟨Z752,Z4076,Z752,Z752⟩,Z1750,Z2387,(R Z3263 u123 123)⟩,⟨⟨Z968,Z4159,Z968,Z968⟩,(R u101 Z1894 101),Z2563,Z3615⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3879,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1223 120),Z2138,Z2804⟩,⟨⟨(R u12 Z474 12),Z3995,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1553,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨⟨(R u12 Z788 12),Z4103,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1773,Z2412,Z3323⟩,⟨Z1012,(R u101 Z1933 101),Z2618,Z3670⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,(R u28 Z1302 28),(R Z2193 u11 11),(R u120 Z2886 120)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4025,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u91 Z1591 91),Z2344,(R u57 Z3118 57)⟩,⟨⟨Z823,Z4121,Z823,Z823⟩,Z1815,Z2434,Z3417⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),Z2656,Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
