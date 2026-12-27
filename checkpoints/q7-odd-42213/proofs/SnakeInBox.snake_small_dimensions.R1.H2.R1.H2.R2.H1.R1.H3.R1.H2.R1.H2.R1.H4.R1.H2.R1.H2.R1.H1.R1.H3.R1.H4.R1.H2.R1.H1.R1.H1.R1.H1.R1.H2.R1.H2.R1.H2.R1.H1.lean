import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2692073 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3359079) (lf 286727) (lf 286727)) (node (lf 88521357598865) (lf 138554572243056) (lf 88521357598865) (lf 88521357598865)) (lf 581699) (lf 13282196222757368004648)) (node (node (lf 11342520453) (lf 13087473688) (lf 11342520453) (lf 11342520453)) (lf 8486322024707362447522) (lf 15906611405) (lf 62129722499121)) (node (node (lf 117110136283283) (lf 15301640227) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 1540282755446259734) (lf 140754468946140)) (node (node (lf 102814874558611) (lf 15772155968) (lf 102814874558611) (lf 102814874558611)) (lf 135802505322647) (lf 6510338079) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 8265006124671490523280) (lf 1630279) (lf 15638241449)) (node (node (lf 87420906365063) (lf 100066027552796) (lf 87420906365063) (lf 87420906365063)) (lf 1044931881915957412) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 91880723694654925561987088) (lf 1745049) (lf 141303956250817)) (node (node (lf 121506572230797) (lf 16107044931) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977645) (lf 12986944728738600452128) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 1908935) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 98966650126366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532067) (lf 132506252353743) (lf 1024121)) (node (node (lf 100615582834823) (lf 13087703092) (lf 100615582834823) (lf 100615582834823)) (lf 132503030800529) (lf 53332555817045) (lf 3416479)) (node (node (lf 87421577519247) (lf 125358687682646) (lf 87421577519247) (lf 87421577519247)) (lf 4362592287) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56627600613383) (lf 1925325) (lf 7584210991)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 14698569875) (lf 1117028512710705334)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 99517816152213) (lf 139103322218701) (lf 3408153)) (node (node (lf 53328528793617) (lf 15772450916) (lf 53328528793617) (lf 53328528793617)) (lf 35738356260913) (lf 8781695141208057757862) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 1859779) (lf 128108608659625)) (node (node (lf 11342651529) (lf 125354526933016) (lf 11342651529) (lf 11342651529)) (lf 57727649128487) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 99516071190661) (lf 876579) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 1761493) (lf 25636487262)) (node (node (lf 981886983818403986) (lf 14227767363) (lf 981886983818403986) (lf 981886983818403986)) (lf 1107986125593821334) (lf 6376054815) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 1351843) (lf 12027736546106338197510) (lf 16712016041)) (node (node (lf 113810124972175) (lf 116558702215196) (lf 113810124972175) (lf 113810124972175)) (lf 1044931881915941000) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (node (lf 30238247673863) (lf 117659019165736) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 16711950489) (lf 1157563659344150720)) (node (node (lf 720662262378037388) (lf 16912449603) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723839311917) (lf 141302345490653) (lf 3506487))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 1613961) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 116558836432926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094042157) (lf 16174948557) (lf 1024101)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 8855234388183685070992) (lf 53332555767837) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 131955757547606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4228309023) (lf 1892455) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 131951059927056) (lf 13745036271621) (lf 13745036271621)) (lf 88859811120685952352403462) (lf 1794243) (lf 132507192058063)) (node (node (lf 15944596496389) (lf 12885426211) (lf 15944596496389) (lf 15944596496389)) (lf 3154436111) (lf 14295916693) (lf 140754200477928)) (node (node (lf 1261025489527685128) (lf 15772074038) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 99517749035156) (lf 139103053717661) (lf 3522841)) (node (node (lf 53328528777241) (lf 15435915366) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047604256) (lf 1908841) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 15369609413) (lf 16712016103)) (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 10920940888539839889416) (lf 5436465167) (lf 132507192107185)) (node (node (lf 117110136348821) (lf 16107044899) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 16711950551) (lf 210014103650366)) (node (node (lf 33537319477269) (lf 15033172035) (lf 33537319477269) (lf 33537319477269)) (lf 4228358203) (lf 122610245099679) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 15503909063) (lf 909419)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 10994736881380318609442) (lf 62128917192781) (lf 2023603)) (node (node (lf 47832447049751) (lf 11275165736) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 6376104027) (lf 3187075)) (node (node (lf 990879889489035404) (lf 125358553464916) (lf 990879889489035404) (lf 990879889489035404)) (lf 95509714816837451367415836) (lf 9445746397716005126304) (lf 3375425))) (node (node (node (lf 11208302727) (lf 92368640737296) (lf 11208302727) (lf 11208302727)) (lf 6641602578041397330052) (lf 1044949476048404616) (lf 139104127590605)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 15101206673) (lf 827445)) (node (node (lf 118209782145159) (lf 131953475846196) (lf 118209782145159) (lf 118209782145159)) (lf 12148170899) (lf 105181121517887267174711324) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372703) (lf 1612349146718330950) (lf 3260747))) (node (node (node (lf 92918464454791) (lf 86871619387416) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 6241787981) (lf 1080995317913796814)) (node (node (lf 46730922074117) (lf 1335363) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 121510330671253) (lf 1135045110511911098)) (node (node (lf 10805780629) (lf 12885450816) (lf 10805780629) (lf 10805780629)) (lf 1396149973036613654) (lf 53332690034775) (lf 3440925)) (node (node (lf 35736342700049) (lf 138553901154406) (lf 35736342700049) (lf 35736342700049)) (lf 106115624206496) (lf 66528037642343) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 15369543813) (lf 16175145189)) (node (node (lf 918828892453732493) (lf 10469269532) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318121824393) (lf 7449862223) (lf 141303419347121)) (node (node (lf 7822230218758660702340) (lf 16912449571) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416572945) (lf 1843413) (lf 141304224686305)) (node (node (lf 51131384569877) (lf 15435874371) (lf 51131384569877) (lf 51131384569877)) (lf 1126004372998078618) (lf 1008928926440472734) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 127007486173319) (lf 2056427)) (node (node (lf 82209907429036952849072136) (lf 138548935098396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925293) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 14967070875) (lf 3260675)) (node (node (lf 86441664369572614550765582) (lf 131955623329876) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356211759) (lf 130307497681061) (lf 3506497))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 12175328519692063703106) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 14698586323) (lf 16712130743)) (node (node (lf 18143619768341) (lf 12214362166) (lf 18143619768341) (lf 18143619768341)) (lf 6863008549520194945170) (lf 121510733455517) (lf 3178773)) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (lf 864796144299327662) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 11342520455) (lf 98966247473176) (lf 11342520455) (lf 11342520455)) (lf 127005875364007) (lf 15906513101) (lf 62129856946257)) (node (node (lf 83418980840616371454885892) (lf 14362001443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 188022797295686) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1396149973036613654) (lf 6510338135) (lf 3227943)) (node (node (lf 88521357631641) (lf 16644923512) (lf 88521357631641) (lf 88521357631641)) (lf 1153027620231053472) (lf 62129454227497) (lf 3473761))))) (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (lf 1614019) (lf 132506789404901)) (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 14832738445) (lf 62129454063665)) (node (node (lf 86321931657349) (lf 15302156388) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 14967038151) (lf 139105000063196)) (node (node (lf 120407060603027) (lf 131954281152576) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 6376087639) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 1335331) (lf 56630687948871) (lf 16712081641)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (lf 8560081976655523119240) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 17044108140551) (lf 11274838056) (lf 17044108140551) (lf 17044108140551)) (lf 91882494582086001678942224) (lf 16711852185) (lf 141303956119745)) (node (node (lf 88521223348365) (lf 16107724912) (lf 88521223348365) (lf 88521223348365)) (lf 35738221977629) (lf 1585320401457348640) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 1630345) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 100066161770526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925307) (lf 123709085573265) (lf 991333)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 53332555816989) (lf 3449251)) (node (node (lf 122608365592731) (lf 126458199326806) (lf 122608365592731) (lf 122608365592731)) (lf 4228341815) (lf 1044961022799544484) (lf 3162439))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1695939) (lf 7449927759)) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 125356540198966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148162724) (lf 139103322218653) (lf 3424537)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047702576) (lf 9076843046387410583718) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 1613893) (lf 136905372803303)) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 117110136316053) (lf 1925155) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 16711868629) (lf 25636487230)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220062870) (lf 123710025195679) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (lf 1368227) (lf 14430101703) (lf 9150666052579048063144)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 385069) (lf 1712209) (lf 2056439)) (node (node (lf 47830433718279) (lf 123156577386536) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 2039961) (lf 1157563658807279808)) (node (node (lf 990879889489084564) (lf 16913031292) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723839311901) (lf 17248821471) (lf 3522871))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 1908945) (lf 139104396091597)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 14027432081) (lf 1024085)) (node (node (lf 100615985488007) (lf 126455917625396) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320592) (lf 68725987057741) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 136349106503696) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 1925339) (lf 132507192058031)) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14832804037) (lf 16980599003)) (node (node (lf 1261025489527668744) (lf 131953610063926) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12148048020) (lf 139103053652125) (lf 3244315)) (node (node (lf 35736342732817) (lf 15772467302) (lf 35736342732817) (lf 35736342732817)) (lf 1441187618913386528) (lf 62129454243941) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 123708011454621) (lf 13758931077) (lf 136904835915945)) (node (node (lf 112711552868493) (lf 136349643374616) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929608) (lf 6375989319) (lf 141303419363505)) (node (node (lf 117110136283269) (lf 16107462768) (lf 117110136283269) (lf 117110136283269)) (lf 62125695672361) (lf 2040023) (lf 141304224751857)) (node (node (lf 51129505521685) (lf 15033983072) (lf 51129505521685) (lf 51129505521685)) (lf 4094124059) (lf 122609976598687) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 14430036103) (lf 1941739)) (node (node (lf 1187857) (lf 15771861020) (lf 1187857) (lf 1187857)) (lf 1433773) (lf 53331750395921) (lf 2056419)) (node (node (lf 47832446984199) (lf 15771959336) (lf 47832446984199) (lf 47832446984199)) (lf 97318390276241) (lf 6241869851) (lf 3195139)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 15504023779) (lf 3408193))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 8412490009117514285188) (lf 647245) (lf 139104127590573)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 16174948497) (lf 696373)) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 139103322218715) (lf 3440913)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 106115691307167) (lf 1612349146718330918) (lf 3293515))) (node (node (node (lf 9731907719) (lf 10200834072) (lf 9731907719) (lf 9731907719)) (lf 127005875314855) (lf 7315529805) (lf 1080995317913600174)) (node (node (lf 46732801155093) (lf 1597603) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 990909030104334484) (lf 2072701)) (node (node (lf 10268876937) (lf 13087801408) (lf 10268876937) (lf 10268876937)) (lf 170428463505446) (lf 6510338139) (lf 3490079)) (node (node (lf 53328528744465) (lf 16107044971) (lf 53328528744465) (lf 53328528744465)) (lf 140750441922736) (lf 62129454243881) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 125908377247941) (lf 132506789388457)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104984289447) (lf 14966989007) (lf 132507057660081)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 16711950549) (lf 141304224686273)) (node (node (lf 51131384569869) (lf 15436636262) (lf 51131384569869) (lf 51131384569869)) (lf 35738222026805) (lf 1843297) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274414894044026257412) (lf 127008023044231) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 10603487262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433763) (lf 15101206735) (lf 1859763)) (node (node (lf 87421443301511) (lf 100067638165556) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 14698569883) (lf 3293443)) (node (node (lf 88521357615255) (lf 136353669906516) (lf 88521357615255) (lf 88521357615255)) (lf 35738356211743) (lf 130307766132901) (lf 3522881))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 1695949) (lf 1957999)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 14295916691) (lf 16577781975)) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 139103053766813) (lf 3277077)) (node (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 864796144299262110) (lf 127008828350631) (lf 3375445))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427527) (lf 14832738501) (lf 62129856913489)) (node (node (lf 99516071190675) (lf 14362632278) (lf 99516071190675) (lf 99516071190675)) (lf 11745419407) (lf 188022797295638) (lf 141304224653533)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036613654) (lf 53332690001951) (lf 3309863)) (node (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 140750441808032) (lf 66527500738601) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 1630403) (lf 136904835916005)) (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (lf 8486322024707295297670) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 99516339658901) (lf 15435874339) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 140754468831452)) (node (node (lf 102815008776339) (lf 136352327729216) (lf 102815008776339) (lf 102815008776339)) (lf 1107989974220161190) (lf 52232909938719) (lf 3506473))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 56630687883271) (lf 136905372803241)) (node (node (lf 113809185431687) (lf 10469531676) (lf 113809185431687) (lf 113809185431687)) (lf 1044928033423917192) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 30238650343447) (lf 13087604776) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 2040033) (lf 141303419248833)) (node (node (lf 121506840682645) (lf 16643981379) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311925) (lf 1585320401457250336) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 125906229469349) (lf 1712325) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 105563719991326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1053944579064430754) (lf 132505178595473) (lf 991317)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 7084346957107568115856) (lf 53332555767885) (lf 3482023)) (node (node (lf 105014031999119) (lf 14362173526) (lf 105014031999119) (lf 105014031999119)) (lf 4228341791) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 9664552976) (lf 13745036271623) (lf 13745036271623)) (lf 88858040197222780681601030) (lf 1794255) (lf 7449927727)) (node (node (lf 29138736029715) (lf 12214255651) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 1744981) (lf 25233924200)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148162708) (lf 139103053717709) (lf 3473689)) (node (node (lf 18143888220177) (lf 136354743648356) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047702560) (lf 9076870068535266164902) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 11953940561512599404548) (lf 16175145191)) (node (node (lf 86321394720901) (lf 10201423896) (lf 86321394720901) (lf 86321394720901)) (lf 10920688686960707141640) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 1335403) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622097) (lf 14430150809) (lf 25636356158)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 123710025162911) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (lf 1466531) (lf 15503843527) (lf 1925227)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 385059) (lf 62128917192783) (lf 2023651)) (node (node (lf 47832447000599) (lf 125355600674856) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 1117015867253227672) (lf 1157561459784024256)) (node (node (lf 990879889489084556) (lf 117661971955796) (lf 990879889489084556) (lf 990879889489084556)) (lf 33538661785629) (lf 15101304993) (lf 3277117))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (lf 125905692565637) (lf 1712265) (lf 139104396091565)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 123709085556881) (lf 1024053)) (node (node (lf 118208171532423) (lf 12080472116) (lf 118208171532423) (lf 118208171532423)) (lf 12282405043) (lf 53332555702301) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 138552827412566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405471) (lf 57731273252903) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 138548129792016) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 1053962173398220994) (lf 132507191861423)) (node (node (lf 46731190542357) (lf 548899) (lf 46731190542357) (lf 46731190542357)) (lf 4228243471) (lf 14832803989) (lf 16980598971)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 8265136760400524181660) (lf 3277083)) (node (node (lf 53328528777233) (lf 131956831289446) (lf 53328528777233) (lf 53328528777233)) (lf 141300197744817) (lf 66527500755045) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 15369674949) (lf 15638257833)) (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331913224) (lf 7449731143) (lf 141303419347177)) (node (node (lf 6641530511650192507012) (lf 16643981347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605713) (lf 1761433) (lf 141304224751841)) (node (node (lf 33537050976269) (lf 15301640259) (lf 33537050976269) (lf 33537050976269)) (lf 12819325083) (lf 1008928926708973774) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 15503777927) (lf 1958123)) (node (node (lf 44533509398543) (lf 131951865233436) (lf 44533509398543) (lf 44533509398543)) (lf 1417379) (lf 62128917192721) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 131952670539816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030833321) (lf 14967070931) (lf 3227907)) (node (node (lf 34636831121431) (lf 14227955796) (lf 34636831121431) (lf 34636831121431)) (lf 35738356244535) (lf 8634112179769926238370) (lf 3440961))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 8412526040113556504708) (lf 745549) (lf 139104127393965)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 11879686285) (lf 132506252353681) (lf 16712130791)) (node (node (lf 7896026202252887867526) (lf 138550545711156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282388627) (lf 123709890977949) (lf 3457297)) (node (node (lf 18144022470681) (lf 15772418144) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309471) (lf 1612345848116068390) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 10939990040) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 5436448781) (lf 1076488969238724782)) (node (node (lf 46731190509573) (lf 14227767331) (lf 46731190509573) (lf 46731190509573)) (lf 11879702671) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 720660063086346376) (lf 116561118134336) (lf 720660063086346376) (lf 720660063086346376)) (lf 170428463505430) (lf 53332690034719) (lf 3522847)) (node (node (lf 53330676293657) (lf 16108052592) (lf 53330676293657) (lf 53330676293657)) (lf 140750441922720) (lf 66527500754985) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773784) (lf 125908377182341) (lf 16712016101)) (node (node (lf 9961593105863934074886) (lf 92369446043676) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128104984289445) (lf 16040730831) (lf 141303419314353)) (node (node (lf 17044108140563) (lf 98967321215016) (lf 17044108140563) (lf 17044108140563)) (lf 62125695639569) (lf 15101239449) (lf 141304224555201)) (node (node (lf 85837127537679366701088780) (lf 1925187) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026781) (lf 53332690051153) (lf 3473717))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 8486466157489704943750) (lf 68727060930661)) (node (node (lf 97316510998665) (lf 10940039198) (lf 97316510998665) (lf 97316510998665)) (lf 1532079) (lf 16174948559) (lf 1728691)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 9224371956933029675162) (lf 3326211)) (node (node (lf 105014166282395) (lf 138552693194836) (lf 105014166282395) (lf 105014166282395)) (lf 4362592311) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 30239321546759) (lf 1679555) (lf 7584211047)) (node (node (lf 14161240211) (lf 11274616867) (lf 14161240211) (lf 14161240211)) (lf 15906218125) (lf 14698602707) (lf 16577781943)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 139103322218709) (lf 3277079)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3391829))) (node (node (node (lf 9731907717) (lf 105563317338136) (lf 9731907717) (lf 9731907717)) (lf 127005875298439) (lf 15906480325) (lf 62129856913457)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 188022327394326) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 6510338127) (lf 3375401)) (node (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 66528037642281) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 1728707) (lf 15638257893)) (node (node (lf 11342585993) (lf 123155503644696) (lf 11342585993) (lf 11342585993)) (lf 1384489) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 15436374118) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 15101255893) (lf 7449862207)) (node (node (lf 120409073901723) (lf 138551351017536) (lf 120409073901723) (lf 120409073901723)) (lf 1107989974220161174) (lf 6376054863) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 12027664488512300269574) (lf 16175145129)) (node (node (lf 96217938927759) (lf 13087506460) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957384) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 1843353) (lf 1157563659344281824)) (node (node (lf 121506572181645) (lf 16644595832) (lf 121506572181645) (lf 121506572181645)) (lf 35738221912093) (lf 1585320401323032608) (lf 3473719))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 125905424130181) (lf 1908933) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 15101206733) (lf 991285)) (node (node (lf 118208171532435) (lf 123157382692916) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320616) (lf 68725987057749) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 15772336214) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228309039) (lf 1062977070777794724) (lf 3293511))) (node (node (node (lf 22541666164743) (lf 15771762704) (lf 22541666164743) (lf 22541666164743)) (lf 88859811084653856798556166) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 46730922074131) (lf 12215148598) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 1531274456545656852) (lf 17249018089)) (node (node (lf 1261021641035644936) (lf 12214689846) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 99517749035156) (lf 121510330736797) (lf 3490073)) (node (node (lf 35736342732825) (lf 138553766936676) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238779502624) (lf 9076870067985174806694) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 14295867589) (lf 132506789404841)) (node (node (lf 95118293082253) (lf 15771828248) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 7449747535) (lf 141303419363565)) (node (node (lf 117108525670533) (lf 1925283) (lf 117108525670533) (lf 117108525670533)) (lf 62126769446959) (lf 1843415) (lf 210014103650366)) (node (node (lf 51131384569883) (lf 14362894422) (lf 51131384569883) (lf 51131384569883)) (lf 1531963) (lf 123710025097375) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (lf 1859747) (lf 13893165191) (lf 893035)) (node (node (lf 113810124955783) (lf 125354795368476) (lf 113810124955783) (lf 113810124955783)) (lf 483363) (lf 53331750412305) (lf 2023635)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849681) (lf 1794139) (lf 3162371)) (node (node (lf 990878240020267148) (lf 123159530176596) (lf 990878240020267148) (lf 990878240020267148)) (lf 95509714830349899919622172) (lf 17248821457) (lf 3350935))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 1908873) (lf 132507057627309)) (node (node (lf 1812127763) (lf 125354929586206) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 16175079633) (lf 827477)) (node (node (lf 118209782210711) (lf 15772057652) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 68725987057693) (lf 3211535)) (node (node (lf 8191210140627843072142) (lf 125359358771296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 85772107743256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005338443943) (lf 5436448837) (lf 131407143362735)) (node (node (lf 29138736029701) (lf 1597475) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 14295802005) (lf 16846119099)) (node (node (lf 10268893333) (lf 138550679928886) (lf 10268893333) (lf 10268893333)) (lf 34638307581975) (lf 1826911) (lf 3326235)) (node (node (lf 53330676293661) (lf 136354877866086) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744801) (lf 57731273498665) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 14295801989) (lf 136905372803301)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824421) (lf 5302181903) (lf 141303419347153)) (node (node (lf 7822122132367603810436) (lf 16644333688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446957) (lf 16711868569) (lf 141304224751809)) (node (node (lf 51129237020685) (lf 15302418532) (lf 51129237020685) (lf 51129237020685)) (lf 16845889723) (lf 1008928926708973726) (lf 3326257))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 127008023109831) (lf 1925347)) (node (node (lf 44533509398537) (lf 136349911810076) (lf 44533509398537) (lf 44533509398537)) (lf 1532077) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 87421443301523) (lf 136350717116456) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 16846151899) (lf 3252619)) (node (node (lf 86441664369572614550798358) (lf 15772319828) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592315) (lf 1876069) (lf 3473729))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 745551) (lf 8855504637150434525356)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 14430150867) (lf 16712130775)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 139103053766869) (lf 3522833)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 105015642808479) (lf 13208364209916567142438) (lf 3178833))) (node (node (node (lf 10268778631) (lf 92369177608216) (lf 10268778631) (lf 10268778631)) (lf 100617059360903) (lf 6241755149) (lf 1974385)) (node (node (lf 83417800140907063963435012) (lf 14228414548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 52232641372183) (lf 141304224768237)) (node (node (lf 10404369013426366930962) (lf 117660629778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 170427993604118) (lf 53332690001999) (lf 3309861)) (node (node (lf 53330676293649) (lf 16643981419) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620231053472) (lf 66528037642341) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624741008) (lf 8412670172895966150788) (lf 136904835899561)) (node (node (lf 9961593105864873598982) (lf 98966515908636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 792726454291169416) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 100066832859176) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 2040021) (lf 141303956250849)) (node (node (lf 86322065875085) (lf 1925315) (lf 86322065875085) (lf 86322065875085)) (lf 33539064504349) (lf 1585320401457348688) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 1630405) (lf 62129722662957)) (node (node (lf 6493974569610265067656) (lf 92369580261406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925295) (lf 14027448465) (lf 1126035161941164210)) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 1810525) (lf 3350935)) (node (node (lf 105014166282391) (lf 123159664394326) (lf 105014166282391) (lf 105014166282391)) (lf 4362592303) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 1794253) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062946280693858444) (lf 14430134419) (lf 16577650871)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136010772) (lf 123709890928797) (lf 3375385)) (node (node (lf 35736342749201) (lf 15301697636) (lf 35736342749201) (lf 35736342749201)) (lf 1581121) (lf 9076870068535266394278) (lf 3424597))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 13758931085) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (lf 12819226767) (lf 1540282755446259734) (lf 140754468946156)) (node (node (lf 120407194837147) (lf 12885778496) (lf 120407194837147) (lf 120407194837147)) (lf 135802505322663) (lf 53332689936415) (lf 3408169)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 13282196226605860044900) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28164b285f112d5 0xe0e1c186b10715 0xe2e3b188290fed 0x281e086824906d5) (w 0xdaa504c34d070d 0x1c32505c10d0486 0x1742544a0d8792 0xbdc0c5858f039e)) (q (w 0x1142507c2bd05e6 0x1f8427f4a118c2a 0x284e0b4875f0e96 0x13fa23fc47f012d) (w 0x20ec3f04a158af6 0x1d1440285d4942f 0x20ec3d147458fce 0x286e1ba875f1433))) (q (q (w 0x287e0798a1d82ca 0x20d2510c5811419 0x1aec2ef4a23906e 0x4b40b24a258d62) (w 0x28a632e870a944f 0x13ec515ca170ebd 0x1d0c41f870c945b 0x4c41ba4a2f8fca)) (q (w 0x28ce41d88389463 0x28d609b813b0031 0x162451bca2f09f5 0x49c50a4a398262) (w 0x1d2c41c870e942b 0x255432289489477 0x19144d84a3d92a2 0x25e251fc9b9137a)))) (q (q (q (w 0x1bf2520c7170e2a 0xf4c1624a438d56 0x147c4a14a45879a 0x25d2524c953148f) (w 0x26ea525c9850a3e 0x293e2958a4d8a42 0x224c528c51f1105 0x171a52aca4f14a7)) (q (w 0x276252bc415048a 0x221a52cc52b0a4e 0x296652c88930a4a 0x276446c820b1309) (w 0x297641b87b294b7 0x20e452fc83b0fe5 0x1c32531c5a514c3 0x1ec4532c74b1072))) (q (q (w 0x149c29089ae94cf 0x29ae3f985a494d3 0x1f9a536c5f10d15 0x1c42537c805103e) (w 0x29c64018743107e 0x224a539c8370fb9 0x16fa53ac8890c3a 0x29e620a8a778c8a)) (q (w 0x1f8253dc52112e9 0x29f627c8a5f94be 0x178a51dca3b0fe5 0x1ff43fd4a7f8862) (w 0x1694541c7b91503 0x2a1e3a38842950b 0xb12544ca8507d5 0x8a411e824513c2))))) (q (q (q (q (w 0x2a36290895c9517 0x1ec2547c3bd0e19 0x1ec41f44a919076 0x1c2c549c8390e96) (w 0x2a5e50c87b0952b 0x22a254cc3e906e6 0xd9254dc89f0216 0xcc41624a9d8d62)) (q (w 0x2a862958952953f 0xfea551c3bd07d1 0x1e8c1b94aa5867e 0x249c085891c954f) (w 0x2aae41d88189553 0x2ab64a9810b1375 0x1bfa557c6450e09 0x9141b14ab18d6e))) (q (q (w 0x254408589b89567 0x1e3c3f887d2956b 0xd9255bc2b108b2 0x2aee0808ab986a2) (w 0x139a55ec4330031 0x6743b887430fbe 0x1cfc3c8419d8a92 0x108427c47718562)) (q (w 0xf4413883828f23 0x2afe37682c48fbf 0x1692560c5790b49 0x250a561c7470ff6) (w 0x41e54d8105020e 0x2a8a54dc65d0e1d 0x2b1641387430f6a 0x1e6a563c2d30589)))) (q (q (q (w 0x2a1c5474ac9906e 0x269c00c4acb8ff6 0x192c38249a7922e 0x14ac4e54acd8ad6) (w 0x17dc4444acf8a2a 0xd5400c4ad19122 0x9cc36e85e495a7 0x2b5e135838295ab)) (q (w 0x20e256cc34d06c9 0x2a4c3874adb9522 0x1c3256fc65d15bb 0x1af42794ae19526) (w 0x2b8e122841506d2 0xa9255ec4051579 0x209a572c2290456 0x2b9e3da88279052))) (q (q (w 0x2ba619f871b07f5 0x1a7a575c83b1001 0x1af41c44aed8c8a 0x156c2364aef8d5e) (w 0x1e3e3c782b095e3 0xa9a555caab1071 0x1c02579c61504ea 0x2b4c1c44af58ac6)) (q (w 0x2bde13986dd086a 0x60e27081830a79 0x2be6198823d0551 0x2bee32683350d51) (w 0x13ea57eca931451 0x1fcc57fc74b0fc2 0x62581c5a51603 0x232245ec8bd118e)))))) (q (q (q (q (q (w 0x231e4c588f7146a 0xa9a51ac5791605 0xfea582c627067e 0xef41f24b07841a) (w 0x2c2e351872a9613 0x27241de831b1531 0x2a5c1b84b0d8e26 0x2a5e3a58aa686e3)) (q (w 0xdca54cc3bd1531 0xbc41f84aa7877a 0x297441a4b0f85f2 0x1e6c41b877e906b) (w 0x1e0441487b48eff 0x2c4e23e86589623 0x71c24f85390b29 0x10542e14539839e))) (q (q (w 0x2c5e37786be962b 0x1f8458cc57909f1 0x222258ec74b1637 0x78c4384b1f8da2) (w 0x2c8e118828e9643 0x1ea43a387e909f1 0x2c961de857906e6 0x20fc593c8290fc9)) (q (w 0xfa2595c4f91653 0x13e2596c1e30782 0x1e92597c74b0fc2 0xdcc3d2c83f1052) (w 0x1cd2599c70d1663 0x143c58b359046 0x170c16d8658966f 0xb6c1544b398b7e)))) (q (q (q (w 0xdaa59dc65905ae 0x91459ec5c309de 0x2d064148780967f 0x14fc2794b439036) (w 0x1459a87ce968b 0x9c1484b3588b2 0x2d1e41187ce804f 0x22525a4c34d06cd)) (q (w 0x1b3c4444b4b8d96 0x5fc2ad853c969b 0x2d4632885be969f 0x121a578c56b15e1) (w 0xb1400c8655006e 0x5fc0be80d308da 0x195657881b1035a 0x11b400c86eb0305))) (q (q (w 0x2bc432a8091011a 0x1c325a9c1fb15e3 0xe541ec4b5594c2 0x1cf25abc1cf0392) (w 0x1a64589473d8e7e 0x170415485c305ae 0x3f400c473f848a 0x2d661a986be9627)) (q (w 0x2d2a5adc59b0e55 0x1ff43f44b5d8e2e 0x2d6a5b0c7a916bf 0x2d6e28f888316ba) (w 0x14e40e680d902a9 0x2bc417d82f904f2 0x78c423886f10e2 0x12ac25a81d303de))))) (q (q (q (q (w 0x166c202859f0b46 0x15e4447805f0456 0x3f455c40d9910a 0x2bc650580191573) (w 0x2b625b1c4211649 0xecc3864b6581fa 0x21c25b4c38716cf 0xecc1e08387028a)) (q (w 0x1d0c41f83550e1a 0x2dae43d84f90fca 0xdc01a85c3163d 0x17e411c828e963f) (w 0x6bc29d86be96db 0x194401886f708da 0xb125b7c5c30b7e 0x194c5b78b7186a6))) (q (q (w 0x2c7c5b688890b7e 0x2b6258fc88f080a 0x2c7c43c4b6f821a 0x2dac00c843f16de) (w 0x9cc13c88770636 0x15244378b6310f6 0x1df43f980d90a7e 0x15e427c87e10e96)) (q (w 0x22445ae887d16b6 0x17c12b822b080a 0x221421685db0bb2 0x1b5428f88830862) (w 0x1c4c5a540d98842 0x36628f888301b2 0x20fc1a68a8f10f5 0x14d437587430d7e)))) (q (q (q (w 0x13d427c85950fca 0xef459947e58ade 0x1f942818884963f 0x21e444a871710fa) (w 0x127c21086d30d96 0x176c2cd86d501b2 0x1afa06cc51f1106 0x165429a85038dd6)) (q (w 0x1f9636a86e88a6b 0x36606c8b5b8bb2 0x2d762d18a8307c9 0x168a53eca7d0b45) (w 0xc6c1f44b6394be 0x2dce5b0837696d7 0x15e45bac12d09fe 0x2dd65ba895696ef))) (q (q (w 0xfea3b4c7490ed1 0x46c0b44b7983fa 0x2df625a85a496f7 0x1cd639b87350009) (w 0x1cde17c82f107e5 0x2dfe17c82f107ed 0x5a20e5c17d0395 0x16044654b8180da)) (q (w 0x137458b4b838af2 0x2e1e3b88816970b 0x8ac13c8b71070d 0x2e2e07084e69713) (w 0x1afa5c6c34d06c5 0xb145c48353072e 0x1e1a5c7c2790456 0x1d243d547878e92))))))) (q (q (q (q (q (q (w 0x2e4613782c48f57 0xac23a4c7490f41 0x92c5c647a1966e 0x1e2e3c582b0966f) (w 0x20723e7c7cf08b1 0x2e4e3fc881d903e 0x279a5cac5a70d1a 0x20dc3b04b978d9e)) (q (w 0x1b3c4bd479b8f36 0x2db618d8b6c906f 0xd925ccc6cf13c5 0x1b4c4a44b9b806a) (w 0x1b4c49e4b9d8d9e 0x4941e48a1e973f 0x2e8638986e8943f 0xb7a5d1c7170dd1))) (q (q (w 0x1ed41f44ba5811e 0x5ac1c585a6974f 0x2eae32985c09753 0x228a5d6c12506f1) (w 0x1d825d7c1f503d2 0x1cbc0024bb194e6 0x1b4c4aa472f8e62 0x2ed61e883f09767)) (q (w 0x4b45dbcb7309f9 0x2ee612b842112de 0x2e341b280351625 0x92c5cb4b13869a) (w 0x6406b80d1171e 0x176c5c68365006a 0x17c4fe86d5069a 0x3645dc84050456)))) (q (q (q (w 0x1e0a5c7c431139a 0x2ee63b28783903e 0x13f25ddc4211631 0x1c225deca271456) (w 0x2eca543c7e9150e 0x15242d14b8f971e 0x2f060f485a2977f 0x28225e1c11b09fd)) (q (w 0x2c4a5e2c11b0766 0x4a40b44bc78456 0x2e3e3658b8e9793 0x2dd25e5c20707e1) (w 0x25dc2bc80d904ae 0x10845c787170862 0x228c5e38b9e96eb 0x17c2028549173f))) (q (q (w 0x168c0f48b9e979b 0x1d2c3f98b75179a 0x25dc2bc8b190fc2 0x10c402f8421080a) (w 0x2dd65c7871701b2 0x6b4265817f08d9 0x1d8a32ac1fb0caa 0x2f363da8b9f9052)) (q (w 0xd4c1cc4bcf82ca 0x234569853497a3 0x227c429865516a6 0x12ac25a842d1182) (w 0x16941e0853f0a92 0x1fcc18d83e90b46 0x9e43a5891d0f62 0x2c6449d87e104e6))))) (q (q (q (q (w 0x253c4a88b250af2 0x166c2108405128a 0x176c02f82570456 0x3840b2453583ea) (w 0xecc50483650236 0x1d2c3af87b107d2 0x22d418d8b190fc2 0x9cc1a68b13113a)) (q (w 0x8ac36a8421080a 0x2282569c1f500be 0x18c5bd4b53964a 0x21540fd80c70a72) (w 0x1fcc2d284ab096a 0x230c3f0874b0ebe 0x15e45928b1912d6 0x2dee0fa859b0842))) (q (q (w 0x2daa5e9c3bb06f1 0x2f4c4b5891f0782 0x1d2c3a387b10f52 0x285409387e10fd2) (w 0xbe41788b7b03ea 0x2d4c578827f05f6 0x8ac210840515a6 0x1b4c29a805f04ae)) (q (w 0x10c45c7871316ea 0x29f23f4c6d501b2 0x2f141f44ad38af2 0x2d4e3af87b102ca) (w 0x10843f4854915a5 0x1fa606c8b7503ea 0x270433d8b230b85 0x1fec2d386cf0e16)))) (q (q (q (w 0x1ee43a187470f02 0xc6c21f83e90f6a 0x9cc50489290766 0x7d42ed85d904ae) (w 0x1b545ba86d30a6a 0x1c4c21887e91392 0x1d1e06c8549171e 0x95c3a38aa712bd)) (q (w 0x1e8c21887e916ea 0x51400c47479072 0x27044af85c3049e 0x160446586cf06ee) (w 0x1fdc27385a30816 0x1d8c3a087430fba 0x1d1c08d81650ec2 0x95c11584050f46))) (q (q (w 0x7d42ed85d900be 0x1b545ba86d30a6a 0x2e3c38984310fd2 0x1d0606c80ed0a92) (w 0x1cc43df86cf0819 0x15cc25884590f96 0x168c2d380210afa 0x1f6c3f9816b09ce)) (q (w 0x3b43a0874b0ebe 0x3645ba81f50a92 0x1fa44e489c5131a 0x1cc65c787130862) (w 0x257c5788b0d1251 0x1fa439888ab178e 0x2dd40fa86d30a6a 0x8ac36a84050e26)))))) (q (q (q (q (q (w 0x10c45c7805f04ae 0x1b4c4a2453581b2 0x1d0652e87dc8e63 0x176436a85350dd1) (w 0x1d0e09388c28a6b 0xbbc33383b7170d 0xfaa3a3c7090e1a 0x2a443f047638f62)) (q (w 0x10c428f89ac8f03 0x10843f4cb250fbb 0x2d6c38b897504ae 0x6642d147fb8a6a) (w 0x1ec43f98b5307d6 0x1f742bc8b1b0e96 0x2c4c49388a90636 0x10143fd895d04e6))) (q (q (w 0x26e402f822b0842 0x1c5c4ba81f50e26 0x1b5406c853516b6 0x94401886548ff7) (w 0x2324454885b0ca6 0x12d429f85bf0b86 0x168c4d883c10746 0x2db41f483eb0b4a)) (q (w 0x26dc3be87b10fe6 0x2c74493831b1286 0x10b421f87dd0af2 0x1084202827304f2) (w 0x176c02f82570456 0x17640fa87131372 0x2d6c38b89750ff6 0x257232ac0d90a6a)))) (q (q (q (w 0x10844ba86550fd2 0x2d6c38b853504ae 0x19fc2d246558a3e 0x1fee36889628fd3) (w 0x9fa41cc6d112f5 0x168a52ec22b15b2 0x10742e14a918fe6 0x2c362bc85a295e3)) (q (w 0x2dda589c6c91361 0x257412b87dd0842 0x36429a851f04f2 0x7a42a78a90963b) (w 0x2f1c58d88a90e96 0x36402f8421080a 0x195428f89bd0af2 0x14d43ee40d98a6a))) (q (q (w 0x110c39f8b128fbb 0x2c743ee80d904fe 0x147c4db89bd16b6 0x176c2ec805f0456) (w 0x26f206cc6550a6a 0x3644a186550d9a 0x3bc0b540d98a6a 0x1d2c3d183768a6b)) (q (w 0x176e0bd81aa8bb3 0x31232ac1fb10a9 0x297c2d2474b811e 0xcec06247dd89fe) (w 0x2c6e2bc89289523 0x2c7626d83550d7d 0x3fc591c17b01bd 0x36628f80d896a7))))) (q (q (q (q (w 0x2a825adca830b4d 0x152445c4aa18dc6 0x2db636889b096d7 0x1e8c41dc83b0ef9) (w 0x28e61e48a388f47 0x6aa5bac6d31359 0x1b2c4ae4b7782fe 0x2e1e08d84fc96f7)) (q (w 0x13f25c7c31907d5 0x3621bdc37b16c2 0x36c27140d98a56 0x1c24555868696c3) (w 0x2f1e036885e978b 0x17021b8c37107d1 0xfaa5e9c5c308fa 0xf043864bcf979e))) (q (q (w 0x4f41c34bd58b12 0x267c5b086be97af 0x2d8631c846b0c6e 0x2f6600a801102a5) (w 0xd8a5edc0ed1141 0xb5c37f86b705a6 0x2f7e05380c697bb 0x20fa5f0c65d0e11)) (q (w 0x2ca43884be39052 0xadc1a3471189f6 0xf6a5f2c2f307b6 0x178a5f3c2b3056e) (w 0x2fa636a86050b66 0x2fae004800702a5 0x2e6e1a68b9b1719 0x1f825f6c58914b5)))) (q (q (q (w 0x94c1b147e19076 0xe225f7c2b7069e 0x269a5f8c05d00be 0xd945c680d1006a) (w 0x12843394bf3869a 0x2fde16c81b097eb 0x2fe63318665156d 0x206a5fdc5b30bbd)) (q (w 0x174c40186871052 0x2ffe32e863d17fb 0x1a1a600c65d0ba1 0x29c42e94c038cba) (w 0x301631189f494e3 0x20125f1cbe31005 0x20ec4004805903e 0x20ee31189b89003))) (q (q (w 0x2912603c4210bcd 0x30261fa83fb066e 0xd92605c0a70609 0xce41624c0d8d6e) (w 0xfd41fd83cb079e 0x304613c8384981f 0x13ec609ca171049 0x15742b18116982b)) (q (w 0x1c007871d0e02 0x30661e582c4982f 0x13ea60dc17d0731 0xb41b54c1d9652) (w 0x196c2ee4c1f8056 0x308e0be81aa9843 0x1b04612c6c51379 0x30a632286fe984f)))))))) (q (q (q (q (q (q (q (w 0x26ca615c6ff13f9 0x174a616c9b90cba 0x1c7457a4c2f8cba 0x2b1e1798ac69863) (w 0x2b1a029c0530bc5 0xfec1b2836b069e 0x30d635d83629867 0x1aec1b34c378b82)) (q (w 0x30ee242809a9873 0x26ea39ec73d0009 0x1b6c2f14c3d8d96 0x278a61fc5b30c06) (w 0xe22620c5fd0bf6 0x28e446c4c4384fa 0x311e05381ce988b 0xd9a624c0a1018d))) (q (q (w 0xbf41c24c4b849e 0x282417c8388989b 0x31461628c4f869a 0x2822629c6ab0dda) (w 0xc644344c558dba 0x1ef43dd4c578636 0x31661d983848f77 0xf5c1c182fb039d)) (q (w 0x316e01881b085f7 0x31762c48c1d17a9 0x21aa62fc2d3068d 0xb6c3824c618632) (w 0x211c18e889098c7 0x319e05484a898cb 0x31a642d831d1371 0x31ae0288057017d)))) (q (q (q (w 0x45a636c0d70d7d 0xe12637c00f000e 0x20a44014c7180b6 0x20a62108c209007) (w 0xe0a610c5b30bb9 0x1ef43ba4c7387a2 0x31d657383e88eeb 0x103422c8b470f81)) (q (w 0x2f541e08a928f83 0x2d1e19c83fa9527 0x31de37e86b30b89 0x30cc35b86330dfd) (w 0x1c32619c3f506ca 0xb641294c798b12 0xcc23f4c7b8062 0x11fe1148c7a8067))) (q (q (w 0xd62140c22b0501 0x18e43784359845a 0x19d631a86748de3 0x10f2338c6350ce1) (w 0x10242da443d880a 0x138e20384e28b6b 0x9fa20fc403083d 0x8ac142427f8456)) (q (w 0xa0e1158282850b 0x195a339c6350ce5 0x18cc32c46578c66 0x94e11482528cb3) (w 0x952128c22904a1 0x1b6450442558452 0x31f636c86e898f7 0x2fd2563c229158d))))) (q (q (q (q (w 0x4141b24bf58c6a 0x190e317864298ff 0x9a2132c22704c9 0x89c1334269844e) (w 0x10361ff840c84cf 0x10a2213c401084d 0x18c433344298802 0x8ee112823a8ccf)) (q (w 0x2bca3efc14b0fbd 0x1b645eb4af380f2 0x2e2636e8b8897af 0x2fba59dc6331675) (w 0x81c6044bef8582 0x2ffe2f58bfe9813 0x2fe257bc40515ed 0xbd45074bf98c62))) (q (q (w 0x1cee39d800485eb 0x12399c7330009 0x1e2415840058e72 0xac63c682b08e73) (w 0x11623c4c7cb08b1 0x1f4422c478d8f9a 0x1f363e984588f97 0x1d5222cc7d508b1)) (q (w 0x1ff43b34755903e 0x1dce3fe87728ecf 0x1f0a3abc7bd0ead 0x20c439c47bd9062) (w 0x1e2641887888e73 0x1e32399c8330e65 0x208c3bc478d9066 0x1f0e41187c48ef3)))) (q (q (q (w 0x123e2c8231015 0x204c15840059026 0x1f2e40987ca8563 0x1cea3e3c7f10f8d) (w 0x1fc43e6473b8fe2 0x1d463d787508f9b 0x1e5a3b7c7af0edd 0x267c00c47978f5e)) (q (w 0x118e23180188f5f 0x62203c4070031 0x23bc00c44038806 0xff61fe80188fa3) (w 0x62202c4050031 0x117400c44098812 0x11a6234801888bb 0x623e9c9250031))) (q (q (w 0x262c00c47d5932e 0x1ff64b980188fe3 0x62405c9ab0031 0x263c00c48139346) (w 0x208e4ad8018903f 0x62418c99b0031 0x264c00c48339102 0x23be4a080189103)) (q (w 0x6242cc8590031 0x5c2364019914e 0x229e479846c802f 0x11b2006c00d08d9) (w 0x243c45340138026 0x1ebe48787ae88db 0x1f422dac22f0b69 0x23c41fe47d18446)))))) (q (q (q (q (q (w 0x1026117840887fb 0x1f523e9c8df0fa5 0x23dc3f847d59206 0x1ff647587fc8fe3) (w 0x204a405c91b1015 0x23ec40f48139226 0x208e4738822903f 0x20ca418c9071061)) (q (w 0x23fc440483390ea 0x229e47188ee9103 0x62427c84f10b1 0x2e241c140199136) (w 0xbd600782f490b3 0x269a39fc61f0e7d 0x27e40068013002e 0x50409c840291df))) (q (q (w 0x50409c89a691e3 0x243e36e85e291e7 0x1eac1ba492584e6 0xd441b34941908a) (w 0x2b9c1f2495b848a 0x262e36189b092e7 0x19744a5498f8d8a 0x90c1b3499392a2)) (q (w 0x25aa4cdc34d132f 0x27b24cfc9630bee 0x279a4d1c5ed0bee 0x283e36089ab8d86) (w 0x2e2636186c71291 0x12d414a8b430d19 0x30625a1c31d00da 0xfec1fa832b066e)))) (q (q (q (w 0x54463583889833 0xbfc05f4c818dbe 0xd41b14c8385e6 0x2fbe5f7834f190b) (w 0xfd45ee82f3058a 0x6c2643cc3307f6 0x139a644c36b08fe 0x3b40b58bb19762)) (q (w 0xb6c32b4c8b8a92 0x1bfc38083630902 0x2afa646c6ab0d62 0x2afe382870105ae) (w 0x96e12d82610f41 0xd9401a82db04a5 0x1c1438086b706c6 0x323e1ef872c8f43))) (q (q (w 0x2fbe1a78bef06c9 0x324619b832b0589 0x174a649c11f0e69 0x1c3264ac65d04be) (w 0x12c422c4c978ae6 0x3f43f84c99895a 0x327635b87029937 0x5aa64fc67f0e1d)) (q (w 0x15d42d14ca181d2 0x328e18d83ea8aeb 0x1a1a652c98f1375 0xa3a653c62f0c62) (w 0x2d3a654c227044a 0x1376375859109ba 0xd4426f814701bd 0x269a5a7c0fd02f6))))) (q (q (q (q (w 0x32b603e8cab80e6 0x263c657c6cf13c9 0x27e4648886a9963 0x81c4304cb3922e) (w 0x143ae4cb5919e 0x32c46524135826a 0x1f3440686428ebb 0x32c653085a2901b)) (q (w 0x32de2a08573192e 0xe1a65cc11f06e9 0xd340a78cbb87a2 0x1e0c4154cbd8dbe) (w 0x17f42fc89e4997f 0x330e2b985a29983 0x9a41474cc58a82 0x15d62a08574998f))) (q (q (w 0x476073811d02c9 0x1c02664c0630529 0xac43d64ccb8dda 0x143ad43b18762) (w 0x1d6e2a18cc2800b 0x258a661c2d304a5 0x1b0c4bd4ccd8d86 0x334612f85d4999f)) (q (w 0x334e1e485810e1d 0x270266ac6c31329 0x16444774cd78d86 0x38c39d45918b26) (w 0x4c00b87fc99b3 0x14244dd4cdb801a 0x32266fc6cf19bb 0x3122670c08d00fa)))) (q (q (q (w 0x23c05f4c4980e6 0x169a672c0a119c7 0xf143864ce78962 0x19c0918168878b) (w 0x324e0948c928247 0x212a5a2c0e11689 0xdd2674c20f03fa 0x169a675c1250792)) (q (w 0x31244d346818d02 0x1b244f24c4999c2 0x51c0a689a699db 0xb94173870e828f) (w 0x1e263c487d685cb 0x27cc4d08cef8972 0x302e1eb8c0a99e3 0x33ce0a881491015))) (q (q (w 0x3e23cbc79708b1 0x3c40b54005800a 0x12642e840f980d6 0x1da441744938926) (w 0x115c22a84b88933 0x255c38d896a88ab 0x38c2a8445792de 0x1f2c39a87ef01ce)) (q (w 0x1c6c4b844b98f9e 0x291267ac9a91342 0x1adc3804cf78c9a 0x18c43844cf986d2) (w 0x33f61db870c99f7 0x177224cc4990dc9 0x134c2284cff8862 0x169424787089a03))))))) (q (q (q (q (q (q (w 0x3340024d038afa 0x341e01c84029a0b 0x94a684c1010fa9 0x19c5e44d0b8c9a) (w 0x3436284898e9793 0x3400b80130fa9 0x344636f8a089a1f 0x592689c1131015)) (q (w 0x2ee414a4d158932 0x7f40c54d1782d6 0x341e1148d068317 0x2b9e1f58ae70dc9) (w 0x336a68cc14f0719 0x15a444b4cdb9302 0x2fbc1624d1b9192 0x21242b4886c9a3b))) (q (q (w 0x348612b838c9a3f 0x306a691c0170809 0xe2c0b44d258dda 0xfdc67b86a89a4f) (w 0xc24188878e99ef 0x19ac13c85de9a53 0x34009881e9a57 0xfca696c9c7002e)) (q (w 0xf441f94d2f879e 0x335e6868cd69a63 0xf92624c1fb1891 0x2ada533c39d14ce) (w 0x2f340b54d0d99fa 0x15ac2ad88ee979b 0x34d637687029a67 0x335c4e58cdf13c9)))) (q (q (q (w 0x1ec450c837499af 0x2b6269bc3e919bf 0x81c1fb4d398222 0x81c67b4d3b8686) (w 0x33de38d834309a6 0xb1269ec65b0e11 0x1bb42f185dd05fa 0x1c14380864d0d66)) (q (w 0x1a4634886fe9a7f 0x23ba6a0c5091395 0x28826a1c4bd0992 0x2b344774d458f4a) (w 0x352637686fe9a8f 0x33ba658ccb10e19 0x236a6a5c5430a9a 0x2e6c1294d4d8b02))) (q (q (w 0x19ac2f24d4f971a 0x354e36589e69aa3 0xa425e6cbcd07d1 0x193437f4d559772) (w 0x3e439a4d57858a 0x353a08ec123023a 0x341a091cc7b17ce 0xef41ba4d598026)) (q (w 0x1d7c6aeca191ab7 0x35863d588069abf 0x358e2be85730f99 0x15ce2be85730f9d) (w 0x1df26b2c7ab06e5 0x2a0c2d14a97952e 0x35a63898acc9acf 0x2ee61498bb902d1))))) (q (q (q (q (w 0xe226b5c0e115b1 0x151c2d14d6d8506 0xce419682c49adf 0x8b411483628673) (w 0x354e3678d529ae3 0xfca6b9c1a5022d 0xe2c2d24d758672 0x626bcc16b1aef)) (q (w 0xfc26bdc1110226 0x29926beca3316ce 0x35fe3f98a658766 0x26dc4648c0910b5) (w 0x1b3c4674d8191ee 0x278460488609b07 0x10ac2198d229b0b 0x348e36789628867))) (q (q (w 0x27d400b80131025 0x362608084049b0f 0x35ea6c5c6cf1379 0xbf413f4d7b8202) (w 0x27f26c6c5e30bba 0x2e7c5d34d8f8d92 0x16d631b85b4974f 0x2b7269bc3bd1a6d)) (q (w 0xd926c8c3c10b02 0x1eac5534c85990a 0x325612f8c95100e 0x28026c9c51319ad) (w 0x14fc3804d958d92 0x298653087089b2f 0x29c0624d998b46 0xf5c6084d9b865e)))) (q (q (q (w 0x367608883649823 0x367e28f86cf1359 0x36862e988030f69 0x364c66b8d9f1381) (w 0x364e2b78d9899af 0x32c26d1c4f106d1 0x4944654da58b02 0x35d65f78d749b4f)) (q (w 0x1bfc6428d0b06c5 0xa42685c6ab0d62 0x19ca3d1c3730f46 0x124c2d24da9893a) (w 0x36ae02584268927 0x36b6247848b0ba1 0x2343fe44938926 0x36be06380c90142))) (q (q (w 0x1ee038807b0ff9 0x36c606380290189 0x169218ac31507d5 0xe5c378457f8afe) (w 0x36d606d84e29b67 0x94a6dbca811059 0xa404d4db9882a 0x2efa014c0c5018e)) (q (w 0x46c1c14dbb83de 0x2f126dfc2571b7b 0x69c04d4dc18cba 0x31c16a802f0906) (w 0x127c21e402f8182 0x370e38e8c32834f 0x310a6e2c6450df9 0x1440294c438dba)))))) (q (q (q (q (q (w 0x371e58085a280a7 0x372649685f71269 0x303a6e5c05f0705 0x12d43464dcd8e36) (w 0x374625a8b949b9f 0x374e1e085811535 0x169a6eac7f31466 0x32326ebc68b1726)) (q (w 0x105c6dc4d0b9a16 0x376661c85c29b73 0x102c6edc4ab08a1 0x1cbc3df840c9bbb) (w 0x1efe04780c8881b 0x24726efc4d909e5 0x92c2e04de18d8e 0x182c3744de38c92))) (q (q (w 0x3642ef4de58daa 0x16cc2e040d98bba 0x37a630b86e89bcf 0x18146f5c5b30b7d) (w 0x31361808c4c9bdb 0x37be0a2814b0fa5 0x37c608981010fa5 0x31ea6f9c27d17d1)) (q (w 0x31c61a686d918e2 0x37a26facbe30ba5 0x16c1414df78e26 0x34402d87d29bf3) (w 0x3626fdc387070a 0x37f636a86050b66 0x1ba26ffc12d09f5 0x1742700c6d50c0a)))) (q (q (q (w 0x290c6fb4a6f94de 0x1540a94a438c8a 0x81c64883f09c07 0x1bb416d8c509c0b) (w 0x2e3438087050d56 0x381e1e58ac698a3 0x2e32704c2f10505 0x2ca45f04e079c0e)) (q (w 0x1c2a705c4fb1653 0x86460c4e0d97c6 0x38460868c4a9c1f 0x13f2709c22706e5) (w 0x16cc35f4e15825a 0x386636589889c2f 0x592645c1e91915 0x3b40f485491762))) (q (q (w 0xd941a88d069763 0x3ac0b24e1b86d6 0x387e0fa81649c3b 0x265270dce1b09e5) (w 0x15242734e218d92 0xef45174e2381da 0x1c5c4b88e258af2 0x37f2713c4011c2a)) (q (w 0x14ac43f4e298cb6 0x38b62008e149c57 0x1c026ddc5791b75 0x7646e34e2f8e2e) (w 0x38ce0988e318af6 0x24fa71ac6c51311 0x385443f4e378d8e 0x38e62848521131a))))) (q (q (q (q (w 0x38ee2008825142e 0x13cc36184151329 0x2c260f78b089c7b 0x1b9271cc4011c71) (w 0x2622609ce151826 0x177271fc6c50a32 0x2c40e74e41885a 0x3916122836a9c87)) (q (w 0xff600b800d07f9 0x13ca668c40119a1 0x163c7214e478b7a 0x39262b487029c87) (w 0x392e4128a171c29 0x210c1f48c9f0b49 0x285c5af87bb0fe6 0x327e58c85790fd6))) (q (q (w 0x592726c71515e9 0x393e27e8a2b9456 0xeee0fa83bb1961 0x388a515ca2b0a01) (w 0x2ef2728c7b314e6 0x2ef6096840103d2 0x33464cc8cd11245 0x168a66fccdf07c9)) (q (w 0xc641f44e5383c6 0x388671089a89cab 0x195a280c12d0a01 0x1b5c3744e5788fa) (w 0x1dce3b987a89cb3 0x170272dc14d0a09 0x18443744e5d8c8a 0x398620a85be9cbf)))) (q (q (q (w 0x2c62592c25f1649 0x4b40b44e638802 0x399e2bc8a8e9ccb 0x248a734c57917c1) (w 0x14244c44e6b848a 0x7cc5be4e6d8d8a 0x39c636289a49cdf 0x1c02739ca4507e1)) (q (w 0x20943724e758d6a 0x39e6284898c9cef 0x1dce0db877306e9 0x1aa273dc1db07c9) (w 0x1bb419c4e7d867e 0xff600983fc9cff 0xff26a4c6451a91 0x16cc2e143fd933a))) (q (q (w 0x3a0e1de83e29d03 0x3002742c12d1ab5 0xb4c5d54e878bd6 0x38fc29289a49d13) (w 0x18a43088cd09c7f 0x33462f48959100a 0x144c4c68e2d1c55 0x1f9e66887e712b2)) (q (w 0x15e44ac8a871c59 0x266432e8e3f1322 0x38ac3f386e90daa 0x3a2e18d868a99a3) (w 0x1f9c6688e591319 0x196c6fe8e208fcf 0x210c73487091332 0x15e420084f916be))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c38b8e3f1322 0x1cac7138e2a99a3 0x1f9c33b8e3f1322 0x26323f3ccd112b2) (w 0x1c2a3f3c7e70a26 0x298c3874cd1877a 0x386628f8e189c43 0x14ac43f8e251c59)) (q (w 0x263471f899112b2 0x188c3744e278a26 0x389c4b887211cb3 0x2e2a3f3c7e71342) (w 0x24fc71783650a7e 0x1aac35889890da6 0x38644d487e70a3e 0xffc71687e314e6))) (q (q (w 0x25c4289898d12b2 0x39c43f3ce2b1c4e 0x1aa424e86a092e3 0x386671c89589717) (w 0x389e3f386c11349 0x3862715c5e90dc9 0x38664b88989142e 0x37aa71cc5e914ad)) (q (w 0x17d44cc8deb882a 0x26543228e391246 0x1b0436185e91352 0x269470c88250dca) (w 0x38dc4b889890fce 0x26624b8c7e7134a 0x17a42f88451085a 0x169c37280630956)))) (q (q (q (w 0x1da43f9882502d2 0x38b409687eb142e 0x22940f48e6d131a 0x155c2b4856507fa) (w 0x105471389a90a7e 0x25c44d086c51312 0x269471f899112b2 0x39ac2e143fd8fce)) (q (w 0x38ec37285e90bfa 0x1b1c49f8e3d0d72 0x26843628989082a 0x1f9c4d2895912e2) (w 0x2ef473c43fd87fa 0xff40708111114a 0x1b143638989127e 0x269471f899112b2))) (q (q (w 0x1f9c4d28cd50fce 0x229633686a087fb 0xff61fe852110fd 0x168a4acc1ef07c9) (w 0xff471a49718af6 0xa921fec7e7134a 0x9cc15247e784ea 0x2b7e18d8ade977b)) (q (w 0x2aba66ac52b1349 0x1b7c1c64e198e32 0x33542908e349c4f 0x38b6139838899ab) (w 0x2b6271bc10b06cd 0x182c5d04e398216 0x2e1e50b8b869c77 0x38f612280fb06cd))))) (q (q (q (q (w 0x942600c4011801 0x191452b4e3f85b2 0x17c42fa89a11246 0x18645764e6b8bd2) (w 0x2684576c4cf0e32 0x196c2bc8c011322 0x285c57584f90ba2 0x262473586e5104a)) (q (w 0x1b0c36289a9132a 0x24fc4c684010d82 0xd341c44c018d8e 0x266436e86c7127e) (w 0x39ae08d83fd1802 0x26844d485b314f1 0x17ec2fe86c1132a 0x285c41286e50bd2))) (q (q (w 0x38d428c89911632 0x100473582731246 0x30044cc898d07fa 0x39b60c283989cd7) (w 0x17a42fe8a791341 0x39e61228b8c9ce3 0x26242d98e711246 0x1b0c36289a9132a)) (q (w 0x285c41286e50d82 0x26342008e6b09fa 0x30044cc86c7127e 0x2d22600c50907fa) (w 0x300471a4e6b848a 0x38d604082a49803 0x5c3f84e718c2a 0x3a364db8013001a)))) (q (q (q (w 0x3a3e07d81090fe1 0xd8a748c2f70ce5 0x2a7a749c245069e 0xca41534a9f864a) (w 0x1b741c24e9584de 0xdc278841e9d2f 0x2d6636e8b5889e3 0x249274cc03904a1)) (q (w 0x12fc6334e9b8b66 0x2c860fa8b2098cf 0x20ca69acd350589 0x223c0068013002e) (w 0x3a7e1ca81889d3b 0x12ee25d84c70025 0x2864263c12d06e9 0x27d40068d869d43))) (q (q (w 0x3a8e0ea8e1c9b0f 0x3a9601a802b053d 0x3a6a753c08502e9 0x122c2144e9b8c12) (w 0x3aae2bc84fa9d53 0x4b41bb87a916be 0x1c5c4744ead91f2 0x15e43658a8f1232)) (q (w 0x13ea757c7ab108a 0x4c4758c7a916be 0x23d2518ca311d67 0x21145144eb58d96) (w 0x3abc47a4eb78f56 0x28cc5ea4eaf8a46 0x35ac0b24eb98f62 0x13ec3f5876903ea)))))) (q (q (q (q (q (w 0x1b3c47a4ebb8af2 0x3afe480851f1d7b 0x1bb416d8d2f0589 0x1c0438287a1053a) (w 0x1c5c3748b8d09da 0x1b64485822315b2 0x34be1d98c7a853b 0x22ec1ea8b370589)) (q (w 0x46c0938c7b189e 0x3aec36c890b0446 0x3443e84ebb9d7e 0x31c45cd8ebf86ca) (w 0xf9a760c34d18f6 0x2740bb818f016a 0x15e45b38ec0813b 0x1db43a8809c816b))) (q (q (w 0x124429987cb08b2 0x42d285a308e2 0x23b415782ad0006 0x2a040dc81b71212) (w 0x211442187bb0eea 0x266a000c58103c6 0x18a415340039d4a 0x405a409d809e)) (q (w 0x18a4374871511fa 0x52447c80018db2 0x46c001809d0fa2 0x2d60848c4a8007) (w 0xd340a081390fa2 0x17cc5fd8904831f 0x1ed45a08ca90bd2 0x63c43981db07d2)))) (q (q (q (w 0x1b646fb89110636 0xabe75d8cd6855b 0x21ca1f3c51b1d79 0x23f415784918a56) (w 0x2374156890107ce 0xbcc47488bb0006 0x313c62683d705f2 0xecc36c834d079e)) (q (w 0xf6c0008bee8007 0x22ec08d83b307be 0x1f440a888f90296 0x2e6c1a6836501a2) (w 0x6943d040018006 0x381c1fd8117013a 0x44748717053a 0x3443e8814106fa))) (q (q (w 0x242c5cd834d06ca 0x16d41cb8c6c8003 0x9c413982c50fa2 0xd344858223047a) (w 0x40475e409d8db2 0xd341b28b9b0fa2 0x5c46b942ad9202 0x1c5c14e83fb18a2)) (q (w 0xd945cd890b0446 0x146c47e429d869a 0x2e6c4398117055e 0x3af21bec34d06ca) (w 0x23a4480837d0216 0xb4c156800f053a 0x41c4809d1a3a 0xd945cd83630db2))))) (q (q (q (q (w 0xd34111890b0006 0x1c542b18c5086fb 0x41443982af11fa 0x3c14e88e906fa) (w 0x27468e82d3055a 0x2e6c36c80010712 0x242c001836306ca 0x2412000c34d0446)) (q (w 0x2fc46f98d910cba 0x21cc3e888fd03b6 0x2e6c0828b651c9a 0xf5445d839706ca) (w 0xb141e588e90636 0xd8c12288dd0496 0xd34111890b0006 0x1b640008df71222))) (q (q (w 0x385c06b8116813b 0x32a42f989050a3e 0xc6c1f487b51682 0x168c6ea8904853b) (w 0x23d42c0854904fa 0x42c47e87d10712 0xa7429480fb031e 0x23a404e889903ae)) (q (w 0xf541e583971176 0x91448882c511ba 0xd8c0008df70496 0xecc0018b9b06ca) (w 0x1b641a6890b0446 0x3445cd87d08003 0xd940008c7b18e2 0x20042e94001869a)))) (q (q (q (w 0x246428f8eb48007 0x147c47a40018002 0x1b418c8bcc813b 0x31c0d180c2831f) (w 0x244461789048347 0x17a411386190c0e 0x265a14ec82515d6 0x1b0448a42ad8226)) (q (w 0x3afa1bec001055f 0x1b0c48043e7990a 0x23d23b6c2450ea3 0xa743a848018d8a) (w 0x17a400089150dca 0x266e18e8ca8932f 0x1b46e6821710e5 0x89c4cd82911222))) (q (q (w 0x1c74707884d044a 0x20025b2c90b0446 0x448a8bcd8216 0x31463608918985f) (w 0x2e32636c12718b9 0x1db600089150eda 0x11fa68ecc6d1175 0x30c35184510b7a)) (q (w 0x1084488884d09a6 0x175418d831900c6 0x1e1c5758ca90522 0x89c372882f104a) (w 0x2fea6e6c8dd044a 0xbfc6e64bfb84f2 0x2fec3a84dcd85e6 0x24541a686dd189a))))))) (q (q (q (q (q (q (w 0x20026eac9970002 0x34413b87d10226 0x313c000891515b2 0x23a46e683629d6b) (w 0x313475a8385079e 0x24142fa8997069a 0x237400089151baa 0x302c7014dcd8eda)) (q (w 0xc1c32d884d060a 0x59c65485d300da 0x20943b4878715d6 0xe0406886e5105e) (w 0x2b6407082270236 0x23746ea89050bea 0x373436f81570eda 0x23a21c0c001122a))) (q (q (w 0xe0c1e783d71a3a 0x373436f88f90702 0xe045e688728703 0xe06000891515b2) (w 0x23d408981010fa1 0x2b641c082770d8a 0x20421c0c001122a 0x191462847d18f86)) (q (w 0x23d2408c6c31202 0x1b04362891914f2 0x137c281801694f3 0x17042df8d070822) (w 0x265c53c44df8c8a 0x24142fd89010b66 0x23742fe89110bea 0x140e00089150eda)))) (q (q (q (w 0x2f361a68c2f06c9 0x52c0b281dd1175 0x2d941f380e111fa 0xd341be891915b2) (w 0x1e1c3b4876d11ba 0x448a86e5105e 0x46c5e688730a06 0x302e38c8c5086fb)) (q (w 0x1aa427d857911fa 0x23a418d891109a6 0x285c4cb811b06fa 0x21346548307104a) (w 0xa445e6887300da 0x89c372882f0f0e 0x1db446e8503044a 0x1c22617c001122a))) (q (q (w 0x28cc47e8d1d8af2 0x134c351865b104a 0x89c148806d109a 0xc6c4888307044a) (w 0x23a441787871952 0x245428188730dca 0x265c3b688dd179a 0x134c3548c0b0002)) (q (w 0x265c474831b1222 0x1b44268ca9060e 0x1e1c1488bcd10e6 0x89411386e5105e) (w 0x24543b688dd0a06 0x2d946284c0b8002 0x22645f08d4a96cb 0x241424985a50b46))))) (q (q (q (q (w 0xfc436e81d3041e 0x23b438683b31412 0x20945198aeb1212 0x32a4183882d1502) (w 0x2f34439806d109a 0x1b9441787870522 0x8941138001122a 0x15e43b688dd0a06)) (q (w 0x302c44ccb6511fa 0x1b944178787185e 0x24543b688dd0a06 0xdf444c48ed8002) (w 0x140c372882f0f0e 0x448a876d11ba 0xc6c408891086fb 0x23b41be889991d2))) (q (q (w 0x1b9441787871952 0x23742818001122a 0x5441f3437d8eda 0xf9e16283cb1412) (w 0x1b7c1a68b8d05b6 0x226411183811216 0x1b9441787871952 0x23742818001122a)) (q (w 0x22661be88f90eda 0x143c13e84df0e51 0x10c42d98669187e 0x174c48244df8dbe) (w 0x1aa4351865b09be 0x23a418d891109a6 0x137e183890b044e 0x137c5c6824b07cd)))) (q (q (q (w 0x41a6890b0446 0xe043b688dd132e 0x22643a886df0a06 0x1b4426837d11f2) (w 0x32a41488bcd10e6 0x20bc412878715d6 0x245411282270dca 0x140c3b688dd0002)) (q (w 0x896036816a8003 0xdf62fe831b1951 0x174a1c0c227154d 0x1bfa1f3c7a7100a) (w 0x39da26fc5610cae 0x1db655385039432 0x2c544004899844e 0x241448085b3048a))) (q (q (w 0x22642f485f10bee 0x146447a480191ba 0x9bc15048998d8a 0x91474982c5153e) (w 0x17f42f888dd120a 0x88c32286531222 0x2452476c5e91216 0x13ea44cc8990a4a)) (q (w 0x144c756490996e6 0x23f400088e5044e 0x2eaa248c4911132 0x80c1fa49978496) (w 0x2dce3b688e896cb 0x29e648085b314f1 0x17a42fa85fb120a 0x17f44884bcd8dca)))))) (q (q (q (q (q (w 0x35d25e6c6e5179a 0x88c1f98c29067e 0x295c47a4c0b9216 0x1b1440888dd1202) (w 0x1b945e685e90bda 0x17a43618a789023 0x124448a8a578dca 0x302c73f83f294f3)) (q (w 0x384a605c90b0446 0xe044748c0b0766 0x239453c882f0f56 0x20944084a798002) (w 0xecc7098c2f9432 0x245400088e51816 0x302e53c89050922 0x302c4748c2f0701))) (q (q (w 0x44728a79120a 0x384a1c0c491122a 0x1bfc1d988ed0a06 0xd8c54f86b707e6) (w 0x242c11182451d26 0x124448a800111ca 0x88e24889150ea2 0x32a41d9830707e5)) (q (w 0x20bc3d587871c26 0x88c46e8bcd0bfa 0xe04488800111ca 0xdf2111c491122a) (w 0xe044888bcd197e 0x88c4748491122a 0x239411188e91002 0x24541c089110002)))) (q (q (q (w 0x188461b42238922 0x16cc67f437d848a 0x1d460f68b7c8703 0x32a442683071795) (w 0x8f415048019336 0x30d414e8b3e909b 0x22ec40088dd048a 0x1e1c70983b30792)) (q (w 0x2404372882f0f56 0x245436286c311ea 0x88c00088e50e2e 0x200640185d2853b) (w 0x89c514865d1be9 0x242e17b8bf49177 0x2404367850b11e9 0x23e4385865b1bfa))) (q (q (w 0x2ccc3d58579108a 0x447282271c26 0x22ec482889911fa 0x4472872d077a) (w 0x23a433b82231132 0x2dcc48a429d853a 0xa7448887130e36 0x88c00088e5044e)) (q (w 0x204452b8904853b 0x88c44c89150e5a 0x3aac09688729023 0x23f428988f91d5e) (w 0x1ea45af82231132 0x44728227154e 0x2a9c50c88251022 0x447283df044e))))) (q (q (q (q (w 0x2404476837c8003 0x24542fe85f711ba 0x88c38d87171222 0x88c00088e88447) (w 0x1e943854001853a 0x89e2bc8b1e8447 0x39ca14ec26f1aa1 0x1244157437d8406)) (q (w 0x13ca000c0011232 0x7744b842af882a 0x204621a85e28923 0xe12439c6c71229) (w 0xcf4153489986a6 0x121416e86569177 0x2396044817491bb 0x2382474c54519cd))) (q (q (w 0x27604e80010da6 0x2f7a476c6b509e5 0xf041f248f5864e 0x23f6238855091f3) (w 0x4470809d10e5 0x15e40fa85a28003 0x21ce36e8bfa813b 0x1692470c3531835)) (q (w 0x46c27d49018956 0x24462bc8383120b 0x19d248ac4b51585 0x246635086a9093a) (w 0x21fa4b8cbe317c1 0x11ec278487f99aa 0x266e0858e8e89e3 0x36252bc5ed0ba9)))) (q (q (q (w 0x1b7460840d98daa 0x290e3898a4294f3 0xa72561c60f1d29 0x119417a429d8c1e) (w 0x2036317880c85eb 0x364258fc9031b09 0x1c747074b3f83c6 0x63e0f8818e96e7)) (q (w 0x16625e6c1fb1b5d 0x17922cbc59708ca 0x38f22ccc5e10d5a 0x17ec4ee45e186a2) (w 0x21c43545e58bea 0x1e44d34bdf926e 0x8f45c64bfb926e 0x1c0078d729817))) (q (q (w 0x15042a284589823 0x40748cd8985f 0x30fe2b18aae986f 0x1c1467c86b51c8d) (w 0x5c6ac4c518e02 0x32fe60687009953 0x6c266ac5690222 0x336638288dd91ba)) (q (w 0x339e13080670521 0x1aa2206c0010819 0xdda67fc64d0676 0x25f4122892104be) (w 0x25ec3228ded0b8e 0x1eac27386cf0816 0x13ec3f18a730fd6 0x1f8e4ab887d025a)))))))) (q (q (q (q (q (q (q (w 0x7cc353832f10ad 0x12f416281650cda 0x1bb43828cdb0c9a 0x228c3808d690dd6) (w 0x23ac3f1853f0a92 0x13ec3f587691302 0x4b429289790af2 0x31f44ab852b10fa)) (q (w 0x292c28989770c46 0x156c3804d4b8dc6 0x2abc41b4d518dd6 0x18945d04d598e26) (w 0x33546ac89749ae7 0x185c41b4d598e26 0x4142bc87e29aeb 0x1b5c54e897701c2))) (q (q (w 0x1c4c6ba8c7d0dd2 0x158c2b4897912ea 0x1c123f1cd590a7e 0x3b46a54d5988fa) (w 0x25d438987e31146 0x1f8e295887d0a3e 0x16c26a5c62518f9 0x28b40b24d75899e)) (q (w 0x36160968166945b 0x343a60acc150dc9 0x48427d4d0f93c2 0x4842118b349b23) (w 0x2cd600084fb09f2 0x13ca6c4c1131b11 0x37366c48daf887e 0x4397875901ed)))) (q (q (q (w 0xec241809881ef 0x15e44e5409989d6 0x13ae5078a028907 0x21b23acc6c113f1) (w 0x371a6eac8490a9e 0x258c4e088cf0262 0x1b0c4fc4df58d86 0x13ea707c9e11c07)) (q (w 0x38f60988e138b12 0x276a723c6c3139d 0x7b444b4e738d82 0x7844244e779096) (w 0x213a73bce7703b2 0x219c009800d002e 0x3a3e2b187029cff 0x1a1434582cb1019))) (q (q (w 0x298e5318be08597 0xde218ac1f10629 0x1c2274ac3c90262 0x8240e44ead8b06) (w 0x384e0938e129d5f 0x1616093858509f5 0x3275ac7c90851 0x13ca75dc4cd0986)) (q (w 0x11c42d14ebd8d72 0x43a34ebf8b4a 0x2fe60008bf88e8f 0x1cba12dc00104b5) (w 0x4399472f8002 0x1cf6000873c8e67 0x1cea39ac0010e69 0x43c7473b8002))))) (q (q (q (q (w 0x1dc600087708f1f 0x1ce23c5c0010f15 0x415847398002 0x4d600081348563) (w 0x2ada686c0011a19 0x46944ab78002 0xec600083b09a53 0x12e208ec0010239)) (q (w 0x400244b98002 0x34160008d04800b 0x39ea000c0011925 0x1c4c4dc4c938782) (w 0x1c4c6a54e7b937a 0x1cec3bd82669d83 0x258c2f6896484cf 0x1f2e3e587ee9d87))) (q (q (w 0x181c1c047ef91fa 0x9cc30485de8703 0x129c0614ec58b66 0x3b1e32682d90d46) (w 0x1bb41c4826b0589 0x1a8a764c6ab0d6e 0x29c2765c2db05a6 0x1d32766c65d0bd6)) (q (w 0x28b2037c06f0e5e 0x4c440474d825a 0x3b3e4ea8017001a 0x34a2768c73d08b1) (w 0x3b4e1f283eb076a 0xd8c60f83511065 0x3b5e10783f69dab 0xdca76cc1d910e1)))) (q (q (q (w 0x98c33283c70446 0x11ee23d8d5884c7 0x1bfc38286eb0ad9 0xa9c01682a09ab3) (w 0x1ac430a85de9db7 0xb740d84edd8d76 0x2e461158b909dbf 0x76c770c1271459)) (q (w 0x3b9606680f69dc7 0x3b9e2bb85710f9d 0xe0c1c3826b16e1 0x1b747164b718db2) (w 0x3ba608984f29c5b 0x3bae35986bb0731 0x1c2c1478b41107d 0x3bb632e85f304be))) (q (q (w 0x18cc31c86ff1b1d 0x11ac7008d0f1ddf 0x3bc61f6846708c2 0x24ca779c2730bcd) (w 0x27f277ac9f5067e 0x18e437f4ef78d82 0x3bc43ac4ef98c66 0x3bc61f68ef913fa)) (q (w 0x18cc31c86c11855 0x27e477dc3ed1857 0x3bfe36e8ec49dfb 0x27e2780c4450b7d) (w 0x1b144db4f038d8a 0x10a2783c9f91e0b 0x26da784c7cf0f86 0x1ac46424f0b8d9e)))))) (q (q (q (q (q (w 0x145c2868f069e1b 0x3c4636589b69e1f 0x253a77ec52b1df9 0x5043d74f138d8e) (w 0x97c1b94f158272 0x17c42fa8ef49e2f 0x2eb612f8bac9deb 0x3c6631b86331cc1)) (q (w 0x131a777c3ed1ddd 0x1b5c4e3865d0446 0x31f44fa86e912d2 0x3a741d9833f0c3e) (w 0x1184233846b1dfa 0x27841f68ef113d6 0x3bf677d89f91dde 0xa3c118861d0b81))) (q (q (w 0x97c54b86370c66 0x1ba254bc5f30766 0x25a478dc6d90c3a 0x3c0434f4a97952e) (w 0x2a5c4fa8f1d8c2e 0x3bbc4f08efd1266 0x3bc44f58efb13f2 0x18cc31a830707da)) (q (w 0x1c8478e4a978c6e 0x3bbe31b86330c6a 0x27e2778cf191e09 0x3bf67778efb9856) (w 0x3bf478ec71b1ded 0x25a2777ceef13f2 0x3bf612b825f070a 0x27e278fc4151e09)))) (q (q (q (w 0x17042e28f1f0dce 0x18dc319828f0462 0x3c7e49989f50be6 0x3c1e30e84151e0d) (w 0x3bf436c8ef113f1 0x3c1c2e08e99069a 0x25a431b86330572 0x384a778c93304be)) (q (w 0x23543728825142e 0x1ebc36f814b138e 0xd3474e80d11dfa 0xae41288f1515b2) (w 0x17cc235846708c2 0x24cc12f89690706 0x1e2425b4efd84ae 0x3ab42bc858708e6))) (q (q (w 0x197460184fb0d16 0x3c4a3c4c99d0c5a 0x18744fc8efd049e 0x18cc77885bf0b8a) (w 0x59a778c9f50c6e 0x3bc478f4efd8ed2 0x27847778a97060e 0x34742898d2c9de3)) (q (w 0x27e43918ecf0cba 0x1e0c519882b0dca 0x119c2308ef10efa 0x3bbc4fa85f308d6) (w 0x3bec777c93313c2 0x3c4430e8f189de3 0x2752778c9e11de2 0x3be44fe4f078a4a))))) (q (q (q (q (w 0x3bbe7778ef11e2b 0x253a778c2830709 0x1c5c77c4f1f8da2 0xe146fc83869e43) (w 0x27d45ff89fc9e47 0x335a792c7210e2e 0x3bc2793ceef0b6e 0x3bc636c8c71069a)) (q (w 0x1df2794c6cb13f9 0x4b403682930bb2 0x3c42795c25f0bde 0x39fc795888f0a46) (w 0x3c545ff89f50686 0x3bc44b4825f1e4a 0x119c23082bf060e 0x24cc2e48a9708d6))) (q (q (w 0xe1254bcf271dde 0x2ffe1a68a091bf2 0x2a5e7778a971c05 0x18f631e85791b81) (w 0x2a5e7778a971e3d 0x29b440d88270dc9 0x30ac38e8ecf096a 0xcf473f83071dea)) (q (w 0x1974230846b08ce 0x27f454b833f13ea 0x206c79089f89037 0x147c788481b93fa) (w 0x135c36f86be952f 0x30ae1a686370c72 0x206c3acca970eb1 0x184406c8f069037)))) (q (q (q (w 0x206c4f586370c6a 0x37e609685d89b83 0x2f0a75ac73d1d69 0x1b742f3838d0842) (w 0x3bbe1a68f129787 0x181c778c6c31a1d 0x37044fc881b13d6 0x206e230846708d6)) (q (w 0x3bc277ac6d3129d 0x3bc636289b71e32 0x11ac6e089f91036 0x3bc240dc46108ce) (w 0x1186235846708c2 0x370631986390df9 0x3a662e08e990b7d 0x1a7a778c12f09f5))) (q (q (w 0x3644ea871f09aa 0x3c5631b86330c6a 0x135434f87191ded 0x3c544fc86330c6a) (w 0xafc15c8345068e 0x16fc4f04f1f9036 0x18dc319843f0d86 0xd141a38f1513f2)) (q (w 0x3c5615f881b0572 0x3c9609881e31a6d 0x73c0e881fb0311 0x15c79288d50313) (w 0x271c2ca800f00b6 0x1b6c4b483d904fe 0x18d42ee85990dba 0x18dc23584670586))))))) (q (q (q (q (q (q (w 0xd1478f89d5060e 0x206c4c082bf0572 0x7d40968d3683a3 0x15e471284fe87b3) (w 0x74678a81d09a6f 0x278263acc750dc9 0x180c7074f158d86 0xae41a381d10c16)) (q (w 0x383a0e8c81b057e 0x383e0e886130c12 0xafc4f08a8b0b81 0x2a2e31b86330586) (w 0x253a6b2cd65105d 0x3c7e36386c31516 0x3644fc8f2583a2 0x18dc4ea86351c1e))) (q (q (w 0x3c943048f149c1f 0x14944fc41d183a2 0x74670781d11e4b 0x383e1e081db07d1) (w 0x3bca793c09b0181 0x3bce31b86350dba 0x3cae4fa834110cd 0x219c1a08a2913e9)) (q (w 0x26044ea81f71e5b 0x3cbe0e889eb1036 0x28cc0e88a2913d5 0x3cc640d8981077a) (w 0x31fc4fe83a5129d 0x7c4459888f1d1e 0x27d41a0886703d6 0x3a0c1f48f2f1e62)))) (q (q (q (w 0xc1c3198639077a 0x28cc358881b1302 0x27aa741c82f0f76 0x3cb651981d11e5a) (w 0x28cc50b83070f11 0x1e260e889eb0be2 0xd8a797c34d0709 0x2d841c44f3386a2)) (q (w 0x3c9279ac6d9069a 0x144c4e34f379e3e 0x260418383d91e73 0x2754295888f1036) (w 0x144c79a8ef49e77 0x3cdc79d8969136e 0x223a79bcf1f13f2 0x147c79b4f3b8a56))) (q (q (w 0x278279bcf1f13f2 0x142c7884f3d8da2 0x1c4c7944f11938e 0x147c26989b70d3e) (w 0xd1c1a286330c6a 0x3cdc15f881b0572 0x1eac12f8aa69e53 0x19943c54f37905e)) (q (w 0x27e478c8f149e7f 0x3ca44fc8f051e52 0x6261d981889e33 0x3012794c1f507d1) (w 0xafc15c83470cee 0x3c64314881b1e32 0x141426b8f049e83 0x3c6226bcf4113f2))))) (q (q (q (q (w 0x2b8226bc4d70882 0x206c4c083bd060e 0x7d4787888e9e87 0x15bc2c689d51e86) (w 0x2092787c81b1302 0x3c3c26b86e51d06 0x3d044fc8f190bd2 0x3a0e30c8f1489af)) (q (w 0x1db2787c6b106c5 0x3d044fc8f190bd2 0x24cc12f881b1302 0x135e0e889eb09ae) (w 0x140e12f850306f1 0xfa479881f11e55 0x1b9441788250f76 0x4fc44785031266))) (q (q (w 0x17a418384d70236 0xef40e889eb1e32 0x206c4c08f4113f2 0x24cc12f8d64827f) (w 0x77c4fa88670682 0x20943dd83e91e62 0x7444f58307105e 0x1b9440d8981077a)) (q (w 0x3d044fc8f190bd2 0x135c09f88d489af 0x253c61589b6827f 0x25a426bc6c70d8a) (w 0x4fe7a089f9027e 0x27e41b2810b1e09 0x186412945039e82 0x3cb45c68c85068e)))) (q (q (q (w 0x20943dd83e903e2 0x140c44786e5105e 0xafc15c83830766 0x27e478c85e9060e) (w 0x1db640d89811e82 0x52c0a28f0d0f5d 0x26044478c6d11aa 0x1db409f89c71036)) (q (w 0x23406045038a06 0x27544338c1f09a2 0x79c0fa81f11166 0x1b9441787bb07d2) (w 0x52c0a2888f0f5e 0xf6c0df81c5027a 0x1db428183850766 0x17a418382c3057e))) (q (q (w 0x26047a089f91e32 0x3d044fc8f131036 0x1b947968824837f 0xafc1a580b3068e) (w 0x206c78c85e90572 0xef40e2cf4113f2 0x206c4c081bf12d2 0x1db630d8f148a07)) (q (w 0x140c7a089f91e32 0x24cc79b86e48a07 0x17a40df89690a06 0x27e40e889eb1e32) (w 0x6fe40d89811e82 0x1b9479b8eef12d1 0x27ac78c85e91266 0x26047a089f903a2)))))) (q (q (q (q (q (w 0x3c643b681bf1036 0x25a20dfcf4113f2 0xecc1de87891b7a 0x27d41a581c50166) (w 0x2094415881d037e 0x17a415f82b90dca 0x206c4c08f4113f2 0x4fe78c813f138e)) (q (w 0x6fe02882990505 0x18cc14d82970b81 0x2b820e2c13f0c6e 0x2cb40fa88d50312) (w 0x27542ca888f0af2 0x119c16185190a42 0xae41a2830708d6 0x16c007881b1302))) (q (q (w 0x14244e3828300ae 0x20bc3dd82bf027e 0x27ac49985f50dca 0xa6c230418983a2) (w 0x6267828189027e 0x2d2435f84e91e15 0x18e414286d9069a 0xa5c0e88637057e)) (q (w 0xa6c545818913f2 0x6247924297827e 0xc1c0fa8a988533 0x25a412b881b1302) (w 0xa644ea829704e2 0x6244fc8f3b027e 0xa661ae83ea852f 0xa5c4a781c51e79)))) (q (q (q (w 0x19dc6028c7c838b 0xa0440d82b9068e 0xafc0e2818913f2 0x27f214bc1d1027e) (w 0x13d414b87131e22 0x253c1a686bf09c6 0x11ac31c84e50da6 0x206c15c83470c6e)) (q (w 0xa0436c8283001e 0x74409f82bf038a 0x26da09fc18913f2 0x6244fc813f0a3e) (w 0x4b460e8d1c827f 0x271c0c4c65d0af2 0x3644f586e90dae 0x4fc35089f50c6e))) (q (q (w 0x14ac44786330c6a 0x31f44b441c59e0e 0x2a5c4fe41c5838a 0xd920e8c1c50e2e) (w 0x250438742818216 0xa5e2bc812d077a 0xecc1418ecd1515 0x95c2718c7b001e)) (q (w 0xd3479a86bf16c2 0x27d423582bf0c72 0x275406c89eb0e26 0x18dc31a81c50e2a) (w 0x147c4db8ef50db2 0x13d42bc829712d2 0x18d406c89eb0cba 0x223c38989f50c6e))))) (q (q (q (q (w 0x27540e889810a56 0xa6e79c81c50e2a 0x111458542b99b1e 0xae44f085bf0a4a) (w 0x4fc31b86330c6a 0x71614d81d1038a 0x15e469b85cf1665 0x74609683bd052e)) (q (w 0x363a14dc31b1dd9 0x18744f042b99e42 0x298a15cc1c50572 0x71215fc58103ba) (w 0x712161c9330c52 0x359c1f54345980a 0x3be431e89fc86bb 0x26041a2831b0bd2))) (q (q (w 0x18444f582c30572 0x271c0e2861d13c2 0x71628981c50dce 0x3c1a15ccbc90e75) (w 0x2cac5f041c5838a 0xd1675b8f168587 0x119e5148adb07c5 0x3bea235c03504a1)) (q (w 0x15e42804503838a 0x27d478e89808a03 0x1c2231bc1c513f2 0x140a31ec57d0cc6) (w 0xc4414a45038c6e 0x5145a94235846a 0x295a31bc4db06aa 0x219a130c261084a)))) (q (q (q (w 0x7d40f889d509aa 0x18d474186a28daf 0x27e44fa813f0c66 0x11dc25c46e7838a) (w 0xa4c0b580450046 0xc6403680b90176 0x169443385310afa 0x1b9c25584d30b4e)) (q (w 0x1da43c387571502 0x18b4372882f105a 0x140c0fa8933133a 0x1d644fe871913aa) (w 0x223c0e289f913ea 0x8c2f484608047 0x3c0a011c1c513f2 0x133c3524045838a))) (q (q (w 0x4fc31986350046 0x14fc6e0446193ea 0x1b944168a810b4e 0x12ac36b846113aa) (w 0x8c35086a50bd2 0x27d409f86330c6a 0x7144fc888f0a06 0x592011c75913fa)) (q (w 0x714701413f8002 0x11de5458f1288c3 0x7144fc89e10c36 0x8e01189f508c2) (w 0x13e2230c3b70e15 0x157478245038916 0x27e431986390e06 0x27e477b89d5038a)))))))))) (q (q (q (w 0x1b425b4531838a 0x5ac035873a896f 0x7a472488b28c5b 0x1c2231ac6330c72) (w 0x14244e346798cf2 0x1c0a373c5790daf 0x18cc31c85a30a7e 0x17f4372882d1502)) (q (w 0x18d40e289f90046 0x223c4fe8045136e 0x14c402289b70dce 0x7144fc86c11266) (w 0x484095873c8c67 0x27ac2108ef28c6b 0x18e60118be109f2 0x18e2373ce2b1e3d))) (q (q (w 0x1b9c4128a33142e 0x18e60e289f90c66 0x271a373cc990b49 0x7144fc863909ae) (w 0x71460a89f889af 0x11da31cc88f025a 0x8c31985e90bee 0x2f82011c1c513f2)) (q (w 0x18ce41284779466 0x14244db47598dca 0x8c31c89c7008a 0x37fa011c4d712d2) (w 0x1b9441284d7942e 0x1db62a78bc08c73 0xdda011c5790045 0x3c4c12d0082)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(1,1337629569448730662),(2,207993875794555023565875363844),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,129202817605719),(19,89464347885020807342129157),(20,515044718053547161499015979150),(23,66800826099900788803485832),(25,108313439240333),(34,1925205),(41,9076843046387410083975),(55,19948751844240868136501252),(61,7084310912915574169664),(76,4482939936853616213817596201468037),(78,12986944727638753157145),(90,1031423832416788613),(108,9187550532977523703905),(123,163423802254450952530827460612),(124,10330559509787811454981),(131,689132662241525788),(142,983009019136208714960300400665),(145,616563055420211393316076634262),(154,212945636025492529259076435972),(159,983009018435182895615164186628),(163,9150553421901131186296),(193,9224371956933029240979),(196,4169428084752130695193),(197,65893578449967793822720146),(199,2398355975300804935697),(206,240186059803931909357631078412),(209,62870636581021727692275848),(211,1035950524204638342),(223,1035925232752582793),(226,2040043),(229,67102393593621030745907350),(232,3800466176181140906009),(273,20871757886),(274,10330361346455935025169),(275,436896996973273126),(282,89464348029149190027550728),(285,10773348927599370608644),(296,810742502202318980),(297,1026915284316102788),(298,1026919682631049348),(301,2150190453584585897409895756611588),(304,108203325431501441642864647),(305,6912663599),(306,10846928735012546469894),(307,252559716987521837668862312452),(308,10847144912193109417990),(319,819750800968704134),(320,117110136520857),(321,1035923583082487942),(322,1035927981531652230),(331,4058720593213074628633),(332,96716463884617087231197205),(333,34155954726160522683949092),(334,9076883578782177681577),(342,959366238378991749),(343,1031445275242807444),(344,1806001728584532012),(348,8215069155850231684807248299835396),(351,4169428084751660736537),(353,508963389050642502),(357,500916249433740747871160036878566971506754),(370,210013029539887),(378,557135889458790364289495687303),(381,8191178623676855869590),(394,11806208974138261053457),(412,8892384591956164354210),(418,508963386902896681),(428,837769598330101906),(430,29319919527907518755242016),(440,19647332212727234408218646),(445,3210048754887929675798),(446,70729281683396361897369753),(448,1108016365720871127),(449,104465886920854),(453,2892057),(472,307041168527758110209454997532),(477,29319919527907518419558425),(482,210013029621791),(492,3579060199205053530137),(499,1400679964231917606),(510,1491011),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(518,30225949706249592599789572),(527,1026937276964839556),(531,1468220762757849094),(532,1468229558850871302),(537,70730204196258027511496836),(542,1035945575865442438),(554,1513271053555212304),(555,9482446177196128600118),(556,15053020595190753755202),(558,923326993851793540),(560,210014103412795),(561,932334193106534532),(563,4169428067158266970160),(564,986377388634980484),(565,810742502202318997),(566,119860593524899),(571,227056735281246),(573,140754468577477),(575,125355601207437),(577,1117010363385913439),(584,12986944727638752878617),(585,108211847831768195266109472),(588,18858582120),(603,831924723608170158328480210953),(604,168797668150216573936684183442075429158916),(605,1053966022494265479),(611,1396163717401862169),(619,1860038328989442073),(622,1139531116677685405),(623,633901773896658352168423366828),(625,981902380739747986),(629,138555109965948),(632,125359158239381),(640,12618009843414642122777),(641,1540282755446349903),(664,1925216),(666,10330415389651463372805),(668,554661822473859659052858130574),(697,14610298741271156064322),(698,12986944727088862855199),(703,12986944721041146249247),(706,1540281106178498585),(712,9150589481488032718968),(715,123160269340830),(716,1071984270166769830),(730,15436906723),(748,227052842434582),(749,8117288055794293702803),(752,1031423831812808851),(754,1035953266741813289),(790,8215069155849715135436939159814150),(793,207265525981278),(794,15089828501747556081668),(795,959367336615452819),(796,4464580491881843449881),(798,210013633912911),(801,13429788191944442740780),(810,6715340009791994380304),(811,1080994217999302828),(812,1135039063399170220),(819,13503521126143398363182),(824,131957436235982),(825,131957436039342),(826,131407076245678),(828,1720437187378135121),(832,106389641581193717604556832),(840,9445872513900143829169),(875,15772328022),(883,8276094662233603991441755060322336),(888,138555311210682),(904,495447641896239126),(919,1751936540138848260),(920,117659824472149),(921,1769950938648330244),(922,1787965337157812228),(923,140750441799847),(924,1751958533056086060),(925,1823994134176776196),(926,1842008532686258180),(927,5213203265182545509298726564601992),(928,2793793),(929,6715326459403781218327),(930,1544791853705510950),(931,945820043848148902110520942636),(932,3547445),(933,62870636653085369849487502),(934,3468379729263694389268),(936,12987016787982039621649),(938,3481873),(939,3547409),(940,544997684298965086),(941,1585320401255530525),(942,16644866260),(945,1855518784631472160),(947,3514649),(948,3547417),(950,12987070831177568067609),(951,3350811),(952,1842030525603495980),(953,28412044404924499362005014),(954,3547423),(956,3252519),(959,2531625),(960,2810177),(961,3481897),(963,3547433),(964,11437373169105750794247),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,188029843783767),(971,11252991316006586122306),(973,2531609),(976,9445872501804106162344),(977,31434358953966020570939400),(978,3137847),(981,3547447),(989,3547457),(990,3187015),(991,62870636653085369849487496),(992,262473514794756239832709087236),(993,3252551),(994,3252585),(995,3318087),(997,12876304794493026664514),(998,14942340130748496445506),(999,14610298737421724516418),(1000,3006791),(1001,756685010740740136),(1002,1026900988382969956),(1006,29319919505397767626555414),(1007,869295344739147911),(1008,2810153),(1009,9335174030108285902912),(1010,140754200363239),(1011,8560329674634894049415),(1012,106389641590200916993515552),(1015,20605184100368234344513846969725632540),(1016,954843394345042004),(1021,125356539822133),(1022,864771401797632064),(1024,1896075923242672166),(1025,3449191),(1026,3481959),(1029,1134987379439861884),(1030,307042076661112988414421516332),(1032,9076843046387410321543),(1033,1080944183911415920),(1038,3481969),(1039,963850593599782998),(1041,819735405523927094),(1043,3449209),(1044,9076843046387409870919),(1048,1035908187637710950),(1049,684627416702812184),(1050,3121473),(1051,125357211164736),(1052,125357210992693),(1053,1121524414547886164),(1062,8560104498502420471974),(1063,657604719426961424),(1068,8634116662475879710870),(1081,8781695141208258961583),(1087,548888),(1088,1008886589873487968),(1100,1107989974488637606),(1106,77380144848956864486310063),(1107,810728206269186100),(1117,8560158537849188262024),(1118,711649014467035166),(1123,7822108621017824526366),(1134,72544293960510360868069524),(1136,9224227823600595624093),(1138,761196308224721044),(1140,12987016787981436035104),(1142,1130524467044843668),(1143,1117012568181407864),(1144,7268841412844082880644),(1145,9150409303414520447096),(1146,62870599741582824055120008),(1148,1441187618913255455),(1150,105181121517887267174752284),(1152,1585381974309847072),(1154,188026622558295),(1156,423386197419933718),(1157,131957435982001),(1159,8560329705973257527462),(1160,12618428730962988507223),(1162,15827815375333310595089),(1164,77380144848956866029813934),(1170,8560329705973257527465),(1196,11806353092076257116189),(1197,1031423831812767891),(1208,197369921331294),(1209,1697892797807820832),(1221,125358553636948),(1223,15302557817),(1225,1080990366486618164),(1227,9335097462319832539309),(1229,815235655193903188),(1231,8855464076159304409142),(1233,1080990362527146085),(1235,1116972980930379896),(1237,138553766936697),(1282,8855473083358559150134),(1283,99517413433477),(1284,1107989974220185750),(1285,99517144998021),(1286,210013029589023),(1287,16913301625),(1288,8523332619641111781512),(1289,28412966809682178847457288),(1290,12618009843414641926169),(1291,3383639),(1292,3383607),(1293,154485544902678),(1294,2287643980713353723924),(1295,3136194219649335025689),(1296,210013230915615),(1297,3416445),(1298,1071984270166614182),(1299,10330568524683647590420),(1300,210014305050686),(1301,28412966809682178847457300),(1302,3468379716618840883220),(1303,23019110462),(1304,423386197889835039),(1305,3383679),(1306,436896997979717654),(1307,51682885484566),(1308,5838921759),(1309,194071185047614),(1310,8744567407048492089396),(1311,8744711522236567945300),(1312,1157564209166024768),(1313,1139547611097506012),(1314,8633945526239057166495),(1315,136901277941812),(1316,98964100251700),(1317,105561170018368),(1318,136349710483540),(1319,10268639316),(1320,136899398893592),(1321,83570937462808),(1322,8053751832),(1324,8053850136),(1325,9150310206077084893214),(1326,6678505073388205277318),(1327,2892119),(1328,23690330206),(1329,4169428084752600662048),(1330,27717525598),(1331,3468280653921994932253),(1332,10268442708),(1333,1855536379099480096),(1334,111225640025578959729721392),(1335,1544795152307773510),(1336,4058752127208505458726),(1337,3416405),(1338,1049422284114919448),(1339,9335137996365948010692),(1340,1040432131183337631),(1341,105563384610880),(1342,3579091739247999762464),(1343,9076843046387410722982),(1344,3514721),(1345,2892097),(1346,1445708813008764960),(1347,23019241566),(1348,29319919473864323226796064),(1350,100065826471990),(1351,210013029670967),(1352,72845455256526777146785932),(1353,391848904930623519),(1354,495431697299800096),(1357,1720437186975481918),(1358,16577372308),(1359,8633945523490613698722),(1360,136901278507060),(1361,1441187618577842208),(1362,1153054008711389344),(1363,170428664832038),(1364,6198795141428650868776),(1365,3137905),(1366,9150274193224595308596),(1367,1153060609002873052),(1368,140754468831411),(1369,125906229543081),(1370,8855126288044705611828),(1371,262470492037476332793191841836),(1372,12147990675),(1373,14295670931),(1374,968383332164452484),(1375,77380587561800835177758882),(1376,1585320400987488288),(1377,1085494515534733448),(1378,1697892797337960480),(1379,1053947328648847525),(1380,3416373),(1381,194070111068215),(1382,1153060609002676381),(1383,10268639318),(1384,8855464059666629992472),(1385,436899747228860448),(1386,8781695141206178586793),(1387,855784546259771542),(1388,12282405012),(1390,4058707070319363227680),(1391,34155954856766561614897184),(1392,423374103261872160),(1393,8449599694787132596372),(1394,127554691555464),(1395,4464580475937112850464),(1396,1139543209829277856),(1397,3383655),(1398,1139543212849668321),(1399,116010759012502),(1400,8560320698775009263749),(1401,127005405552775),(1402,1153060609606819997),(1403,69822808711137822655037572),(1404,8560158544446727987336),(1405,77380587593332631719485609),(1406,4169428067158266871840),(1407,227055460081686),(1408,194070111248406),(1409,3579091736498750619670),(1410,1085473624411127944),(1411,1153027619291373721),(1412,11806353092076122857501),(1414,1585320401323089952),(1415,106114617499808),(1416,2629929),(1417,125358553669716),(1418,1044961022799683748),(1419,9076816018191502762162),(1420,188022998622278),(1421,963862685744357416),(1422,9224480046622218576019),(1423,9445759892567874109456),(1424,711652310518341665),(1425,63475173286816934754680979),(1426,31133418915278655752429609),(1427,3449175),(1428,188573828309086),(1431,227055460081734),(1432,210560637919270),(1433,51681207705638),(1434,465523892308108917260761160676294680166404),(1435,125906363785389),(1436,623994323983129723818510745796),(1437,76171182140357687318487176),(1438,8560320698775009403044),(1439,495449289687171103),(1440,3449129),(1441,279807093712985176152765308945),(1442,959382182504931349),(1443,1153054008711422112),(1445,138548666343448),(1446,125354526810136),(1447,968373436358566035),(1448,9335097462319832735940),(1450,23690199102),(1451,549703412597448901392638066830),(1452,9224412492627606724791),(1453,1445708812874547232),(1454,29319919527907518889558048),(1455,3514711),(1457,1544788004811014176),(1458,1153027620230914201),(1459,25637150814),(1460,14094420458439691124830),(1461,9297861642867715055701),(1462,125358553333813),(1463,100617461932165),(1464,616564868735153834017265303702),(1465,76473192180267822683013265),(1466,117661971955765),(1467,8117553768722198667412),(1468,1153027619291390109),(1469,116560447381558),(1470,12987016787982039646225),(1471,1153027619224346784),(1472,10330361346455935041553),(1473,117658348167263),(1474,9076816018191838306482),(1475,227059285286982),(1476,15302295673),(1477,9445818463007429746864),(1478,12282405028),(1479,11806208974137992675345),(1480,8634116660276118233255),(1481,3023201),(1482,279807093712985204193264795680),(1483,138553766936661),(1484,131956697071701),(1485,12282404997),(1486,15302295637),(1487,3449113),(1488,1139547611433148648),(1489,1139547611433074881),(1490,8707655931444088512657),(1491,1265547233580154912),(1492,29319845686869884097691656),(1493,9335097462319832473764),(1494,93695551328666361425813529),(1495,864776896871931929),(1496,3579051193653321211926),(1497,138550545711189),(1498,869295345208918175),(1499,391851654179504150),(1500,257506036793998641153001570312),(1501,188029843808343),(1502,8560329682331811217544),(1503,12986944728738130296861),(1505,56829324605287432133439569433671221335),(1506,4169459615997977411632),(1507,8264789916147530276873),(1508,10330424401798990340103),(1509,869299193499607185),(1510,4219216619733235869011128433573952),(1511,19647258394216945212899348),(1512,1126004372998119578),(1513,1044961022799618212),(1514,210012559908895),(1515,9187334333253817720985),(1516,963859941059395735),(1517,6715317451105014849557),(1518,1153060604975915181),(1519,1116968032187777040),(1520,210014305050718),(1521,3137895),(1522,8855301951524280008862),(1523,105565935476894),(1524,1121523316177813670),(1525,963857191877664901),(1526,74959341208183481526050880),(1527,125356876406952),(1528,1107994922022486151),(1529,9150409318807683252344),(1530,131957435981998),(1531,8117346605888185802900),(1532,33551491928950896100589612),(1533,9150242661430939549736),(1534,34156213174255431560069158),(1535,74357424264358147300638888),(1536,991299),(1537,13577312604388730921008),(1539,9076870067985174544455),(1540,9445786914165840142481),(1541,100617462063273),(1542,16845807764),(1543,77380144839928223144100000),(1544,8154415732221512163463),(1545,4464580488032411901977),(1546,544992735825420310),(1547,76473782476078179308183687),(1548,77379886400858107520745617),(1549,9224227823600260079773),(1550,210562785665046),(1551,12147826821),(1552,9076870068535266418886),(1553,8117409653534122811540),(1554,138552693194873),(1555,16913170553),(1556,1153060609606951141),(1558,1080990368634101844),(1559,123314344747336099095494722),(1560,1139548159779283101),(1561,77380587377131808972079252),(1562,15235195044),(1563,14942159953224739758086),(1564,124806717800596),(1565,1067447680156934276),(1566,136353669947512),(1567,9445872508951536083101),(1568,1080989263015518249),(1569,1040432131183132807),(1570,1116979577060253751),(1571,67102393539577835217404049),(1572,614081130122138649675026276472),(1573,1031423832416747653),(1574,1108016912255041711),(1575,1107986125795221654),(1576,77380587539282839456882836),(1577,626473528607483721824894992534),(1578,1040435979809628310),(1579,1080943079768596521),(1580,1107986125593821247),(1581,8117310574342186369157),(1582,47833118138390),(1583,8855301943827497287845),(1584,9150233644881339097129),(1585,1153060607593128101),(1586,8855121781692070961176),(1587,8781650092015765151889),(1588,8855391997672062066729),(1589,6494006103054195196039),(1590,47833118138393),(1591,954848893111279751),(1592,1121500773102297223),(1593,869295344537821334),(1594,4464580475937247068192),(1595,77380587570812985120686244),(1596,210012559884319),(1597,1121500773102297238),(1598,140754200363191),(1599,99517748977817),(1600,532369531816794499237045960839),(1601,7047444454062500708488),(1602,12148162693),(1603,5192923326925279062997258722361504),(1604,68916889100670197430460564),(1605,3579051193653321211912),(1606,9445872512250809188533),(1607,1157561459784024129),(1608,8633945523490613641361),(1609,1441187618913247257),(1610,4169432591648816554025),(1611,210013231210558),(1612,123314603042287727034376258),(1613,64079746868077093224218708),(1614,139104060407987),(1615,34155733464315228689252384),(1616,10330320812410021150725),(1617,11806425149670160670752),(1618,136354744402004),(1619,1657386792460812336),(1620,8634058124478226407589),(1621,9150242665829321703544),(1622,1116972981668618360),(1623,136354743648341),(1624,436900847075967008),(1625,9150454357554480742416),(1626,8412584580857035210768),(1627,436899197338763296),(1628,1396149973036507155),(1629,9076667379610442522774),(1630,968380035039142047),(1631,1153060607593193620),(1632,1117018059497611305),(1633,1026918033095172228),(1634,1585320401255964704),(1635,49187399129987718660769329979488239622),(1636,10921089541962830520356),(1637,140754468700347),(1638,125356540370998),(1639,125357211459648),(1640,210014103412791),(1641,1720435537305067551),(1642,1153060607123431581),(1643,1867862),(1644,633901773527669423096294776980),(1645,981897982156210240),(1646,136353871233108),(1647,2398355985748178763798),(1648,7674638256169058181253),(1649,53199119357155448965939336),(1650,435807185773826451725500874887),(1651,89464348038143194538647559),(1652,869283249304879120),(1653,170427993546777),(1654,136354743689336),(1655,277330608654923736974124138512),(1656,72539681652918763341316112),(1657,9298127387684947132540),(1658,1157493281471881280),(1659,626470506293155368230098034833),(1660,9445872497403442266260),(1661,25636462686),(1662,210013029670971),(1663,77380587593332631719485585),(1664,8892375587506359509128),(1665,1720568578212225056),(1666,207993875794555024665588318212),(1667,108312969494662),(1668,68916630846242718391238756),(1669,9445872512250003497128),(1670,63472786966907651102848931733105393708),(1671,1026940575633997924),(1672,968378385771700374),(1673,76170185763930494244798588),(1674,4464580457792821968916),(1675,257506036793989633953746812936),(1676,74356870862035935812698271),(1677,9335047883681737981980),(1679,8154420226473410658320),(1680,9076653868811560337447),(1681,125356540076086),(1682,9334908288042517389469),(1683,1589788262325731336),(1684,14905446628855839596585),(1685,74357830281905344559374511),(1686,981902380337037398),(1687,1121496924677128255),(1688,1153027619761291423),(1689,9335169515514481582200),(1690,76473266007791356970631330),(1692,117110270763165),(1693,9445818439365110784145),(1694,25637544030),(1695,42540427923886377548699149859670245538),(1696,136353737015382),(1697,1117025213370474616),(1698,170980568129567),(1699,633901773822875873974378799224),(1700,1153060609002873019),(1701,1153058409979240617),(1702,1134993975838253151),(1703,1026921332502528168),(1704,140754468692125),(1705,16913301589),(1706,10367538566328553340936),(1707,633901773896662859063967989922),(1708,77380587570810235804811420),(1709,170428664832022),(1710,227053513662486),(1711,154485746229270),(1712,2941239),(1713,14942340134597927993410),(1714,207262103035942),(1716,1139547611097309341),(1717,12282404885),(1718,609136019315345003808069697670),(1719,12987070831177568526368),(1720,1482915),(1721,1139547611433148585),(1722,9445818456959444811936),(1723,1265564827913945120),(1724,29319919473846178935898120),(1725,959366236432547868),(1726,1860092760788566110),(1727,23690993758),(1728,9445687834968802443280),(1729,125354929463326),(1730,10330568524683177787400),(1731,1080983771162443888),(1732,7859209291242790887558),(1733,138552693194853),(1734,609136625549358428175966994566),(1736,1540282755445891091),(1737,1004363196553461792),(1738,138554572144741),(1739,140754468946013),(1740,495449291633688608),(1741,72845455265533977341075596),(1742,117110136520861),(1743,136903559782486),(1744,1445715960505622566),(1745,8154420255614295228580),(1746,436899745550827551),(1747,7895918079571503816727),(1748,131957436063918),(1749,1468220762757849127),(1750,1612345848116158543),(1751,990909030104359060),(1752,7674638256168252850309),(1753,138555311210687),(1754,981902380739747991),(1755,3088737),(1756,959375034069352613),(1757,12986944724889839869981),(1759,104465885880343),(1761,76472859994752709356159124),(1762,9445872513900143747292),(1763,3579091739247999451158),(1764,8855464068462723014696),(1765,896320791733518471),(1766,66498779337645340180627590),(1767,111225344855152483302244369),(1768,279807093712985204191117180945),(1769,14093821435703349223455),(1770,9297861653862831333392),(1771,279807698175895011507852148768),(1772,8560320682280187363476),(1773,1044943978355556433),(1774,1044943974328574021),(1775,990912328840544404),(1776,98967321780264),(1777,8892375604550803300525),(1778,140754200436967),(1779,1062977070912282788),(1780,1153058410315260133),(1781,1062977070912282837),(1782,1121526065091354820),(1783,6752265023136403062824),(1784,7859128219301800099880),(1785,9187519006128649724039),(1786,4624919282981349507999437320585248),(1787,1139547611433148645),(1788,1860034478551121945),(1789,609123930057148854216512536616),(1790,1121527164602982497),(1792,140754200355045),(1794,70729281746454453261951121),(1795,8633945526239795519665),(1796,1035925232349929606),(1797,508963389050642454),(1798,24092983358),(1799,1441187618107940889),(1800,1031423832416821381),(1801,188022327074841),(1802,1540278906014588953),(1803,9224480049372071608498),(1804,1139543212245655772),(1805,8117526774613701460102),(1806,10330415389651731947542),(1807,10330613566177009647636),(1808,4058720597062372016160),(1809,12544222866020157857817),(1810,1544788004341030967),(1811,7932955736241568268438),(1812,1121523316177100897),(1814,1040432131183288470),(1815,1139548161390117057),(1816,3579082729296207519766),(1817,3579082729297818148893),(1818,1044928033423917189),(1819,959366238378950809),(1820,117110270763161),(1821,1139547611433148647),(1822,188022327271455),(1823,810740302977540228),(1824,9076870068535266394319),(1825,68009715161149554038136982),(1826,125906229469332),(1827,125359358943328),(1828,1139548160517644445),(1829,1697904892972556313),(1830,1139548161390157981),(1831,3210048738393241862164),(1832,11843246591219194896409),(1833,12986944728738600329247),(1834,11806208975237504303121),(1835,1080994217999245484),(1836,140754200477937),(1837,74357129229057803179778183),(1838,9335137996365948010660),(1839,140754200477927),(1840,1062977070778040533),(1841,188022998622275),(1842,10330568524683647590408),(1843,1720428389808480311),(1844,1720437186975506519),(1845,1031424932129874068),(1846,9224227823600260079763),(1847,12987016787982039588881),(1848,1040424433796546693),(1849,138553498476640),(1850,140754468700371),(1851,711654512695975969),(1852,125906363785385),(1853,9482747966750479745108),(1854,77380144848956864553558185),(1855,981897982155816976),(1856,1044962122512498852),(1858,1396163717603188761),(1859,1612350795918647366),(1860,9335097462319832506541),(1861,111225344864159681416273961),(1862,981901280825409620),(1863,1139548160517742749),(1864,131957436039345),(1865,125906632220841),(1866,1396163716931960863),(1867,1040435979809603750),(1868,71335183677961894102401192),(1869,1040457421293019305),(1870,981897982155882520),(1871,981889732597473426),(1872,1860034479021023257),(1873,10330415389101976133654),(1874,792726454291046533),(1875,720660063086346385),(1876,1468229559052197894),(1877,188022998622230),(1878,210014103625815),(1879,68010268423848631332905102),(1880,170980367065110),(1881,1400671166997651487),(1882,30830486412040401280090116),(1884,176477455261727),(1885,8634089656273022886021),(1886,1022438075987951764),(1887,1585320401457225760),(1888,1139547611097129129),(1889,8486529194685113376822),(1890,9076870067985376010409),(1891,42041724001879494541936253008205717640),(1892,626473528607483716876891340950),(1893,8892402627796626940069),(1894,4169428086951623770150),(1895,1008926177124515936),(1896,262470492037476332790507159556),(1897,1000352269719158943043713048608),(1898,6678460028593825169432),(1899,9445602264932790018193),(1900,5829855727764107403288),(1901,1044931881915957381),(1902,1071983716921057446),(1903,8744747577974843482260),(1904,3468379716619243560980),(1905,3468379734761185419284),(1906,163423802254450953630540414980),(1907,119687567288493311217205314),(1908,8117526774614708363397),(1909,124807321968794),(1912,1540282755446136851),(1918,1950072384023330824),(1919,1071983720276615337),(1920,1062977070778040529),(1922,15772319865),(1924,262474119257666047147430658054),(1927,16577372324),(1931,1396172513494884393),(1933,140754200338615),(1937,74357424264358147099312296),(1939,4219246329085289787507094672441476),(1940,11806353092076257017881),(1943,1107989974220185766),(1945,12148048019),(1947,1697913688730034217),(1951,14610321264217631965228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692073,get4 s2692073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc36b80230a61 0xedc3c74023808a 0x158c3824045877e 0x95c1bc45318e3a) (w 0x8c2908f048daf 0x2ada011c1c513f2 0x7642d241c5891e 0x206e2568c2e8f5f)) (q (w 0x2c8a433c9730dc9 0x7dc72a488f86aa 0x235650b8eaa9167 0x4ac0b34933904a) (w 0x3484147494180ce 0x43407e87d4929f 0x25ce1d3804492d3 0x1120c8c19107c5))) (q (q (w 0x109427e43e38e76 0x2bd24c0c6350e7a 0x1254384499d8e32 0x28421e49b789f2) (w 0x271e22880c70946 0x13e24eac30317e9 0xb8c13449e19d52 0x45a4f5c291052a)) (q (w 0x27d656c8b8d006a 0xa424fcc06d0529 0x1c6461f49fd8096 0xfec38e88cc94af) (w 0x31cc46d4a8b976a 0x2b644b14a9792de 0x2b6e010840c9533 0xde257ac17d038d)))) (q (q (q (w 0xe8c1af4b0b8b9e 0xebc15887ac9647 0x191430c86a88563 0x1eb60828ad8875f) (w 0x2b6c12f80270819 0x103638e83fa804f 0x178a56dc02318a5 0x2d9c1fa4b2b84fa)) (q (w 0x2d263558b68965b 0xf2c1e7822b0589 0x2d4e01183870712 0x2d8600e80250529) (w 0xd7a5b4c2170819 0xfd25e0c2330742 0xf0c3864c0587a2 0x30fe05080609857))) (q (q (w 0x314e43c8ad910f5 0x1e2a1c8c3910e19 0x171a68ec3130616 0x27a690c6450c32) (w 0x30a44a842ed85da 0x359e614896a9a6f 0xa424fec04313f9 0x27f427e8047007e)) (q (w 0x1c6438d8978808f 0x27f60188e3e89fb 0x363e116822b0709 0x36f611983ad06bd) (w 0x37064b08b8d128d 0x16fa6ffc6b30b7d 0x194c1284e038c06 0x6640c983e49c57))))) (q (q (q (q (w 0x380e2d98e028327 0x25244a58a3d12a2 0xb1601182c49c7f 0x2162522c0231489) (w 0x8c39f48598046 0x2ce60118b388e7f 0x2b1a607c023181d 0x8c6044ac78046)) (q (w 0x36011800c9813 0x3062643c023190d 0x8c55f4c198046 0x32460118c90957f) (w 0x5a009c0230025 0x8c67b40178046 0x34fe0118d3e99ef 0xce26abc0231aad))) (q (q (w 0x8c21943398046 0x38160118e048867 0x381a5b9c02316e5 0x8c54f4e078046) (w 0x12ee01184ba953f 0x3aea69ac0231a69 0x8c1be4e558046 0x32a60118ca886fb)) (q (w 0x2e425b8c02316e1 0x8c7644b918046 0x331e1668cc68047 0x229a741c30707e1) (w 0x52c1c14ea9801a 0x3aee56c89609d6f 0x321a764c3b90f1d 0x5c4114eed9ae2)))) (q (q (q (w 0x5c4054eef801a 0x91430d8dd89de7 0x5c0098ea89deb 0x8b411483669d53) (w 0x90432485c69def 0x5c3e94ef98c36 0x1bb426f4efb801a 0x2f7454f8abf1d26)) (q (w 0x137e2068aa5064a 0xfec1fa83cb153d 0xee046803a9e07 0x376612286211bb1) (w 0x3bca782c6091d01 0x1e3a779c00d0026 0x1f52783c39b0742 0x251a785c14b028a))) (q (q (w 0x2122786c88701e6 0x19142e34f1183e2 0x9b41524f138c36 0x3c6632986fe9e2b) (w 0x3c7644880f312a1 0x3c7e4a480f31111 0x1c0c04780910cad 0x10b45084f218362)) (q (w 0x189c1534f25897e 0x9147824f2b8682 0x8ac5ec83889e5b 0xca419a82c497b3) (w 0x3a8e0938ea29e63 0x23c79ac17d0589 0xb1279cc1b10356 0x18279dc3d707aa)))))) (q (q (q (q (q (w 0x4c00c4f3d815a 0x21ea00cc00d002e 0x11e42284bdb97b6 0x3f408688329e83) (w 0xd544534f4390de 0x3bee0098efa9e8b 0xb12777c0131ddd 0xd347164f478796)) (q (w 0x308e61182c49e93 0x185471686bb1249 0x18d424584589e97 0x3c42d28cc51d7e) (w 0x3d36200857902b2 0x3a5a7a7cad912ad 0x1c7426f4f5184e6 0x3d4e1148b8c89bf))) (q (q (w 0x22827aac2711d6d 0xe641624f5795b2 0xe0c3fe826b01a6 0x8f479d80231eaa) (w 0xd344758b8d190a 0x3cc4153402395b2 0x1c741058f029eb3 0x188454f82a89eb7)) (q (w 0x5d27aec2451d26 0x29127afc0750276 0x2d941fd8f618662 0x3d1e1e78f4696cb) (w 0x22027b1cd7109bd 0x1cf27b2c1450296 0x1c2a7b3c0e701e2 0x39e44ee4f698cc2)))) (q (q (q (w 0x3db61eb8ad69ed7 0x3b12740c2451d01 0x3b1636e8e9b17ea 0x38b422183531eb1) (w 0x3d6631382731e96 0x3dbe38c84c10b61 0x72e79d81cb0589 0x241a7b8c6610d0d)) (q (w 0x37fa7b9c22d1c5a 0x371430d8f758c8a 0x2bde57b8f4a9eef 0xfda741c3b31d05) (w 0x5144d34f798672 0x2fd42ef4f7b8296 0x22dc07688929efb 0x2e4e5c9868a9eff))) (q (q (w 0x3e0645680ed110d 0x2fd27c1c12b0e75 0x38b476e83830602 0x13e276ec2731e96) (w 0x2d7c54084fb1e9a 0x13ec1d98a2e9e97 0x3e1611e8f0e9e9b 0x45a7c3c71f1a95)) (q (w 0x3e2606880070282 0x297e27d8a5f16f9 0x2fd271ac6291c69 0x289449283011eb2) (w 0xe2435d83830c26 0x39e44f24f598db2 0x3e3630987e49f17 0x39e44b44f8f8e2a))))) (q (q (q (q (w 0x31c27c8c38904e2 0x273c4b485791e9a 0x3e4456c811b1cf2 0x3e4636c834d15b2) (w 0x278c538c65d14e1 0x279c4e78ec10af2 0xecc7b582571cf2 0x3dae7a48c7b0712)) (q (w 0x3440b78f9113e9 0x39e41b684e51532 0x1b641a685251ed6 0x1b1436586cf1f16) (w 0x1c24714894a82df 0x9045d54f6b97c2 0xe0c79d86bb1f23 0x49c12b88c10712))) (q (q (w 0x252c4c988790ba6 0x108408d8e9b0a56 0x2c9c40184f909f6 0x251c2bc8f6b107e) (w 0x187c4a88c7d0e2a 0x25544a486d91d82 0x1b3c0b7895311c6 0x3caa0b7c6c50d96)) (q (w 0x4ec4d34f2b810e 0x19ac2ef4f93826e 0x130c26688ee9f2b 0x1d163a28e149f2f) (w 0x3e66194826d054d 0x351a7cdce3311b1 0x23ba6a3c6eb0b1e 0x351c6ba4f9d8b1e)))) (q (q (q (w 0x7fc501899d0e32 0x351e2c78f6e933b 0x13ea6bac5791b8d 0x4b4712c5791c4a) (w 0x3e7e0f9886a9edf 0x269a7d0c0c710d5 0x1c46724fa380a2 0x3e9638c8dc499cb)) (q (w 0x3e9e322861b0b81 0xb127d4c6530589 0x18543f34fab9756 0x3a4c61a8faa8fcf) (w 0x3eae15282a905e2 0x3eb612280890c42 0x100c1628bfb1e29 0x170c5d58351006e))) (q (q (w 0x3a4c1b58c3506c6 0x18841228917050e 0x27943658a031e2b 0x208a7d7c6c50d9e) (w 0x4141b54fb1826e 0x9145728faa9f67 0x3ed62958fae9f57 0x1faa7dbc2f70b31)) (q (w 0x79c1f44efd9dfa 0x3eee365896e9f73 0x3eba7decba7144d 0x3ed45a64fbf8a4a) (w 0x1f9e03c87e69f83 0x36a422d841f1421 0x10d42cc82f71d22 0x284603c827515e6))))))) (q (q (q (q (q (q (w 0xa7656184430539 0xdac1a7823d0589 0x1b2c4ed4da986ca 0x33961998ce49f87) (w 0x15dc25684230fb9 0x43407e880a8fbb 0x3f1e0ee8dc69f8b 0x25927e4c6cf139d)) (q (w 0x35cc508896b17c2 0x282c55c8a9d1046 0x38431484e517b6 0x15e47a588431ede) (w 0x28444404fcb9f92 0x28427e6ca0b1572 0x3f3e31486d51ae6 0x15e40fa874d1a45))) (q (q (w 0x1ba27e5cfcb1f92 0x38be38b8e2f0d56 0x25ec4678717163d 0x371c24886cf03e6) (w 0x2c7e27d8a170fe6 0x2c7c29f8e2f106d 0x18a42bc8d23025a 0x3f046a98fcb1f92)) (q (w 0x3ebc7da816f1f7e 0x1cfe224873e963f 0x3eea6a9c08710d9 0x14945a58fc31ede) (w 0x2ae403c880a9f7f 0x261c45c8f5d1416 0x3f062a385491236 0x371c7ae81f31aa5)))) (q (q (q (w 0x1b2c2bc891b130e 0x3f0c7e08fbb025a 0x5bc2928fbf1696 0x354e58f8faf1f6a) (w 0x220276ac2451da9 0x100a7dfc2451e66 0x3f0677b8dd912b6 0x3dbc41180fd1141)) (q (w 0x63479981169f97 0x1ff27e8c4e51f96 0x152471788a31572 0x3ccc4114fd38a7e) (w 0x212455c884e9e67 0x35d47eac1e903e6 0x3f447e98f33025a 0x149476a8fbf1f82))) (q (q (w 0x3eac03c8081010e 0x18a458f82451aa6 0x354e7da8faf02de 0x3cce6a986cb12a9) (w 0x25227d7c57b1f8d 0x14944a94fb58d9e 0x3ed27e3c6c51aa6 0x210c7b54fd19aa6)) (q (w 0x254c55088789fa7 0x3f5e6a986c51543 0x24ec0968e251279 0x1c5c33b8d369fb3) (w 0x3f6c7b589509fb7 0x2d7c37488430d56 0x15e47ec84fb0e2e 0x3f5c0968fd10c3e))))) (q (q (q (q (w 0x254c7998fc7128e 0x5bc6a9893b0d8a 0x26762b1899c9aa7 0x5a2799c59913dd) (w 0xc3c1f44ba7974e 0x198c53784f89ed7 0x195a537c4230b0e 0x84c7814fc788ba)) (q (w 0x1fc03a84089fa3 0x178430d8fab1f4e 0x10442e34fd7848a 0x16cc7d34fdb8c8e) (w 0x3f7e1228f0e9fbb 0x86c21e80871a01 0x13c42b68a4508ca 0x694240864d1822))) (q (q (w 0x1bfc6b88a9d1852 0x38bc35583fb07e6 0x18946b987e3067e 0x3c04354443d9f1a) (w 0xfd43298a4489e3 0x1b4c6a94d018dfe 0x3dc61878f709e03 0x11627f0c65b0b31)) (q (w 0xc1c3464fe38c6a 0x10642e34fe58956 0x269a7f3c621048e 0x3cec5b84fe982f6) (w 0x3fae35685c296e3 0x3ec27f6c2470832 0x2a0c1f54fb18276 0x38342e94a838b4e)))) (q (q (q (w 0x3fbe5f884049c1b 0xaa415282f10509 0x5140a5880a9fe3 0x7cc25a85a69fe7) (w 0x2a7c1f688989feb 0x3fde1eb838c9133 0x1aa27fccc4512d9 0x10842284ffb8992)) (q (w 0x187c63e4ffd80c6 0x40062bd8ee29fff 0x400e114822b0541 0x9cc4928443054d) (w 0x401e2928960a00b 0x402621284231da1 0x3f82805c6bb0bcd 0xc7c1f44fe18842))) (q (q (w 0x2a4063500d83ee 0xccc19382c4a01f 0x7dc542900ca023 0x15e44ec4a85896a) (w 0x25b2809c9850e3a 0x2a3c32d89ef1dfe 0x2b7280acead17c2 0xcf45da430d861a)) (q (w 0x77443588d9202f 0x3b2280cc1d303e6 0x80c5b243b5876a 0x3b261e08a9a96cb) (w 0x2e2a80dc325157d 0x186c3228d491e62 0x3b8e2c48ee2a03b 0x1aec1a98f950589)))))) (q (q (q (q (q (w 0x3e5636e8f3b071a 0x193480fcf4707e5 0x7dc5be5021867e 0x12d418f8b932047) (w 0x271e04389c6a04b 0x409e09584251c9d 0x3e9e1148fa71225 0x15e40988c1d19a5)) (q (w 0x40a652283f499a7 0x1974669887103fa 0x40ae43a8c291122 0x3627b0cf6107e9) (w 0x3d841fd502d9a7a 0x3c648154f618416 0x222453a86e90d56 0xbcc55f4f198dc6))) (q (q (w 0x40be1838294a057 0x40c644586110fc9 0x177412b8421176d 0x129c5ab4bb78bbe) (w 0x2fa25abc66f094a 0xc04181c3030a72 0x2592819c67305fa 0x40d637487e50db2)) (q (w 0x1b644b08e4d1141 0x18744b14e4d8d56 0x1ba43678a74a06f 0x74c6e84a758dc6) (w 0x3024680884718ca 0x224432e8cd310e2 0x30a429f863b14b2 0x342c38086ff10f6)))) (q (q (q (w 0x40c453a86ab0db2 0x1b8c43a887710f2 0x29d63698f010a56 0x319664385ad0f41) (w 0x10341fa8bdd1489 0x3746295887c881b 0x2d5c8194a7594ea 0x29d438b8dd0a063)) (q (w 0x2e060f98b8094eb 0x40ce09381dd1459 0x89272fc7171cbd 0x40ee1c5903983e6) (w 0x242281ec1f316fa 0x24ec81fc12d04be 0x1b3c81b50419296 0x74c29f8dc7025a))) (q (q (w 0x1ba430e8eed0f42 0x410e38b85792082 0xfd442881d316f9 0x285c1d98c090fe6) (w 0x334c27d8a37117e 0x247c49a865d025a 0x3964821892f11be 0xe2272cc5790e2e)) (q (w 0x45c141904381a2 0x1e840d28c110566 0x2b646438d4f1736 0x304638b8d71069a) (w 0x3964374861d1f6a 0x3c042728e5f0da6 0x396638b8a7502ae 0x2fa277ecefd09f5))))) (q (q (q (q (w 0x3472822c42104ae 0x1de64f582950ef2 0x3f224f5c2071831 0x149438b86e90c3a) (w 0x4126292892aa08f 0x410272cce59208d 0x74c68050418af2 0x411e4b288d10e9a)) (q (w 0x40f4825cc0910a9 0x411c81f896b1186 0x342c0708c292066 0x1c5c8208d7106ca) (w 0x1b6436a86b10d56 0x396453a8f010af2 0x340445f50418da6 0x28b4819904d83a6))) (q (q (w 0xd940968d0b01c2 0x410448e88df123e 0x29d478085790da6 0x1b6435886ab0e2e) (w 0x75451650419cb2 0x342a827c1270b12 0x3ed67da8d0b8e2e 0x74c0368d55144d)) (q (w 0x23346048d0110be 0x384118903f0b12 0x251c12f836506c6 0x149438b88ff13a2) (w 0x1b5435886ab1f6a 0x16b468088c29aab 0x1c0468580ed209e 0x24ec726896111ce)))) (q (q (q (w 0x1c5c53a8f011aaa 0x410472c86d90d56 0x413c45f4d558da6 0x16b444e80e11a02) (w 0x1c0461883651a16 0x355448e88df1256 0x1aac35890410da6 0x1c5c53a8f011cb2)) (q (w 0xe1439b8f229863 0x39362bd90329aab 0x25f272ccbe112f9 0x210c5f087091c52) (w 0x38a62bc84fb16be 0x25ec714852512f1 0x24f43f189830d9e 0x20da7dacc310da6))) (q (q (w 0x31ec79d8b8d0496 0x4b40938957118a 0x23ac53a8fb50236 0x29d661886d3127a) (w 0x12e2618c4bf08a1 0x33140338fb5895a 0x5a46e385a511d2 0x1fcc3f5876901e2)) (q (w 0x41062bc84fb142e 0x3d3a714ce2912f5 0x210c67d4f4f81c2 0x29d42bc84fb16be) (w 0x30440968966a0a3 0x14ac308861d111a 0x1b4c4a686e90c52 0x29d44bf871709ca)))))))) (q (q (q (q (q (q (q (w 0x14944e94c11a0a2 0x40a2608ca751822 0x39343a688d303a6 0x223407082db121a) (w 0x1bfc2958a9d1e1e 0x1c5c2bc86d3129a 0x414636c89670d56 0x1c42814c20b2051)) (q (w 0x40a446985890792 0xb6c294888d025a 0x1b4c4a68f0f0dfe 0x1b644b3905113a6) (w 0x25fc38b8c110d56 0x18c653a890d0c62 0x3a42388c6690b31 0x107c22848d3885a))) (q (q (w 0x17a45d1490d80a2 0x30466e88a758c62 0x72a828cc1b0589 0x9e41815053894a) (w 0x415616c80c48607 0x3cec18190530ce5 0x24842fc8e288607 0x4b43f189830c62)) (q (w 0x23d604388f49c53 0x3a0674084491f55 0x17a471486cf12f6 0x1b4c49e897d0c62) (w 0x2d62714ca751822 0x119450486ed1b6a 0x92c3398f3b058a 0x29e45c685b31bfa)))) (q (q (q (w 0x39344628837069a 0x139471489571e9e 0x1f8c60888eb09ea 0x29d44be86d3127a) (w 0x112461a85c2906f 0x24844bd82451f56 0x260c41b85f30bd6 0x17a4369893d0fc6)) (q (w 0x1ba241bca750c62 0x18c42f488371482 0x29062958876906f 0x1bfc1f9864d1489) (w 0x3046295888a94eb 0x30a44484db58daa 0x14ac38b86ab1112 0xcfc2784e298be6))) (q (q (w 0x211a278c7170c8a 0x74c0f683f9067a 0x38cc4388a451b32 0x152427888910cba) (w 0x15e47c88f1910de 0x1ab443a887b1112 0x290429587170db2 0x18c42f48db51c52)) (q (w 0x1b8c52c86cf106e 0x1c5c21e8c8c87f3 0x36d62928946887b 0x323455285ad0879) (w 0x28e4823443d9c5e 0x1b4c4a5836501c2 0x1c5c35886ab0af2 0x1b5448386d912ca))))) (q (q (q (q (w 0x38a629289d08b5b 0x16b636a89dd0b5a 0x1c5c3558d371291 0x14942bc89d69a6f) (w 0x34dc6858c29207e 0x342e14387170d56 0x1b4c6858d6712c5 0x1c5c36c86ab0be6)) (q (w 0x41343a64d0b8b5a 0x14944958b1b1c9a 0x237c48e836501c2 0x1ac435584f5125a) (w 0x10f44a44d378e2e 0x15e4705443d8e2e 0x4b44a88525128e 0x34dc21e84f11566))) (q (q (w 0x18c42f484f509ca 0x10f60ab86b10d5a 0x247c49d8ab312c5 0x16b468586d3087a) (w 0x1ac431883f90d9e 0x37441fcc8370db2 0x13c63f1893c887b 0x17cc2d6c9830da6)) (q (w 0xfe436a897d0c62 0x17ac2d647e3906e 0x20dc36a897d0c62 0x3f540b145ad87f2) (w 0x18c043807901c2 0x24f41228fab06ce 0x13ec3f587690da6 0x14947f689790af2)))) (q (q (q (w 0x1f8c49085ad12f6 0xfe44ab843d025a 0x17a441b86b10db2 0x19a435343f98c62) (w 0x23bc6a18339087b 0x1bfc48b86eb0dda 0x16cc32285bf0822 0x1bec0d845ad8c0e)) (q (w 0x18c62e185bf0062 0x30123f1c6d312a5 0x3a247a348378406 0x8340828c329567) (w 0x2f745228f9a9a17 0x34de48b83f507f6 0x359e2df84111ab1 0x34dc719820311b1))) (q (q (w 0x34de48b8d0b116e 0x1b7405a88f316a5 0x194c69b896d069a 0x342c45b85491ace) (w 0x139430386d312a6 0x27942d989171126 0x1b141fc89ef0d9e 0x2acc1fd4d678b36)) (q (w 0x3fe2559c5b307ea 0xfd45ee8e072052 0x85c369895316d2 0x245c4498d6713b2) (w 0x18c26b3c3f90d8a 0x5d2081c4190206 0x269c7c9863180ee 0x41455c8a071ba3)))))) (q (q (q (q (q (w 0x1dc13d8f3c9c0f 0x269c1628f93086a 0x2ae47038103069e 0x181c2d9891718fe) (w 0xd2417885989c0f 0x1704345824b0cb6 0x1fe4210863b103a 0x7b42cf8ad3172a)) (q (w 0xc1c2d980b3096a 0x126c22d8f26972b 0x269c05081cf0b2a 0x32141b280d31f26) (w 0x1bb41a78399030e 0x21ac6598085066e 0x13d470388b7172a 0x1c744ec871b13fe))) (q (q (w 0x371a069c3ed0c0e 0x25b4659813103c2 0x78663f87ad069e 0x38c44b6811b18a9) (w 0x78445b8b959c66 0x27641f680d311b2 0x1b5c51240d38e3a 0x22dc3f58c7f0f56)) (q (w 0x334c71984fb0cb6 0x29144b688d90262 0x1b5e48b83b31e8e 0x25b2069c0d307e1) (w 0x236408d813118aa 0x34c0e982031b8e 0x1b1438e89d90dae 0x34e2d98607132e)))) (q (q (q (w 0x10d4717c27b0bc5 0x1ac41a789a7058a 0x31fc1068ab90206 0x265c0698549116e) (w 0x1b3c4f285b30c0e 0x224c78086d312a6 0x276480989ef122e 0x1b141fc8d670e3a)) (q (w 0x23642a48b9481a7 0x83410183ef116e 0x16fc71585c28207 0x3d1c719896c972b) (w 0x31540b68ab29acf 0x265c4b686d715b2 0x15242bc85b31a6e 0x32bc48b8d0b116e))) (q (q (w 0x5b64498a590bd2 0x276470381e111b1 0x1dc4d341e18e3a 0xd940ba824f06a2) (w 0x93c2e14ab386d6 0x19ec3844e078832 0x1fcc421859f1c57 0x139a744ca1716be)) (q (w 0x29cc1468f198042 0x1ffc3fa82310f0e 0x17742cf8eb51e1e 0x196c33d865f06de) (w 0x2c642f487090e1a 0xdbe74484fb025e 0x2a042738ddd0b3d 0xdbc41e884314e6))))) (q (q (q (q (w 0x269c01e843500ee 0x3e4c55980e101f6 0x381c4ec8e3311b2 0x17a466089ef0b66) (w 0x25b44798c5486df 0xc1c0f088b706de 0x1c744ec86d707e2 0x27bc2d98e07132e)) (q (w 0x17a438d89ff1982 0x10d402d85e283c3 0x2ae43588ab3134e 0x152445b8c7f020a) (w 0x381c38e89d903c2 0x27fc66089ef0b66 0x32ba0f0c5e90e36 0x40c0f089371f5a))) (q (q (w 0x5b438e901313b2 0x27bc48b80d310fe 0xfe444986d312a6 0x40e32d86a081a7) (w 0x34a0b6ca3910e1 0x2e2c65440d38d8a 0x16fc37583390822 0x397448141e18b82)) (q (w 0x8a411788df0bf6 0x31046e4436f8bd2 0x22742fe88b48daf 0x2b9454f82a69717) (w 0x352435981e09883 0x2b920f0c6451852 0x17f44484ae58112 0x17f448e4ca990ee)))) (q (q (q (w 0x9147ee4dc992a2 0x2a7c5c882a09bbb 0x16cc74982451f22 0x2b9657288749723) (w 0x3c9e49785fd13d9 0x3c1620c82471e09 0x27da79ec6d310f1 0x34e06983f90d8a)) (q (w 0x3d3e48b81e1195d 0x3d3e7a78619195d 0x34da7c9c84517c1 0x245c68588b70a92) (w 0x1b4c4a9889314b2 0x2b640b88eec9a17 0x85439b834882e3 0x3d1c1f983f50706))) (q (q (w 0x42447981710496 0x5c648b8ad9171a 0x254c0b88d0b12d9 0x27dc7808f4f0da6) (w 0x7844f241719126 0x245c2f985ef13fe 0x2be46b342158bd2 0x1b4c2a4891712a6)) (q (w 0xcfc58383f3116e 0x2d9446c808914b2 0x1f8a57cc9171126 0x17ac583c9e51f5a) (w 0x85449b8af913fe 0x224c06981710bd2 0x1a2a0b8c3f9122e 0xc1c0df84211bb6))))))) (q (q (q (q (q (q (w 0x2ca41f88b0f1632 0x172409e83d10706 0x6fe23b88190cba 0xfb61f687bf1e8d) (w 0x139c2cf84b1004d 0x11dc3be87db0fe6 0x38408288b70a92 0x109408d812f1566)) (q (w 0x80c5948b1909f6 0x334c36788d913ca 0x27dc78089370cba 0x16ec0178702804f) (w 0x92c0df80a115b6 0x12ac4f288d910d6 0x102c0e981d903da 0x168c2cf80770d9e))) (q (q (w 0x23cc4d3854909ce 0x3ec45b87db0fe6 0x1eb423b80e10212 0x9c4b68ad9171a) (w 0x224c43f86d312a6 0x276438d89ff122e 0x2c1c49b40278e3a 0x27fc01385f30bd6)) (q (w 0x245c0b8871b2026 0x9e06983f91126 0x21d444881e11111 0x34e0f088ce80ef) (w 0x1f8a013c6c5004d 0x393446c412f87f2 0x5c610981fd13b2 0x6fe0be86ed17a1)))) (q (q (q (w 0x28da3becf7d0bc5 0x15e45f647bf8af2 0x16623a6c1d30e9a 0x23bc5bf82f7085a) (w 0x14c42b18651157e 0x1f6e30389171aa2 0x30cc4b681fd1889 0x245c0708f7f15b2)) (q (w 0x2ace1fc8cae91e7 0x27d457cc0d110b1 0x5c43a6896d15b2 0x55c1fc84e507ea) (w 0x1f6c45b4171804e 0x393482783fb13b2 0x29144b688d90e9a 0x16cc4cb81711e8e))) (q (q (w 0x245c0138ab30c0e 0x49c46c417187f2 0x55c47981708e9b 0x1b4c4a989ef004e) (w 0x3d1c74b417187f2 0x1f6e1a682731816 0x4142559cf15195d 0x2c1e36e838d04f2)) (q (w 0x24447784bf1891 0x6ac0d8817f02f6 0x7cc702886a961f 0x28dc82088d90766) (w 0x25b41a7812d1472 0x1bcc0708ad906ca 0x2f4648b89a513ee 0x25b43dfc12d0f7d))))) (q (q (q (q (w 0x32cc7028bb50766 0x2fb64358207122e 0xd940be8185022d 0xf341a78399190a) (w 0x40f446c8bed0dda 0x6160ab84e52066 0x404c0978bd197a2 0x1c744ec871b13fe)) (q (w 0x5c60b883f9004e 0x1b4c4a98b91195d 0xfe448b89370c2a 0x5c61fc89ef02e2) (w 0xdda0f0c61903c1 0x27fc32e83e787ce 0x97c36789e503c2 0x85448b8027025a))) (q (q (w 0x3b8452d421587f2 0x3d1c0c283f503a6 0x32bc0f0824b13fe 0x55c4798b8d122e) (w 0x30120c2c3f9004e 0x15e42c488d914b6 0xfe410a896d030a 0x302c7a34185825e)) (q (w 0x1b4c5598952842b 0x6161fc8185126e 0x3c0478a85eb13c9 0x9c0978bd1126e) (w 0x1c6c4ff901313ee 0x5c40c2871d13b2 0x133c1d7402787f2 0x5c60f089ce825f)))) (q (q (q (w 0x17f4143836f1225 0xdbe5228f78830b 0x37ea1d7d01b07ed 0xd3470389971e8e) (w 0x247c2d986dd15b2 0x23ce2f4892d1e4e 0x9a52dc3d11b1d 0x1e6c1af40278d8a)) (q (w 0x2ace7ad88c08f37 0x237c49a85f111e5 0x278c2f889dc91e7 0x2fb66a4833897a3) (w 0x1a84375866919b5 0x16fc169847b1852 0x19142d985c11d32 0x17d44bd898312fa))) (q (q (w 0x17a414385fb0bfa 0x1c462168710980b 0x10f25a8c41116a1 0x12f434f443d897a) (w 0xb1466d866b188b 0x23ac6148d490dd6 0x265c2df84110c8a 0x17a42fa897d0b66)) (q (w 0xca43514cd38c8a 0x9c36289849a17 0x3cec583402787f2 0x2c1e32682c487f3) (w 0x1acc3768d2b0e0a 0x19a47204d378e02 0x238647082c49acf 0x134c2d2903b1cfd)))))) (q (q (q (q (q (w 0x3a526edc4ab097a 0x1aa2726c5891d66 0x3a642e0844505a6 0x1c4c3558c289d2b) (w 0x3ace32d869e9d33 0x3a5630b8e950b7d 0x1c0a7a7c1e71159 0x3f827adc6eb0ab6)) (q (w 0x95c2cc4f7984ae 0x1c3c2108aa70cb6 0x2a9e50b8a331632 0x1acc3768d2b0589) (w 0x185c74c86e89efb 0x2e763f18713173a 0x3026f3c6031bcd 0x1acc8164f9b897e))) (q (q (w 0x1c1431d8bc49fab 0x2ff612b8bfc978b 0x16927eecf3b10b1 0x7c468b44af895e) (w 0x1bb47d44fe180da 0x194c79d88e09f53 0x1f3402248e18e06 0x19746fe888a9fdb)) (q (w 0x3e41f1501b8cb6 0x1da43dd831b07d2 0x4ac0338efc87c7 0x1f863f0828c9dfb) (w 0x1e9678b87a51535 0x1b9a78bd0311bf9 0x2ff41c646e78ee2 0x40a6239880c97fb)))) (q (q (q (w 0x196c32e8dfd12c9 0x169431a881aa05b 0x2a040b280f90b46 0x206e3da87b9173e) (w 0xc0a819c06702d1 0x1c1444f865303f6 0x196c6cc853f0a92 0x166c47184f51bfa)) (q (w 0x14fc5e243038af2 0x264c4a58d990be6 0x46c36789490606 0x40f451688c110a6) (w 0xf7c7ec81f51dc6 0x15e401389510636 0x17cc13443039542 0x114166828d052a))) (q (q (w 0xfac39d83bf0ef6 0x1e14095815b07d2 0x39c07890410f72 0x1bcc0fa8f4b07b2) (w 0x40ee2bc80270636 0x2534181903f9542 0x1742181c951127e 0x48427b83e3100e)) (q (w 0xc0c6da50418be6 0xc0e369891d173a 0x15241d882c71fb9 0x251c4a688e30de6) (w 0x196c6fe8948a08f 0x15e48238d990d9e 0x2cd2823c715128e 0x345c40c806b142e))))) (q (q (q (q (w 0xec416882cd0d0e 0x15242a28541166b 0x264c4a58d990be6 0xfac1db83bf208e) (w 0x206c460811b07d2 0x7d47718efd145a 0x25341ef86f31fb2 0x2544013831b127e)) (q (w 0x2a8438a89470af2 0x254449f894d207e 0x24741818715128e 0x2f02181cb9d0da6) (w 0x3ea4382493f8e92 0x48412d4b9d8e02 0x3ea68148e8a84b7 0x329a7fbc2791fed))) (q (q (w 0x3c1a555ccfb1556 0x2442434ca7861e 0x1944208856b0996 0x2a260fb8a88a053) (w 0x15e464f882915b9 0x6b40bd81189053 0x2eac12682d90362 0xf5c31d8bfc8233)) (q (w 0x1acc35d88e11d1e 0x1f8a126c5630d5a 0x1b747fb4bfd8606 0x37429d84e2993f) (w 0x3761a98b590732 0xe02156c34d0559 0xd3405a43818db6 0x14ee09e8fb0816b)))) (q (q (q (w 0x1c427d8c6191fb5 0x21c79247118c1a 0x3e9e1178fa69e4b 0x34aa097c719025d) (w 0x18346b34d2b8dba 0x3de43f80f69acf 0x3b927edc5f11805 0x1bcc71f4ee590fe)) (q (w 0x3ad62008eb49c7f 0x36a25ecc22d17b1 0xffc3e04da99ae2 0x1f062008f0887ff) (w 0x4022784c6152009 0x1c6c8104ff78802 0x2e463048b90a00b 0x3b1a04cc4ed0131))) (q (q (w 0x1adc5a44ec78676 0x319638e8c649693 0x140a669ccd31809 0x7ec587448d891a) (w 0x1d1e67d87468a07 0x195a587c60f1a7d 0x11f422484471f32 0x94c6b8834f058a)) (q (w 0x16f470d800705b6 0x1adc38186bd09e6 0x4441b5856906ca 0x16f60fd8ce488fb) (w 0x3b1a672c71d1ec1 0x49c7d74d3f898a 0x38ee36a8e3a9c37 0x3ca25d0c6231741))))))))) (q (q (q (q (q (q (q (q (w 0x3441c34ec78766 0xd9412581171e76 0xd3436c8b8d1736 0x3ebe3088c7c9ec3) (w 0x2c642d2848b1d69 0x1da45938a8101f2 0x15e4422883f1086 0x31541d9870d2013)) (q (w 0x3bf4516811b0242 0x9c2bc85c903ea 0x40fe2958b4ca043 0x1bb45ac80d708c5) (w 0x8ac52e82c51736 0x2fd43398df317d2 0x16cc6fe8997189a 0x1b64810903f0c0a))) (q (q (w 0x22b252ece3b069a 0x1e0c07e87b71f72 0x95c13e828f1102 0x3d9462a83890766) (w 0x2e345cd83650462 0x23344e7831b0bf2 0x1b647d7871513ae 0x3f726f9ce3b069a)) (q (w 0x23fc4668e071eca 0x16cc63e89970e2a 0x9c7718df30c0a 0xc0c52e8a5914ba) (w 0x12ac061886494bb 0x2c6475f85a51fee 0x1da45938a8101f2 0x211441f88432012)))) (q (q (q (w 0x3d6c27186bf1692 0x353c23f82d305b6 0x1442bc84f50b6a 0x31ec1d98cb700ae) (w 0x3c08b8b8d03ea 0x9c56c84e502ae 0xd341c48283000e 0x235a271c6d9189e)) (q (w 0x92c79d88d115be 0x63c5c684e31bee 0xe2463d822b0766 0x3bf4516811b0242) (w 0xd3436c81f52002 0x2772271c0270af2 0x1fcc6dd45b58d9e 0x1b3c4f188af08ee))) (q (q (w 0x16d45a687ad1742 0x219601385790db2 0x29479d8be50345 0x3d0c74e8c7100e6) (w 0x2b6459b90291eb6 0x3a2c437863b0956 0x20644238dbb0d0e 0x406c23b90250fe6)) (q (w 0x21d444885f30636 0x37dc013857907be 0x2194608852b0db2 0xc14744e389c6) (w 0x2e341c4823104ae 0xe1a68b6f1eca 0x3d94159800f1ad9 0x2e6c1b28d4f022e))))) (q (q (q (q (w 0x1974001834d0db2 0x275c46685f30636 0x55c36c8ba10a4a 0x3b8c2718e2909ca) (w 0x3cec63d4003804e 0x23fc5b78b371eca 0x55c47f88cd1ec2 0x139477180030a4a)) (q (w 0x138c52c84e3004e 0x1952001c30314ba 0x1c4c4b58f17207a 0x36642a48d971142) (w 0x1b3c4b18dfd0cb6 0x46c09090091faa 0x400477e8a2d1186 0x258443d857903ea))) (q (q (w 0x172430885250a56 0x138e01383df09ea 0x14fc6ed8eb31b31 0x19145578d691aa2) (w 0xefc59a46558e26 0xfac2a28541076e 0x197440d8d9915ba 0x19544b585f30636)) (q (w 0x258c77e86f3031a 0x15e41fe81f50d9e 0x19561ad8967004e 0x191434f84d310a9) (w 0x1da44b590390e26 0x36643ff865b205a 0x195445085491b76 0x7d4367903712c6)))) (q (q (q (w 0x9c2bc84e312ca 0x138c295887a89c7 0x14947e444e3a00e 0x1956013812d1c4a) (w 0x40c240dc6d51bed 0x319c5f48d8d00b6 0x16cc30886d5085a 0x2fa402d81c890cb)) (q (w 0x60c23484350142 0x3b3c375855b02fe 0x23fc81481fb10ca 0x79c7de41838a4a) (w 0x217c2b78183115a 0x275c0c78a370636 0x19542d98e071036 0x13d43088525119a))) (q (q (w 0x389477183bd07be 0x60e01384e3025a 0xb12432ce251f91 0x3524354869f05ee) (w 0x1c4c32284d319fe 0x28a40f889d710be 0x1eac3b38845144e 0x23fc12f83790f52)) (q (w 0x4b471283bd13a2 0x1954292861d004e 0x289a0c1c4e30306 0xc6c41446559436) (w 0x206c818889103a6 0x1b3c44485b31bfa 0x389408d813110e2 0x1844292852b110e)))))) (q (q (q (q (q (w 0xef41ef84f50daa 0x89c52c481b804e 0x9c295888b04be 0xc27181831036) (w 0x1b3c49640038606 0x31ec79d8b8d0496 0x15e40fa8a2d0236 0x60e46f85251256)) (q (w 0x247c0968e252091 0x9c77188bf0306 0xe18180031482 0x1c0438286ed160d) (w 0x1bb47c882c48307 0x401a113c8e10d66 0x138e2cd871518fa 0xb14387835318b1))) (q (q (w 0x169419983270cf6 0x21c3f98843054e 0x13ec4298a1716be 0x9cc76e811b14be) (w 0x25346a9857911c6 0x91c71a481b92a2 0x2dc47aa8145114e 0x89c15983d704d6)) (q (w 0x49c60e482991c6 0x227a470c5791ba6 0x23842a488c11052 0x17ac6cc89490a7e) (w 0x254440d894b1326 0x7d46a98ec10db2 0x251c4a6893b0af2 0x9c31484e30da6)))) (q (q (q (w 0x20fc5938b189037 0x264e3698aa09053 0x36d240dc0031036 0x9c0968e250da6) (w 0x2b4a40dc81b1326 0x354c6cb8d990b96 0x35cc81a89670d56 0x15e41ad87131d82)) (q (w 0x25ac73c8b989327 0x19ec6a94a1b9326 0x210c2d28cfb0e1e 0x13ec50b8b5f0fe6) (w 0x3b741c2811b0766 0x15e41ad834d04e6 0x1e47d58a109483 0x284655c8a0b1046))) (q (q (w 0x1b3c6cc902d12c5 0x290450888a10a92 0x264c2bc84e50daa 0x290673c85b49327) (w 0x233c4b4814b16e1 0x8f452088e10d9e 0x2b645c68d711cf2 0x152445748e1804e)) (q (w 0x16d432e85eb1b32 0x238473c816f0af2 0x5be01381f506b6 0x1e40408fcb1f81) (w 0x36644b185491f56 0x25946a9865d0bd6 0x286c4c9816f12ce 0x9c0fa857906b6))))) (q (q (q (q (w 0x258473c8fc882df 0x5be31484e302de 0x138e43d8e791699 0x138a2dac5eb1aa5) (w 0xc40d816f0a56 0x4b4432802682df 0x1e40408fbe89c7 0x18a429284e31f56)) (q (w 0x138e09680271c4a 0x3eac04480791da9 0x5bc2718629207e 0x1f8c001c0031036) (w 0x1aac35b838c82df 0x206e2c58f9c89c7 0x1c0a432c6b30e05 0x13d429648e19bfe))) (q (q (w 0x29da296c00309ca 0x27bc32e89ff0c32 0xecc5048c550d5a 0x28cc273870d0816) (w 0x1fcc4f2811b14e6 0x1b3c6cc8dc70fea 0x22dc2a481ef1b76 0xc2bc816f0f5a)) (q (w 0x25b44ec852d004e 0x1bcc4ce44e78006 0x76c0f388d9116e 0x1acc4cb452d9126) (w 0xbdc6a48c29058a 0x4bc32286190d3e 0x245c26786cf13ca 0x139c38c816f0006)))) (q (q (q (w 0xd8c1258ada899f 0x3ad234fc34d1852 0x3724b4c65f0cba 0x265c79d82c50dda) (w 0x181c1a685b3193e 0x264e168868681bb 0xf8c40e899d87d6 0x1c2442288410f76)) (q (w 0x3744f7865d0be6 0x13d4516811b0242 0x245c4d289f709ca 0x133c4ff831b13ca) (w 0x3bf40138ee311b2 0x25b43678f8b126e 0xf8e001889302de 0x72e79d8c470395))) (q (q (w 0x194c4cb84470b89 0x17cc12681cb0496 0x245c06e89ef0cba 0x3dea126d0291036) (w 0x22dc435824d1c22 0xd340e981e703e2 0x20644ce48418636 0x17444038aeb0f76)) (q (w 0x409c18d84f72082 0x3fb227bc5f30cba 0x1a1c1f4847305a2 0x1d9c40e87b91d16) (w 0x13dc0b28bcf0eca 0x161c18d865d0be6 0x381c7bd44f78b06 0x27bc2d9860701ba))))))) (q (q (q (q (q (q (w 0x236442083e309ee 0x13d47c589371dc6 0x245c4d289f709ca 0x139c4b6816f004e) (w 0x279444984cf13fe 0x139a1f1c0030d9e 0x19521f1c3e30a4e 0x38944ec83bd0a5a)) (q (w 0xf8c0138893025a 0x9ec7db44cf8006 0x265c4d38347086a 0x139e2d986071c0e) (w 0x97c32e85f307cd 0x312427389ef09ef 0x79c26888b71572 0xc6c0c78fbd10d6))) (q (q (w 0x23641de83df126e 0x279471289d91dc6 0x9c26789ff0d9e 0xc449812d02de) (w 0x3c544f244cf87c6 0xc0b786cf099e 0x139e3e88666899f 0x1c44435902911dd)) (q (w 0x97c3dd89ef1166 0x2a3c599884504ae 0x3eb449b83bd1eb6 0xf8c267891702de) (w 0x15e436789e50c8a 0x36ea296c0270006 0x15e429688b71596 0x29641f18003004e)))) (q (q (q (w 0x23ba296c4cf02ae 0x16646a8902916ae 0x36ec3038421116e 0x2c9c54089ef09f2) (w 0x20fc421825704be 0x21ac1008a8f1666 0x15e47128a850236 0x23641de89d90e5a)) (q (w 0x24dc29689ff1472 0x5bc36789e51f5a 0xf7c1b684cf122e 0x149c00183e3004e) (w 0x35842ea4003899e 0xe620b7c25f06e6 0x79c0b24187830e 0xe6621a8c3e8403))) (q (q (w 0x9fa1f1c5d90ebd 0x1834388843d05e2 0x7bc0fa886e887b 0x14b66b58002899f) (w 0x10f400646558606 0x2a745d04807800e 0x40ec4b5484181c2 0x26761fe8967123e)) (q (w 0x286e21a827b17d1 0x9c4208f6f1339 0x30442f98b60933b 0x211478b80f70f0e) (w 0x2b7438781d303de 0xd6c1ef84f52036 0xef42bc88910636 0x389409980cd0236))))) (q (q (q (q (w 0x2d3443d8a3910e2 0x9c420899d10ee 0x97412f8eb481ef 0x38541f4815f051a) (w 0x28643c18b5f0f62 0x8c41ba87a70f52 0xef451b858706d6 0x3c4073812d0636)) (q (w 0x221c803892b13ae 0xc0c32a884101ee 0x3de00180e1004e 0xc0e03681f1174d) (w 0xfa207bc52b01ed 0xe441d841918322 0x3ca41f283090622 0x34a4146458783ea))) (q (q (w 0x4ac1c6873b04ae 0x21aa32ac11b02b6 0x1da40d88b8103f6 0x13ec6e387eb0a7e) (w 0x27bc2f782348f4f 0x195439a86dd0f16 0x11fc3d3815b0256 0x26944fb80e113ca)) (q (w 0x8d6118893703ea 0xa3429f85cd15a5 0x1cec3558d290e06 0x7d40ad812b0caa) (w 0x16943318cee8b9b 0x1da43f987091702 0x1fac50b85410a8a 0x7d42bc84fb1b8e)))) (q (q (q (w 0x34a414a4655804e 0x56c09585cd0e76 0x13d406e89ef0caa 0x39c078891709ca) (w 0x23641db83b30f0a 0xef44b6834d0782 0x3d2c3dc88430b0e 0x254c379857901da)) (q (w 0x40ec4ff864501e6 0x27dc4d28003004e 0xd3411a824f1ef6 0xedc1df896d11b2) (w 0x161c1d983bd0782 0x1e14421836b0462 0x39c7a589530f72 0x3dfc07880f301da))) (q (q (w 0xc07086f31126 0x9c2bc893713ee 0x3b607b8cae81bb 0x95c58c83070fc1) (w 0x2d5c38884290d46 0x202447787bd0912 0x17242d985ff16a2 0x186432286770b6e)) (q (w 0x2cc438742359a86 0x27bc12f8b250b96 0x28dc099811b046a 0x23640fc8579077a) (w 0x9c1ef896d1472 0x2cca11ac6451eb6 0x2d44477871104ae 0x9c1de85790b66)))))) (q (q (q (q (q (w 0x161e3228f5b0c32 0x161c4f7825f0f45 0x3b94012801d046a 0xd6c0ab8003031a) (w 0x15e41de8a370266 0x96013852d12da 0x1eec1ce8d290321 0x152439d87ff16ba)) (q (w 0x15e407a8dbb03de 0x64401288b68323 0x4cc4fb89a5019a 0x25b41de8a370006) (w 0x96013852d0af2 0x14e40e380611fd1 0x23c1a382f305e2 0x2a425f80c1018e))) (q (q (w 0x7e4042902911de 0x1cb45428d5110d6 0x3b9400d802513fe 0x23640768191116e) (w 0x28e408d80cd0266 0x14b44b683bd146e 0x3740ab8bfd06b6 0x27642bc802707be)) (q (w 0x3dc4fb89a5126e 0x1142012c00309ea 0x4032030c16900c6 0x3360fb84b516b6) (w 0x16c206ec0a91f35 0x149401240ed83fe 0x6461de87a481ef 0x32ba0fcc66115b9)))) (q (q (q (w 0x32fc4a9423581ee 0x224c7bf80f30ac6 0x3dc012800301c2 0x942cd8a58868f) (w 0xd1e1a3853982ae 0x138c04b86511d1d 0x3dec79d8277049a 0x23ba126c1ff122e)) (q (w 0x21ac814850305ea 0x25b41de812d0606 0x269c16284bb049a 0x6c40bf817b02fa) (w 0x245c27a81ff0356 0x13ea126c5630636 0x16241e083e90f02 0x236217ac12703b6))) (q (q (w 0x92c12782f5049a 0x13944498f7f06d6 0xc6c11a800301c2 0x27fc49b871d130a) (w 0x3dc01283470e32 0x23d2012c53917fa 0x1b3c78f40f789a6 0x3cc7ec42358006)) (q (w 0x9401383df1ffe 0x3d2c7e9424d8006 0x9343898f1d0af2 0x93600180f3129a) (w 0xe1415383532021 0x8d41268f3c868f 0x14ac29280031e1a 0x38456c896a846b))))) (q (q (q (q (w 0x12ee2968234849b 0x259412285b512c5 0x2f6c4b38a1106d6 0x1394420824d0976) (w 0x18a41ad800301c2 0xa126c025046a 0x275a25dc2351082 0x1c3a296c8911ede)) (q (w 0x2b4c519813312d2 0x7bc2a487f31b8e 0x2ae443780f51b76 0x3dbc2bc83bd0196) (w 0x3f3c41940f5804e 0xdac12180f5048a 0x3842728f6f1116 0x9411a80270006))) (q (q (w 0x27447228fcc81eb 0x38427280f51f02 0x18a411a852d0006 0x9c12684bb004a) (w 0x273c7b7888881eb 0x106403c84028a73 0x161e6ec895b1f56 0x2c7c4e981d11119)) (q (w 0x3d42c385390bd6 0x3bdc1ad84bb0a5a 0x9c314800301c2 0x14ac1268025046a) (w 0x3d63f180278a4a 0xc0708587195d 0x9478085e9122e 0xe07a802713ee)))) (q (q (q (w 0x179449685ed125d 0x24ac2fa89d0804b 0x17c42fa8934804f 0x24ac2fe89d681eb) (w 0x235c2fe88be846b 0x6160c288de849b 0x2c646b28f790e1d 0x20945198a170af2)) (q (w 0xe36280028977 0x14b635686bb070d 0x14e64a485ed1295 0xecc38745878d8e) (w 0x166435d865b071a 0x13ec210811b0bc6 0x1b7450b8a331632 0x23c457b45b58af2))) (q (q (w 0x172e2e584f88b9b 0x179644485ed1115 0x17fe0448ac31b51 0x241a32acccb0589) (w 0x2f42330c9030bda 0x1acc38047819346 0x244c2fb89028f0b 0x1e961808ec48f47)) (q (w 0x1e9e4a885f11295 0x22a23dec40f11dd 0x147c4d747e18a3e 0x210636889e49013) (w 0x122c677488d92a6 0x23c675f85a50eb6 0x23d64d886d11285 0x251a4adc6d1139d)))))))) (q (q (q (q (q (q (w 0xc47a499d8a36 0x23d428f888c91eb 0x1140fc878e911b 0x23d60908a2c83f3) (w 0x268e1cd83a103f1 0x284609580431455 0x268a4f0c7c713c1 0x4ac27d49a3994e)) (q (w 0x2cba520c9e1146f 0x3ca456e87b112d2 0x13e252cc57903ea 0x29762d284ad1d6a) (w 0x26ec52fc525135d 0x26c428d89ce94ef 0x26744a14a8593ca 0x52c0a288a6933b))) (q (q (w 0x1c4c3228e949543 0x24fc4224ac38b66 0x2b7439d8709008a 0xc6c0fa857911ea) (w 0x1b9a49fc06b00ce 0x28cc3ff8bc11d5a 0x1d843af87691592 0x2b740b583b7077e)) (q (w 0xc6c373c579127e 0x147c4c489b51372 0x196c0fa80031586 0x7d4373493f9bfa) (w 0x147c53b46e78636 0x2234001893f14ef 0x2d6426c88ee927f 0x1774162842d0dda)))) (q (q (q (w 0x2d4436e891710e6 0x10542df8b1505b6 0x1b9a561c6070b66 0x19144ff8ac30cb6) (w 0x16cc30384150b7e 0xc4dd89a513ee 0x14644ec46e792da 0xc4dd86e71597)) (q (w 0x3bea373c88d127e 0x249a446c5570aca 0x1b9c49b893f8a3e 0x294c0018a490006) (w 0x1c5c3f246e78006 0x169256fc97514a7 0x147c56f4af79726 0x2c1e37380030c22))) (q (q (w 0x5ac3b487ff1581 0x226c4f588969583 0x2c7e37985691a3e 0x75442f89eb1199) (w 0x592592c8ff03ca 0x15ec09385a50716 0x2cd62b487049663 0xfda5abc66b0d4d)) (q (w 0x16b44204b598686 0x3022d6c95313fe 0x1694255845113aa 0x196c016803114c2) (w 0x10545618b15172a 0x21624eac5b30c0e 0x81c5f58a619e8e 0x27545ca85bf05b6))))) (q (q (q (q (w 0x21ac3038415162a 0x13d442085b3207a 0x254c00189bb122e 0x19dc2bc8893126e) (w 0x1bb465945ad8b5a 0x15a438083f71587 0x7a446c88b707a2 0x16b40e981dd03e6)) (q (w 0x16b644980031376 0x16fc16d8beb10b1 0x2c5410383ef172a 0x16cc4ea8607082a) (w 0xc4dd84f51082 0x404c81e886b12a6 0x16b438d89ff126e 0x224c373898512da))) (q (q (w 0x9f41cc45ad960e 0x43c07f8f7b134e 0x3c8456185028733 0x32ac1cc450390d6) (w 0x21ac281810f01fe 0xd462d43998ad2 0x181c20a8b15172a 0x2104281c5b30ad2)) (q (w 0x1b9e0e981e9116e 0x254c00189bb0b5a 0x26ea2d6cb071126 0x2afa4eac0031596) (w 0x31da561c3f70656 0x16b44ea4b5b8c76 0x192c23645ad960e 0x1b743068d371ace)))) (q (q (q (w 0x1c0437587050f0a 0x2dbe2bc8b48960f 0x12640b54b938e02 0x2e56363893a8933) (w 0x2e2471f84151285 0xc5ccc6c30d8e 0x24f25e8c5c9174f 0x15e452e4bdb8d8e)) (q (w 0x594035812114bb 0x285c540894102d6 0x20bc412882d0ed2 0x17245e885fd0dca) (w 0x2f962bd8ee097a3 0x16b46f08bd10b59 0x9e41eb891097a3 0x1b4450b897b173a))) (q (q (w 0x2ebc3728569104a 0x24f44758c05118a 0x7740fa800312ea 0x226c2b487f09223) (w 0x2ff600a800b0022 0x22a41fb81bf1921 0x2c7c0dfc3d110b6 0xc68d800317fa)) (q (w 0x6fe47b81be963f 0xfda602cac310d1 0xf446028183065a 0x244c5ac884e980b) (w 0x301400a800b0022 0x15e45e1484f87a2 0x1c0417b82790d6e 0x2d663c283f7157e)))))) (q (q (q (q (q (w 0x240a602c6c7113d 0x238c44d86d10a06 0x1b944128a1716b2 0xf440df884f0bfa) (w 0x1b1c46041bf8006 0x244458f81bf109f 0x7a40f981dd03a6 0xf442b48ac2837f)) (q (w 0x248445f8851113a 0xc0df88df124e 0x7cc0ee81f503a6 0x412c46141bf83d2) (w 0x7cc0df895711ce 0x16b45e881f503ba 0x20b4540809c837f 0x1b942fe8b989223))) (q (q (w 0x2d6629f8b0c963f 0x1c0a608c6c71285 0xe2260ecfdd0c9a 0x2f6a623c22d0456) (w 0x32440624c5983ea 0x71c255817d0342 0x3a342bc80a90b3e 0x2ff42b5855b10b6)) (q (w 0x686001853f0ad2 0x16cc303811910b1 0x4664a182391362 0x4641af83910ef1) (w 0x250c4dc85fd0af2 0x1d243c3871b136a 0x1da44a088251466 0x46c0d0815d105e)))) (q (q (q (w 0x2c7c4168a8107a2 0x6fc62c80030b92 0x2f440e981f303d2 0x140c5c441198b5a) (w 0x1b1c4a841a183a6 0x2f440d08118837f 0x209450b8eab0b5a 0x16b400185c9163e)) (q (w 0x6860f48c048233 0x16b40d08119109d 0x16b46f08bd103ba 0x21e208cc5ad172a) (w 0x16b408c81a18d8e 0xf9465383e88233 0x1b1c2d64779808a 0x213e28c89468b5b))) (q (q (w 0x46400185ad1286 0x16b658f8de08233 0x216636e8c471fb9 0x2506046810f0361) (w 0x5fc0e08e550181 0x163c05481ce8383 0x154c2b08e8c963f 0x16cc3038b1497a3)) (q (w 0x73c24d80c6980b 0x1b1c4a34c598152 0xfd481583fa98ef 0x5942da875e994f) (w 0x3b040fa8edd0236 0x26ec4d789750c26 0x3d62655c2730006 0x32be13985c91ee6))))) (q (q (q (q (w 0xa8476d82db04a9 0x14ce2998c98997f 0x108432d8a8709f1 0x3e344f28e9b1dfe) (w 0x3e543964ccb8af2 0x9cc08d812711b2 0x3e442108e4f122e 0x7d42d986091d36)) (q (w 0x332c28f898513ca 0x332e08c8cab0da2 0x32ac665851f13b1 0x32ae0018a490232) (w 0x594665c8d50ebd 0x34de28f895c9a37 0x32ae655896d0006 0x177c4928c9f17e9))) (q (q (w 0x1b7438087850d6e 0x14644dd4d5184e6 0x35a60018f8f1ac3 0x32aa6b6c6091081) (w 0x3e32655c1191ad2 0x185476d4d698e2e 0xe147bd8353153e 0x9cc36e83d118e6)) (q (w 0x40143544c73922e 0x2f7c45d4d97867e 0x365c4ff84b510d6 0x9cc1438a350956) (w 0x35a44ec8d69122e 0xa9c25a8bde9177 0x1c6c44c89ff146a 0x9cc36e82871176)))) (q (q (q (w 0x22ee6b489d9122e 0x236409381dd1ada 0x35a44a989d918e6 0xc6b489bb0a32) (w 0x35b46b4896c9adb 0x62655c1191956 0x22b26b6c5570aca 0x365e29f8569013a)) (q (w 0x25226dac5b50fe5 0x3df46e28dbb8d86 0x169429f84ab15f6 0x7d42bc8db5013a) (w 0x1b7436388e3128e 0x28aa57dcbdb04e6 0x3544492811b0842 0x36d404e853f0f0a))) (q (w 0x2f9446082730af2 0x16d43b14d5183ea 0x15e42d286e50d06 0xc5c02247639b6a) (w 0xfac1f28a411bb3 0x20bc41287bb142e 0x15e46da85a50ec6 0x3b1c1f50b92))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16979255381),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(17,626455695070067496728996790336),(18,1035953269896061033),(19,8486511172590022500448),(20,515044718053547161499015979150),(23,66800826099900788803485832),(25,108313439240333),(29,59243416400319521383055493),(34,1819512527936544812),(35,103374078517964623246032903),(41,9076843046387410083975),(48,693316547372087957579322564630),(55,19948751844240868136501252),(59,633901773232363854543366946840),(61,7084310912915574169664),(76,547233879010451197975512285317),(78,12986944727638753157145),(90,1031424932129742981),(102,4169401060404111065105),(105,5192923329041046821265003422449694),(108,9187550532977523703905),(110,7637672709877039988872),(118,77379554490089513994674333),(122,1080956277666685031),(123,8892118866382264983697),(124,10330559509787811454981),(129,9445818463007429492847),(131,689132662241525788),(140,626467481986069718775355588628),(142,983009019136208714960300400665),(145,616563055420211393316076634262),(151,1139543212245655728),(154,212945636025492529259076435972),(159,983009018435182895615164186628),(163,9150553421901131186296),(182,711652309847171096),(183,3837386676580274069545),(184,633901773564544882001931173984),(193,9445872508950931685538),(194,1139503075641204841),(195,9224358429639325401247),(196,4169428084752130695193),(197,65893578449967793822720146),(199,2398355975300804935697),(200,4169428083101386858537),(201,11806335077677747380245),(206,240186059803931909357631078412),(208,98966248038424),(209,62870636581021727692275848),(211,1035950524204638342),(223,131953475919984),(224,37387782960699731743028992861302489221),(226,2251609936497483573855380341899308),(229,4503148070054836992469201363058833),(232,3800466176181140906009),(240,9445872508951535820962),(252,8194373286364155847656212084916256),(256,10330469431197724491796),(266,7121303500598176719010),(273,20871757886),(274,10330361346455935025169),(275,42041541452769047333196274784535830685),(282,8855446054064213532768),(285,10773348927599370608644),(294,8855193846987522646046),(296,810742502202318980),(297,1026915284316102788),(298,1026919682631049348),(301,144296839149656700434263349706304727998468),(304,108203325431501441642864647),(305,6912663599),(306,10846928735012546469894),(307,252559716987521837668862312452),(308,10847144912193109417990),(319,819750800968704134),(320,117110136520857),(321,1035923583082487942),(322,1035927981531652230),(331,4058720593213074628633),(332,96716463884617087231197205),(333,34155954726160522683949092),(334,1108018014987870377),(342,959367338091946117),(343,1031445275242807444),(344,307041168638452088749129302044),(348,8215069155850231684807248299835396),(351,4169428084751660736537),(353,508963389050642502),(354,102266259734690),(357,500916249433740747871160036878566971506754),(370,210013029539887),(374,9961593115210722435078),(378,391848904930615321),(381,8191178623676855869590),(385,19647332181198187853430801),(390,33248928320056223494045713),(394,11806208974138261053457),(412,1085473625552068770),(418,508963386902896681),(419,4990047224107268041964047867977864),(428,837769598330101906),(430,29319919527907518755242016),(439,633898145016027458707578421407),(440,19647332212727234408218646),(445,3210048754887929675798),(446,7121235940555177058457),(448,130857387729111),(449,104465886920854),(453,2892057),(456,210013029638203),(460,23112760259408978518761341643801208265777039212560),(471,633901772789642017668884349088),(472,307041168527758110209454997532),(474,14905446628856175190060),(477,29319919527907518419558425),(482,210013029621791),(492,3579060199205053530137),(497,154485075001366),(499,4058752127205888016406),(502,42705668583690570088764369582725144712),(508,5071174384525991514641548581249174),(510,1491011),(511,32040223973969267557703684),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(518,633901772974109453457707761823),(527,1026937276964839556),(531,1468220762757849094),(532,1468229558850871302),(537,8043748802220791185540),(542,77380144826425120776323206),(554,1513271053555212304),(555,9482446177196128600118),(556,15053020595190753755202),(558,923326993851793540),(560,210014103412795),(561,932334193106534532),(563,4169428067158266970160),(564,986377388634980484),(565,810742502202318997),(566,119860593524899),(571,227056735281246),(573,140754468577477),(574,139102516584605),(575,125355601207437),(577,1117010363385913439),(582,188022327484495),(584,12986944727638752878617),(585,108211847831768195266109472),(588,4464580457792821952520),(599,12986944728737727643665),(603,831924723608170158328480210953),(604,168797668150216573936684183442075429158916),(605,113949818828313847023517751),(611,1396163717401862169),(615,702645111263600673),(619,1860038328989442073),(622,1139531116677685405),(623,76472859994752709825937568),(625,1130507972356915350),(627,12064675088394053337134),(629,138555109965948),(632,9335174030108284944436),(635,508963386433019926),(638,1157564208629153856),(640,12618009843414642122777),(641,626467483794053315380722794653),(662,124807321936022),(664,1139540463197888669),(665,1010193228122421061514877747227),(666,10330415389651463372805),(668,8486529193585601749044),(669,716156463525953590),(697,14610298741271156064322),(698,12986944727088862855199),(703,12986944721041146249247),(706,1540281106178498585),(707,1035953270701367401),(712,9150589481488032718968),(715,123160269340830),(716,1071984270166769830),(726,113648361907016739479928916),(730,124830151204892793897754711),(734,6383334645262242160775),(741,12618072903707244871767),(742,69822734924161527816855684),(748,227052842434582),(749,8117288055794293702803),(752,1031423831812808851),(754,8486529178192438960152),(767,8892371074559071428756),(790,8215069155849715135436939159814150),(792,720660063086346375),(793,207265525981278),(794,15089828501747556081668),(795,959367336615452819),(796,4464580491881843449881),(798,210013633912911),(801,13429788191944442740780),(810,9445872497402972569762),(811,1080994217999302828),(812,1135039063399170220),(816,1035953269560516713),(819,13503521126143398363182),(824,131957436235982),(825,131957436039342),(826,131407076245678),(828,1720437187378135121),(832,106389641581193717604556832),(840,9445872513900143829169),(847,633901773564567394503785463958),(875,1080989266169765993),(883,344406966077623092725127089821104621232153),(888,138555311210682),(904,132506654990502),(919,1751936540138848260),(920,117659824472149),(921,1769950938648330244),(922,1787965337157812228),(923,140750441799847),(924,1751958533056086060),(925,1823994134176776196),(926,1842008532686258180),(927,636377351706831180216216756393),(928,2793793),(929,6715326459403781218327),(930,31435871731111196889497625),(931,115456548303288441397321772),(932,3547445),(933,62870636653085369849487502),(934,9150296695277598482455),(936,12987016787982039621649),(938,3481873),(939,3547409),(940,544997684298965086),(941,1585320401255530525),(942,16644866260),(945,2587200894346044814748185820342219059319242777),(947,3514649),(948,3547417),(950,12987070831177568067609),(951,3350811),(952,1842030525603495980),(953,28412044404924499362005014),(954,3547423),(956,1000352269977598010409013837856),(958,74357793388417197140197542),(959,2531625),(960,1080990369707925609),(961,3481897),(962,140754468757724),(963,3547433),(964,11437373169105750794247),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,188029843783767),(971,11252991316006586122306),(973,1265544484197007380),(976,9445872501804106162344),(977,1080989265834221673),(978,72544367761002404471300265),(979,8855473082259047522356),(981,3547447),(982,100617461932185),(983,12986944728737794744349),(989,3547457),(990,9150566962390518767736),(991,436896996771946521),(992,32040297760945562395926534),(993,3252551),(994,3252585),(995,3318087),(997,12876304794493026664514),(998,14942340130748496445506),(999,14610298737421724516418),(1000,3006791),(1001,756685010740740136),(1002,1026900988382969956),(1005,8523265057399357382818),(1006,34155954870289456265691158),(1007,869295344739147911),(1008,136899667329052),(1009,136351522422869),(1010,140754200363239),(1011,127004935749767),(1012,106389641590200916993515552),(1015,20605184100368234344513846969725632540),(1016,954843394345042004),(1021,125356539822133),(1022,864771401797632064),(1024,1896075923242672166),(1025,3449191),(1026,3481959),(1027,633898146418124141091108487301),(1028,136904230830164),(1029,1134987379439861884),(1030,307042076661112988414421516332),(1032,9076843046387410321543),(1033,1080944183911415920),(1037,9150598493085333971064),(1038,3481969),(1039,963850593599782998),(1041,819735405523927094),(1043,3449209),(1044,210562986991686),(1048,1035908187637710950),(1049,684627416702812184),(1050,3121473),(1051,1153027619761152153),(1052,125357210992693),(1053,1121524414547886164),(1056,136354743648309),(1062,8560104498502420471974),(1063,117110068740148),(1068,1040432130780553366),(1074,139104060465372),(1075,4464580475937247166496),(1081,8781695141208258961583),(1087,548888),(1088,1008886589873487968),(1094,9335047913926496157736),(1095,63475357754257671850197139),(1100,636375536251859229494211821730),(1106,77380144848956864486310063),(1107,810728206269186100),(1113,11806353092076256960529),(1117,344404307621658761503808097331816352186390),(1118,711649014467035166),(1123,7822108621017824526366),(1129,1080995317712216241),(1130,227055661408278),(1134,72544293960510360868069524),(1136,9335115478367811109060),(1138,761196308224721044),(1140,12987016787981436035104),(1142,1130524467044843668),(1143,1117012568181407864),(1144,58488303706884515642788943497550602256),(1145,42041703622902406137629995755284906024),(1146,3468379716618840866835),(1148,1441187618913255455),(1150,105181121517887267174752284),(1152,1585381974309847072),(1154,188026622558295),(1156,423386197419933718),(1157,131957435982001),(1158,4706083592785844875714312574918788),(1159,8560329705973257527462),(1160,13909281931324230737945),(1162,15827815375333310595089),(1164,77380144848956866029813934),(1170,8560329705973257527465),(1177,207264452108310),(1183,136900472635432),(1184,8117526747124300128389),(1191,49186425787276915460773513363131277348),(1196,11806353092076257116189),(1197,125359358738485),(1204,4169464099250867585028),(1208,197369921331294),(1209,14905446628856175239197),(1216,1012738319093439244299231444996),(1221,125358553636948),(1223,15302557817),(1225,111225344864159680141066285),(1227,9335097462319832539309),(1229,815235655193903188),(1230,1121495269704892468),(1231,8855464076159304409142),(1233,1000289707808124493122297569312),(1235,1116972980930379896),(1237,138553766936697),(1243,1720563080452825167),(1251,38552277361872608387087034337868374161),(1258,1139547053220429911),(1264,122416357268346466149736454),(1269,9445602261083559813265),(1274,7822243745500931227794),(1276,89464347790445215033270289),(1278,98967322140813),(1282,8855473083358559150134),(1283,99517413433477),(1284,1107989974220185750),(1285,99517144998021),(1286,210013029589023),(1287,16913301625),(1288,28412966638541544381030407),(1289,28412966809682178847457288),(1290,12618009843414641926169),(1291,3383639),(1292,3383607),(1293,1121523316177625223),(1294,2287643980713353723924),(1295,3136194219649335025689),(1296,210013230915615),(1297,3416445),(1298,1071984270166614182),(1299,10330568524683647590420),(1300,210014305050686),(1301,28412966809682178847457300),(1302,3468379716618840883220),(1303,23019110462),(1304,423386197889835039),(1305,3383679),(1306,436896997979717654),(1307,1540282755445891079),(1308,5838921759),(1309,194071185047614),(1310,8744567407048492089396),(1311,8744711522236567945300),(1312,122416357268346466149736473),(1313,1139547611097506012),(1314,869299742987010207),(1315,136901277941812),(1316,98964100251700),(1317,105561170018368),(1318,136349710483540),(1319,10268639316),(1320,136899398893592),(1321,1139547610493542593),(1322,8053751832),(1323,1139543212245655709),(1324,18777313049614705084634754833572741124),(1325,1107991623487479967),(1326,58492968678426027345008796844060360708),(1327,136903425523796),(1328,8523265057398753345686),(1329,4169428084752600662048),(1330,27717525598),(1331,3468280653921994932253),(1332,10268442708),(1333,1855536379099480096),(1334,111225640025578959729721392),(1335,57181517570127),(1336,4169432591650762768422),(1337,3416405),(1338,633901773896662836523308433567),(1339,136897251508308),(1340,1040432131183337631),(1341,105563384610880),(1342,3579091739247999762464),(1343,9076843046387410722982),(1344,3514721),(1345,29319845686888028388589600),(1346,1026886692449812564),(1347,23019241566),(1348,29319919473864323226796049),(1349,76471679358093246757339166),(1350,100065826471990),(1351,210013029670967),(1352,72845455256526777146785932),(1353,391848904930623519),(1354,495431697299800096),(1355,76169447826614099730939934),(1356,1026920230775717942),(1357,1720437186975481918),(1358,16577372308),(1359,869296994543542434),(1360,6752319066331931508788),(1361,1441187618577842208),(1362,1153054008711389344),(1363,68627683403847411230081392020648607799),(1364,6198795141428650868776),(1365,508965588745044016),(1366,9150274193224595308596),(1367,1153060609002873052),(1368,140754468831411),(1369,5132006761078974153860047088025630),(1370,8855126288044705611828),(1371,262470492037476332793191841836),(1372,12147990675),(1373,14295670931),(1374,968383332164452484),(1375,9445872497403173912738),(1376,29319661219429147002175496),(1377,633901772789642017668414570641),(1378,1697892797337960480),(1379,105015844151461),(1380,3416373),(1381,136353737015392),(1382,1153060609002676381),(1383,10268639318),(1384,8855464059666629992472),(1385,436899747228860448),(1386,8781695141206178586793),(1387,855784546259771542),(1388,12282405012),(1389,76473819180408546650243222),(1390,4058707070319363227680),(1391,76473745614136124027600960),(1392,423374103261872160),(1393,8449599694787132596372),(1394,127554691555352),(1395,4464580475937112850464),(1396,1139543209829277856),(1397,3383655),(1398,1139543212849668321),(1399,116010759012502),(1400,8560320698775009263749),(1401,127005405552775),(1402,57430876234641815261855886),(1403,279807698175895012607363776544),(1404,8523251546599871127699),(1405,23386847569632814824540076547156729170195829678105),(1406,4169428067158266871840),(1407,227055460081686),(1408,194070111248406),(1409,3579091736498750619670),(1410,1085473624411127944),(1411,9445872508951670259895),(1412,11806353092076122857501),(1413,93695846661227923003334678),(1414,1585320401323089952),(1415,5192923330552536308345291024965794),(1416,2629929),(1417,125358553669716),(1418,1044961022799683748),(1419,9076816018191502762162),(1420,188022998622278),(1421,963862685744357416),(1422,9224480046622218576019),(1423,68009715161141307633746065),(1424,711652310518341665),(1425,11363487112520337170452),(1426,633893007081280543944603836441),(1427,3449175),(1428,188573828309086),(1429,74357498236005667501957255),(1430,1720515808097206366),(1431,227055460081734),(1432,29319661219429147404869652),(1433,51681207705638),(1434,1153060608667197597),(1435,125906363785389),(1436,76171182117838041390874820),(1437,76171182140357687318487176),(1438,8560320698775009403044),(1439,495449289687171103),(1440,3449129),(1441,279807093712985176152765308945),(1442,959382182504931349),(1443,1153054008711422112),(1444,1720513058646966366),(1445,138548666343448),(1446,125354526810136),(1447,968373436358566035),(1448,1139538264443338957),(1449,9076667379610442629270),(1450,23690199102),(1451,77380144830941916288123055),(1452,1585388571379556384),(1453,77380587539282838315892845),(1454,29319919527907518889558048),(1455,3514711),(1456,10920940892388331790341),(1457,1544788004811014176),(1458,9445602253386978418841),(1459,25637150814),(1460,1139534413736312985),(1461,9297861642867715055701),(1462,125358553333813),(1463,14094442976435948494935),(1464,75262384554053699334561942),(1465,9335065917328345809041),(1466,117661971955765),(1467,8117553768722198667412),(1468,1153027619291390109),(1469,116560447381558),(1470,12987016787982039646225),(1471,1153027619224346784),(1472,10330613552982870114321),(1473,117658348167263),(1474,9076816018191838306482),(1475,227059285286982),(1476,15302295673),(1477,8855193845888011018268),(1478,12282405028),(1479,11806208974137992675345),(1480,76473081517817778801025186),(1481,945863570601529260120547795031),(1482,100067638714422),(1483,138553766936661),(1484,9334863215757930315860),(1485,12282404997),(1486,9445872502353861918882),(1487,3449113),(1488,139104933036273),(1489,1139547611433074881),(1490,8707655931444088512657),(1491,9334863215757930315863),(1492,29319845686869884097691656),(1493,9335097462319832473764),(1494,93695551328666361425813529),(1495,864776896871931929),(1496,3579051193653321211926),(1497,138550545711189),(1498,869295345208918175),(1499,609138438975003871652071530518),(1500,257506036793998641153001570312),(1501,188029843808343),(1502,8560329682331811217544),(1503,12986944728738130296861),(1504,11363487112520941248532),(1505,56829324605287432133439569433671221335),(1506,633901772789281685713866965040),(1507,8264789916147530276873),(1508,10330424401798990340103),(1509,869299193499607185),(1510,4219216619733235869011128433573952),(1511,19647258394216945212899348),(1512,9335065932723455115348),(1513,1044961022799618212),(1514,210012559908895),(1515,9187334333253817720985),(1516,9076761955201610662040),(1517,105565196853312),(1518,1153060604975915181),(1519,1116968032187777040),(1520,210014305050718),(1521,3137895),(1522,3579060181061500870676),(1523,105565935476894),(1524,1121523316177813670),(1525,963857191877664901),(1526,77380587593330981445443746),(1527,125356876406952),(1528,1107994922022486151),(1529,9150409318807683252344),(1530,131957435981998),(1531,8117346605888185802900),(1532,33551491928950896100589612),(1533,9150242661430939549736),(1534,1139532212699037724),(1535,74357424264358147300638888),(1536,991299),(1537,13577312604388730921008),(1538,127008962683044),(1539,9076870067985174544455),(1540,1153027618351866001),(1541,100617462063273),(1542,16845807764),(1543,9445818439364641046688),(1544,116560313131092),(1545,4464580488032411901977),(1546,544992735825420310),(1547,76473782476078179308183687),(1548,9445602261083559821457),(1549,9224227823600260079773),(1550,5132068672589819325832099934757014),(1551,12147826821),(1552,9076870068535266418886),(1553,544746211905130189792035971220),(1554,138552693194873),(1555,16913170553),(1556,1153060609606951141),(1557,210013029621815),(1558,1080990368634101844),(1559,123314344747336099095494722),(1560,8560221604188903317640),(1561,77380587377131808972079252),(1562,15235195044),(1563,14942159953224739758086),(1564,124806717800596),(1565,1067447680156934276),(1566,136353669947512),(1567,59847953106111429574983815),(1568,8560158547195238596744),(1569,1040432131183132807),(1570,9445818464107210014927),(1571,135252212474006),(1572,614081130122138649675026276472),(1573,1031423832416747653),(1574,1108016912255041711),(1575,1107986125795221654),(1576,77380587539282839456882836),(1577,684628510845075480),(1578,1040435979809628310),(1579,1080943079768596521),(1580,512564606734553706001419346056),(1581,8117310574342186369157),(1582,47833118138390),(1583,8855301943827497287845),(1584,9150233644881339097129),(1585,1153060607593128101),(1586,76472970819338938034225314),(1587,8781650092015765151889),(1588,8855391997672062066729),(1589,6494006103054195196039),(1590,47833118138393),(1591,954848893111279751),(1592,1121500773102297223),(1593,74961924081164407383777400),(1594,4464580475937247068192),(1595,123157382897760),(1596,210012559884319),(1597,1121500773102297238),(1598,140754200363191),(1599,99517748977817),(1600,532369531816794499237045960839),(1601,7047444454062500708488),(1602,12148162693),(1603,633901773084789917900367741088),(1604,68916889100670197430460564),(1605,3579051193653321211912),(1606,9445872512250809188533),(1607,1157561459784024129),(1608,869296994543485073),(1609,1441187618913247257),(1610,4169432591648816554025),(1611,210013231210558),(1612,123314603042287727034376258),(1613,64079746868077093224218708),(1614,139104060407987),(1615,8523220018653901873302),(1616,10330320812410021150725),(1617,11806425149670160670752),(1618,136354744402004),(1619,9445872497404247556256),(1620,8855193843688987762712),(1621,5132021612429292696282166200573972),(1622,1116972981668618360),(1623,1121523313090568342),(1624,436900847075967008),(1625,9150454357554480742416),(1626,8412584580857035210768),(1627,436899197338763296),(1628,1396149973036507155),(1629,9076667379610442522774),(1630,968380035039142047),(1631,71637415128336662732808358),(1632,1117018059497611305),(1633,1026918033095172228),(1634,1585320401255964704),(1635,402943173672859393384863905456401867415558),(1636,10921089541962830520356),(1637,154487893975062),(1638,125356540370998),(1639,125357211459648),(1640,210014103412791),(1641,5192923329040936136274417992335401),(1642,1153060607123431581),(1643,1867862),(1644,633901773527669423096294776980),(1645,981897982156210240),(1646,136353871233108),(1647,2398355985748178763798),(1648,7674638256169058181253),(1649,53199119357155448965939336),(1650,9335065917327406284959),(1651,89464348038143194538647559),(1652,869283249304879120),(1653,170427993546777),(1654,136354743689336),(1655,277330608654923736974124138512),(1656,72539681652918763341316112),(1657,9298127387684947132540),(1658,1157493281471881280),(1659,76473450466210050599018641),(1660,9445872497403442266260),(1661,25636462686),(1662,210013029670971),(1663,77380587593332631719485585),(1664,633901773896608793326840447135),(1665,1720568578212225056),(1666,207993875794555024665588318212),(1667,108312969494662),(1668,68916630846242718391238756),(1669,72846562344937562890952873),(1670,63472786966907651102848931733105393708),(1671,1026940575633997924),(1672,968378385771700374),(1673,76170185763930494244798588),(1674,4464580457792821968916),(1675,257506036793989633953746812936),(1676,74356870862035935812698271),(1677,3579060181061098192916),(1678,14610330271413866733609),(1679,8154420226473410658320),(1680,1139543212245418148),(1681,125356540076086),(1682,9334908288042517389469),(1683,1589788262325731336),(1684,14905446628855839596585),(1685,8892375605650314944687),(1686,981902380337037398),(1687,1121496924677128255),(1688,1153027619761291423),(1689,9335169515514481582200),(1690,9335115471767049961634),(1691,136901412159542),(1692,117110270763165),(1693,9445818439365110784145),(1694,25637544030),(1695,626470506219255790949660500104),(1696,136353737015382),(1697,1117025213370474616),(1698,170980568129567),(1699,76473450434699699634307231),(1700,1153060609002873019),(1701,1153058409979240617),(1702,1134993975838253151),(1703,1026921332502528168),(1704,191585055279281646442535386994995101991918225072529428),(1705,6235476935654773530676),(1706,633899657538392573542959300776),(1707,77380587633869974691758242),(1708,77380587570810235804811420),(1709,170428664832022),(1710,227053513662486),(1711,154485746229270),(1712,136354542321748),(1713,14942340134597927993410),(1714,207262103035942),(1715,1108018014988288207),(1716,1139547610426122409),(1717,12282404885),(1718,9335047913926496059420),(1719,12987070831177568526368),(1720,1482915),(1721,1139547611433148585),(1722,436899747228549142),(1723,1265564827913945120),(1724,29319919473846178935898120),(1725,959366236432547868),(1726,1860092760788566110),(1727,23690993758),(1728,9445687834968802443280),(1729,125354929463326),(1730,10330568524683177787400),(1731,1080983771162443888),(1732,7859209291242790887558),(1733,138552693194853),(1734,609136625549358428175966994566),(1735,135252682399907),(1736,1540282755445891091),(1737,1004363196553461792),(1738,138554572144741),(1739,7140034645853266710262898562924569),(1740,495449291633688608),(1741,72845455265533977341075596),(1742,117110136520861),(1743,136903559782486),(1744,1445715960505622566),(1745,8154420255614295228580),(1746,436899745550827551),(1747,7895918079571503816727),(1748,99517480640660),(1749,1468220762757849127),(1750,1612345848116158543),(1751,990909030104359060),(1752,7674638256168252850309),(1753,138555311210687),(1754,106696263910673356277162071),(1755,3088737),(1756,959375034069352613),(1757,125356406153268),(1758,11363433064927097757716),(1759,104465885880343),(1760,1008896482927362100),(1761,76472859994752709356159124),(1762,9445872513900143747292),(1763,3579091739247999451158),(1764,8855247895680609230900),(1765,896320791733518471),(1766,66498779337645340180627590),(1767,111225344855152483302244369),(1768,614066622385086949073238392952),(1769,14093821435703349223455),(1770,9297861653862831333392),(1771,279807698175895011507852148768),(1772,14905478176593689436209),(1774,9335137995816191828137),(1775,990912328840544404),(1776,98967321780264),(1777,8892375604550803300525),(1778,140754200436967),(1779,1085497268072390820),(1780,1153058410315260133),(1781,1062977070912282837),(1782,1121526065091354820),(1783,6752265023136403062824),(1784,7859128219301800099880),(1786,4624919282981349507999437320585248),(1787,1139547611433148645),(1788,1860034478551121945),(1789,609123930057148854216512536616),(1790,1121527164602982497),(1792,140754200355045),(1793,1085497268072390852),(1794,7121298998646541639825),(1795,1044961022799421573),(1796,1035925232349929606),(1797,508963389050642454),(1798,495453140528119846),(1799,1441187618107940889),(1800,1031423832416821381),(1801,188022327074841),(1802,1540278906014588953),(1803,9224480049372071608498),(1804,1139543212245655772),(1805,436899747228540953),(1806,10330415389651731947542),(1807,10330613566177009647636),(1808,4058720597062372016160),(1809,12544222866020157857817),(1810,436896996973273110),(1811,7932955736241568268438),(1813,1720437187109699665),(1814,1040432131183288470),(1815,74357498236005667501891719),(1816,3579082729296207519766),(1817,3579082729297818148893),(1819,959366238378950809),(1820,117110270763161),(1821,139104932995303),(1822,188022327271455),(1824,9076870068535266394319),(1825,68009715161149554038136982),(1827,125359358943328),(1828,1139548160517644445),(1829,1697904892972556313),(1830,47832447107103),(1832,11843246591219194896409),(1833,12986944728738600329247),(1835,1080994217999245484),(1836,14094348405789092986944),(1837,74357129229057803179778183),(1838,9335137996365948010660),(1839,1139547611433066689),(1840,1062977070778040533),(1841,188022998622275),(1842,10330568524683647590408),(1843,1720428389808480311),(1844,1720437186975506519),(1845,1031424932129874068),(1846,9224227823600260079763),(1847,12987016787982039588881),(1848,1040424433796546693),(1849,138553498476640),(1850,140754468700371),(1851,711654512695975969),(1852,125906363785385),(1853,9482747966750479745108),(1854,77380144848956864553558185),(1855,981897982155816976),(1856,9335097463419545493673),(1857,106113610014769),(1858,1396163717603188761),(1859,1612350795918647366),(1860,12654975399053516062812),(1861,111225344864159681416273961),(1862,981901280825409620),(1864,131957436039345),(1865,125906632220841),(1867,1040435979809603750),(1868,1139547611500257509),(1869,1040457421293019305),(1870,981897982155882520),(1871,981889732597473426),(1872,1860034479021023257),(1873,10330568523584068886553),(1874,792726454291046533),(1875,720660063086346385),(1876,981897982156111924),(1877,188022998622230),(1878,210014103625815),(1879,68010268423848631332905102),(1880,170980367065110),(1883,855784545655709831),(1884,176477455261727),(1885,1008905832266203190),(1886,1022438075987951764),(1887,1585320401457225760),(1889,8486529194685113376822),(1891,11806776448033617215513),(1892,14093821435703147896863),(1893,8892402627796626940069),(1894,4169428086951623770150),(1895,1008926177124515936),(1896,262470492037476332790507159556),(1897,1000352269719158943043713048608),(1899,9445602264932790018193),(1900,5829855727764107403288),(1901,1044931881915957381),(1903,8744747577974843482260),(1904,3468379716619243560980),(1907,119687567288493311217205314),(1908,8117526774614708363397),(1909,124807321968794),(1910,77380587534764394274947232),(1911,981897982156128310),(1912,1540282755446136851),(1913,1135026966690889852),(1914,8892362075606959333524),(1915,12148039828),(1916,1085493417432424617),(1917,981897982156013608),(1919,1071983720276615337),(1920,761166618121920597),(1921,9445602261084029599904),(1922,127008962322565),(1923,14905446628856040955950),(1924,1040455771018887337),(1925,8412539543764673265764),(1927,16577372324),(1928,5756032705080064180249),(1929,9335137994714465509540),(1932,12544200348018799616005),(1933,140754200338615),(1936,5132068672287477190451355664416913),(1937,74357424264358147099312296),(1938,1040445326530781329),(1939,8855473075661977755750),(1940,11806353092076257017881),(1941,132502493905041),(1942,1040457421158785193),(1943,1107989974220185766),(1944,1085469776657326242),(1945,74962182511230070920511590),(1946,6420241645857945133211),(1947,1697913688730034217),(1948,544746211536186300568700092561),(1949,860288145685758111),(1951,14610321264217631965228),(1952,8744801638765108428936),(1953,6678405983748827086872),(1954,6752319077325906935860),(1955,869299743725289634),(1956,1040432131384615062),(1958,105009669398550),(1959,8264843959344669401113),(1960,1040435979809603753),(1961,12282405027),(1962,855784545857036423),(1963,815237304393580572),(1965,139104060399773),(1966,8449478080004202184840),(1967,6235720160275651002503),(1969,9335065917328211648672),(1970,8264965591174996852832),(1971,15089819494548301324294),(1972,210014304714799),(1973,11806425149670294937632),(1974,824254950418931862),(1975,436896996973273113),(1976,13577312604388730609711),(1978,9335183037310225391812),(1979,77380587593330983257538729),(1981,9150409306713055330424),(1982,5132071149981424160061995609325730),(1983,9150287705672744869909),(1985,122406949266701350246432772),(1986,135801834152105),(1987,1121528813467394217),(1988,7822243731756700311687),(1990,140754200354985),(1991,1139547610426384553),(1992,9335097462319832473769),(1993,237502095745118),(1995,9150598490336890331256),(1996,8892375574860163776647),(1999,9150233644883486449689),(2000,614081130122143145027645145104),(2001,9150337241971252297848),(2002,9335178533710396661980),(2003,1139536611148849264),(2004,33615920458638984961565922998374854480223581601833),(2005,9335097462316812542088),(2006,9335083925128846000281),(2008,132506520756388),(2009,99516809453721),(2010,11327897825714056946699801665292157669775748677636),(2013,138550679609398),(2016,8449424030210194456708),(2017,138553498271829),(2018,9297974251003831173244),(2019,594282856124284704547885072516),(2020,125359358738517),(2024,77379554359464781218594973),(2027,9335137994713458876569),(2029,13577348635934797389872),(2030,8523220015354494574742),(2031,135805055443113),(2032,257511174986999933356833144849),(2033,2150158273491163044391430960373764),(2034,13577744987886713667688),(2035,129757741392005),(2037,1112516666678870180),(2038,262470492037476332793661743148),(2039,74356280534697629862477956),(2040,70126183859670450447646854),(2041,9297983259302731743356),(2042,12987016787981905371153),(2043,262474421489161483201370275844),(2044,1116992773750194263),(2045,9445818463007429730480),(2046,1044949475913162761),(2047,1153058409173934249),(2049,127555161366691),(2053,9076870067983295602854),(2055,62871780364728738858016904),(2057,77682819079699906169593920),(2058,63475667403339058081732346164474994753),(2059,7121267464103166992529),(2060,614076596908614527499574190105),(2062,77380587593330982384902306),(2063,9445602261084499443874),(2065,12987016787982039916561),(2066,34156213156237184156049425),(2068,1139536613564719249),(2071,10921269685947455537160),(2073,10330361346455935041543),(2076,10330613552982870097937),(2078,34155733495824480477544465),(2081,9076622340864584360083),(2082,1121523316176773159),(2087,391830211957825556),(2090,62870636653088118829883534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bec3638d51128d 0x19dc5d34afb97b6 0x91c5784ba78b92 0x2e9c3964d518b66) (w 0x4646558afb0dc6 0x15742b188a895f7 0x102420289249bb7 0x3cec11f8bbc9be7)) (q (w 0x37fe0a581451be6 0x250a3d2c7a51dfd 0xc3638e298a32 0x70257dcafb1956) (w 0x1e3a0e0c08d03fe 0xfaa71ac39d074e 0x1e3a6ecc3e51bb2 0x2e2271fc39f075a))) (q (q (w 0x32ac08c8afb0c12 0x296e52d8bd88c13 0x5943af858915fd 0x339436388c1024e) (w 0x2bee38e8f0303a6 0x108432d8a871631 0x15e45c48e9b1dfe 0x2bee57d86c7128e)) (q (w 0xe0c74b805d1e89 0x3a6c7c88d511e8e 0x2bea5ecc2730b66 0x13d436e860914b6) (w 0x3c1a08cccab0232 0x18263bc8dd90556 0x278430447798e76 0x4645ca4afb8af2)))) (q (q (q (w 0x1c461f41199956 0x196c60384f880e3 0x4640d04b958e1e 0x466001811914aa) (w 0x285c28c8eab128d 0x250c603c12d104a 0x3fc4534cab8006 0x16643578435055e)) (q (w 0x7a432d889f176e 0x210c29f81650e12 0x2d7c74482570ed2 0x15e427d89090fd6) (w 0x16cc7828519128e 0x32ac3728b991712 0x18540018943025a 0x33962e481190d8e))) (q (q (w 0x32aa722c12d1ab9 0xc67285ad0d8e 0x176a655c1190b92 0x130c74645db81fe) (w 0x196c2d98bb699cb 0x184c368870b150a 0x1eac4ec88450daa 0xc6ad8e1f077a)) (q (w 0x14946b04a85825a 0x4646558003150a 0x2a1608c812d1abe 0x292a5dbc57909ad) (w 0x2a160018cab150a 0xc38e8f8d1ac1 0xc1479a81cc9c9f 0x1e5224dc49d0936))))) (q (q (q (q (w 0xb2419086010f8a 0x1a24342835f05c2 0x2064118865b0ce6 0xa8c2cc85b70f32) (w 0x10d431d8657176e 0x126c0098f5b0c2a 0x244255871b13fe 0x291405f80c7075e)) (q (w 0x269c13a85bd0142 0x15a44a085db067a 0x77445b886b11b2 0x18c0e981e903e6) (w 0x4b42e4816702ca 0x26ec48b83df050e 0x2fe72789d90006 0x2fc190cbb70ebd))) (q (q (w 0x2a146b48e4f13b2 0x387a05fc1191956 0x146c49e89470642 0x2fc4a989431ad2) (w 0xc6558119025a 0xebe0018d60817f 0x276424dcd5f1c3d 0x18060968985075e)) (q (w 0x146c3f2860516d9 0xc40446858e2a 0x1a14096849b0f2b 0xc65581190c02) (w 0x18060018cab1496 0x276419086e702c9 0x4b400189bb075e 0xebe08c80bf1956)))) (q (q (q (w 0x95c1fb88d317d1 0x4b426383770766 0x1b444d88dfd1d62 0x232442d861119ee) (w 0x74c0ee851f11ee 0xc0b3816500da 0x332c2bc8717025a 0x32ac49f8a77025a)) (q (w 0xebc08c80bf0006 0xc6558a490c02 0x21e43638892817f 0x220a0b3c0bf0233) (w 0x2eec5f443af8a36 0x59c0018a508c03 0x15a438040bf817e 0x8ac137818282cf))) (q (q (w 0x1ad46d789248d0b 0x3af2373c6150d66 0x2c3c0c18d2b087e 0x1f162b486dd0c1e) (w 0x2f0a3f2c6c713b1 0x202635986b71a7a 0x234e50b8a3316ce 0x1f9249fc6c7116d)) (q (w 0x5c2014a858a32 0x107420d846d0026 0x107613c81828837 0x3bc0af80670ef1) (w 0x1b1c4dd415f81ca 0x2a160018a85161f 0x15e413988d302cd 0x2eee520860896cf)))))) (q (q (q (q (q (w 0x236480a81fb19b1 0x29045af8c6d1086 0x182443584ad0f9a 0x1fcc5be8ebf0b4a) (w 0x15a45b381f50f62 0x269445b898513fe 0x1724363896d13ee 0x9cc2da4b678af2)) (q (w 0x19141948cbe9787 0x15a438281830d0a 0x1a1630788e71142 0x1b1c48b87c5116d) (w 0x3ac0708b670d0a 0x2eea342ca85017e 0x33ec50b882f0f76 0x15e40fa88251466))) (q (q (w 0x15e44168a810b4a 0x234c38047c583ea 0x13cc20b8f7a96cf 0x28cc0b386b51692) (w 0x5a20b3c5690af2 0x1d7c0af86091f06 0x57e07280ef0f62 0x59c304cbd511b1)) (q (w 0x24dc0fa815f1466 0x27dc4d2898513fe 0x38449f86c712da 0x8ac20e416781d6) (w 0x24fe0fa8866883b 0x1a9a512c60d1449 0x289474b82f30c1a 0x2d9c3f985a50956)))) (q (q (q (w 0x7d420e81830cd6 0x245c45b89850ad2 0x1a140b386c712da 0x2a142bc80bf01d6) (w 0x1a163078bc282cf 0x59e0018167161d 0x3bc09581590ef1 0x5146f9477981ca)) (q (w 0x2a1620084f8944b 0x2c3c0b385190e59 0x1c643f24b498006 0x1c0a5a4c1671692) (w 0x1ae42ef8b678d1e 0x2d9c2cc4bbb8d6a 0x2eec27986e7087e 0x9cc36388b70ad2))) (q (q (w 0x25b25b3c60f0dba 0x3845b38bbb8d8e 0x2c3c2cd872d01d6 0x115447e4b678006) (w 0x19c39787d70fda 0x5a45c085a30b4a 0x1bcc46a875f0fe6 0x1cb433b85790006)) (q (w 0x26140fa89a50b36 0x359c3de84f288ab 0x30747ad86b30d6a 0x245c36e88590c9a) (w 0x115408d874d0ad2 0x38436388b7126e 0x1cb407280ef01d6 0x2c3c5b38bbb0b36))))) (q (q (q (q (w 0x2fc00181671692 0x11561098ca682cf 0x3b7c0198f471585 0x8e45a1472f8362) (w 0x24dc4ff89e51982 0x21ac3738d67055e 0x1cbc109820f13b2 0x1bac279847b11de)) (q (w 0x1e14380863b0d6a 0x22dc36e8569166a 0x1b1c4b689171376 0x2fc07580e10006) (w 0x5ec3f8423982ce 0x11ee0d581b1011a 0x236409386151175 0x1b9e4ec8c732032))) (q (q (w 0x1d3605d87570ffd 0xe645be831d096a 0x7f40d8808b0a06 0x49c0ad815911b2) (w 0x26ec2b480bf01c2 0x1b9c49b89d90006 0x2ac182415993fe 0x23bc13c866f0656)) (q (w 0x140c46e8f5b1a6a 0x6c4048808f1e8e 0x1d7c5c0886b041e 0x1b9c49b815915fe) (w 0x22dc80989d90ad2 0x1b1c4b689171376 0xf7c11c871d0e36 0x38400180eb02ce)))) (q (q (q (w 0xc71440ab817e 0x2720b3c0ab02b3 0x36d43b182398332 0x8e2182c2730c2a) (w 0xc6c4168ae71502 0xc1448e85ad1b92 0x25342e4800312a2 0x2abc5c4423983ea)) (q (w 0x1a143f9809d0a7e 0x2dbc32686fc860b 0x27408d853f10b2 0x285c5198a8109f6) (w 0xc142d68825105a 0x2fc2e4889f0472 0x31b4460893b0006 0x59c4a3857912a6))) (q (q (w 0xaba0b3c0ab127a 0x3845c487010d6a 0xc4a18569017e 0x59e0b380ab12a6) (w 0x1cb211cc12b2065 0x2e9c0b380ab02b2 0x251a0b3c0ab12a6 0x238c2bc85891566)) (q (w 0x18545ec8dba860b 0xe6647180031286 0x7a427d812b14b9 0x2a040ac89470af2) (w 0x16b4412882d142e 0xc07180e90732 0x254c49d80bf0b92 0x1b9e055895102ce))))))) (q (q (q (q (q (q (w 0x14c4380872f11d9 0x14c62b4871d0426 0x3c8461182791011 0x2304429808f07a2) (w 0x7740f981b10a06 0x251c2bc856903a6 0xc4a188e30a62 0x34d413c88d28dfb)) (q (w 0x140c04788dd1e42 0x2df4429820f0362 0x14c44a385790dfa 0x20b450b8a331502) (w 0x15a41cc85ad104a 0x17244a886e7113e 0x238c4a180bf01c2 0x2ac4a9893b0006))) (q (q (w 0x1fcc480439982ce 0x251c65f86850d52 0x3c0c28c8bd903a6 0x9cc307833f060a) (w 0x1c6c00188e31286 0x168c29f8b06860b 0x14c62bc871b03d2 0x15a4380841d11a5)) (q (w 0x251c2bc8531113e 0x20944168a8102b2 0xe6438d83050b5a 0x254c4a1893b02ce) (w 0x2ae2e480030156 0x1ea45af8eab13a9 0x4b436389851ab6 0xc160968eaa82cf)))) (q (q (q (w 0x213a1cccd5d1049 0xdd43d48b5f060a 0xef40018943025a 0x59e0558167127a) (w 0x269c0b489411f3d 0x2424133803d0082 0xf2446c81fd0bb6 0x2edc3af87bf078e)) (q (w 0x15e41b683fd025a 0x1724143851913b2 0x10600189bb0ad2 0x3ce2133c71d08a9) (w 0x7f443583f10656 0xecc1e488d91702 0x99c4ec812d0f7e 0xc48b89bb0ad2))) (q (q (w 0x27642bc8aff0ebe 0x15a4020893704ce 0x1b1c48b89bb116e 0x59c09680e10006) (w 0x39407780eb0156 0x20444534041817e 0x3c1412b86af09b6 0x17a448485b3055e)) (q (w 0x20920b3c6e51712 0x3a2427d441d976e 0x107437281670a7e 0x25440ac89470af2) (w 0xc4a1812d01c2 0x19dc2e48b9882b3 0x16b20acc00302b2 0x254c4a18159180e))))) (q (q (q (q (w 0x172400180ab0082 0x2ae28f8041817e 0xa9c1a383071d8d 0x5a4811806310b6) (w 0x7d43d8875f0fe6 0x26bc2da811b0af2 0x3e3c1398caf1cf6 0x25744ba88f718fa)) (q (w 0x1b5400186f30156 0x5660208d690c26 0x29da0b3c2990529 0xa6602086e30006) (w 0xa321a3c00314bd 0x1ed40228b410466 0x56c3bc873b14b2 0x16d412b88d50256))) (q (q (w 0xd1c0fa815f0c22 0x257407280ef0636 0x26e449389b51312 0x184456f415f8006) (w 0x57c71d8040868f 0x10400180ab068e 0x25d205fc159017e 0x1b5414c8e251cbe)) (q (w 0x2ac05f812d0082 0xe740fc40ab8006 0x2fe6ec831b074e 0x2b0a0acc003148d) (w 0x564020415f87a6 0x1d7c0b440418156 0xf941db8d288157 0x1e24037415987d6)))) (q (q (q (w 0x13ca0fcc3fd123e 0x4b43a14299881e 0x3afc0218fb4868f 0x161424881690b4a) (w 0x49c0ee857b142a 0x1eec3c381668087 0x103e6bb816882cf 0x3ce220ec58309f5)) (q (w 0x10408c445583f6 0x15e450c8aa68233 0x147c08c4531877a 0x46602080031106) (w 0x160e08c851d0fc9 0x160c4a3851d0231 0x16b621080708b07 0x28c2342c0a10181))) (q (q (w 0x19341b746e78792 0xdbe38087050dda 0x1bf614a877f06bd 0x160e08c85230b05) (w 0x250a2d5c5ab039d 0x14a40018583161e 0x4640018583135e 0xf8e1f181648b07)) (q (w 0xfca263ceb1098d 0x3ac516472f867e 0x1d8e09681e90e87 0xdba3bcc5790dcd) (w 0x2e021b7c56903fa 0x8f41b1477f825a 0x1ef66d185c48f13 0x1adc3c447d78496)))))) (q (q (q (q (q (w 0xcfc3978a75148a 0x1f961018c868f13 0x1fb65ee8bed04a5 0xf7615982b707b9) (w 0x2026101810b1865 0xd346988c850fd9 0xd623f6c789171a 0x35635f84f301aa)) (q (w 0x5aa1acc77911a1 0x1bac20d47798f36 0x5c220dcdc51eee 0x217a0b8c5b711fe) (w 0xc1c18c86a5098a 0x2046361892c8f37 0x213e2ab85651d9d 0x3e4479888a50589))) (q (q (w 0x186c32286b30dda 0x2296361890290b3 0x278a3a2c25f0e89 0x10e42f348bb8d86) (w 0x6ba21cc66f04f6 0x19d4352418b8316 0x11b6236840691a7 0xacc46ec32f0051)) (q (w 0x22c40f4888a91fb 0x12440ec886e9203 0x7a4450494d8b46 0x28c671a8ed293ab) (w 0xfa2523c54d0b4d 0x28c41dc8a598612 0x297607486349463 0x116467780690e79)))) (q (q (q (w 0x3ac0b588f51422 0x15e42d28ebf0eb6 0x21c40f488969423 0x7a444d494d929a) (w 0x297481c4a7590ea 0x2e04478850094bb 0x20b43b48a171502 0x4b42bc882f104a)) (q (w 0x2edc14580aa91e3 0x23c437280ab9212 0x233c3f28889025a 0x265448189df0dce) (w 0x2222145c579125a 0x38e407088cf17ca 0xa2c4b18a990fda 0x335445789030cee))) (q (q (w 0x1f960e98eec8517 0x25ec36389490516 0x10a2145ce470d86 0x173c175849509ce) (w 0x4cc38783731632 0x4ce2bc8eab077a 0x33bc55b83a70629 0x222218acd0305d7)) (q (w 0x139e0fa84958a42 0x286450b8a330265 0x1b941448b328267 0xef45708133104a) (w 0x1d6c18a41338af2 0x1eec54085a51d7e 0x28cc67e882f105a 0x9e42da43158af2))))) (q (q (q (q (w 0xc5437285e9004a 0x37342cc45b585c2 0x19ac13c86b90296 0x17a40128d2b193e) (w 0x233c2da88250dca 0x60c290888918da 0x22bc4ca890313be 0x4cc4b1834d19aa)) (q (w 0x252433b892d09ce 0x1f4421445b58d8e 0x371c17786670092 0x17d46cc870d15a6) (w 0x122451988270dca 0x168c68787f30fee 0x16d429f85570aca 0x1b0c49684e70af2))) (q (q (w 0x18b2145c28b0cee 0x3ba22dacc3711ea 0xefc52c4417882e 0xa2e1458e468c5b) (w 0x17a46cc8bed0205 0x168c3fb88270dca 0x3782081c8df0c8a 0x76443b88bf1012)) (q (w 0x2abc29f810303d2 0x248459a889d0af2 0x40e145864511be 0x2fb411487bd11c5) (w 0x1adc384865b0d4a 0x1a963228c290d66 0x1acc35b87d70589 0x2a447e8c291a92)))) (q (q (q (w 0x7b40ec8857118a 0x23ac49e88a319b6 0x74c25586c70d4a 0x155c2b285a30b3e) (w 0x2a04557853f0ad2 0x1b94412882d1466 0x782352c5790c8a 0x40c3528cd3030a)) (q (w 0x35fc2d141038516 0x1b942f48e608d4b 0x15e42d187f7104e 0x92c47e82c48fa3) (w 0x347c3de84c50152 0x227c5fe8d6d112e 0x74c0f181ef03ee 0x352435986b70fa2))) (q (q (w 0x15a42b286c71852 0x1bcc0818aaf0a7e 0x40e14586450006 0x5c608181710515) (w 0x31123e8c32f0589 0x1f5e01386690bd2 0xef44b08f650719 0x131446e47ed8766)) (q (w 0xfa40e981eb10be 0x233412b80b10fda 0x28cc3cd8bd5051e 0x209433687bb0f0e) (w 0x92c37282c5105e 0x251c3de8231049e 0x213c45687d70d8e 0x1acc35b85690aca)))))))) (q (q (q (q (q (q (q (w 0x30a46a48aaf0d56 0x23fc495817112f2 0x40e14586450206 0x2f240b280e90971) (w 0x7a45134171825a 0x22445be88468517 0x40e40968854898b 0x1e6e2bc84c502ca)) (q (w 0x33e427982db1b71 0x1fb63d08b888faf 0x7b643781ed108d 0x7b40f481f31a3d) (w 0x2a043f285a291bb 0x14fc5c486e5105a 0x40c2bc86d70fda 0x3ab43e647e5999e))) (q (q (w 0x1fb61f58dd90cfe 0x169475f8d031176 0x20b4540882f0f76 0x15e467d8a171cc6) (w 0x1b5c37288251466 0x227466a8de091fb 0x38e4437492d83de 0x29665c48cd51142)) (q (w 0x3afc05f875b0f99 0xec43bd8cc6817f 0x13ec0248afb13c2 0x2f8405f8a779632) (w 0x1c3454783e11176 0x23f431685a51a06 0x20bc3c387bb0de6 0x398c408882d1502)))) (q (q (q (w 0x15e467e8cfb142e 0x1b5c37288251466 0x28cc5478a5891fb 0x7d42bc86e5104a) (w 0x14844374a5983de 0x296447e4a998ad2 0x1f9608186d70fca 0x10e5f280e90085)) (q (w 0x247a47eca7b10f9 0x15e43738be51ad6 0x2df400e81f894b3 0x2a040b4828b1de2) (w 0x20b43d58769142e 0xdb42bc882f104a 0x38ac51a41f9825a 0x1b9427d8b5f1086))) (q (q (w 0x15e449a812d03f2 0x20b448a885083f3 0x7e447986e51812 0x148443b8a59117e) (w 0x1b1c48e8cd5113a 0x15e42db88df126a 0x33c40709038922b 0x3afc3ad8ad91a06)) (q (w 0x28cc540896b0b4a 0x209441688f10ed2 0x27cc4d08579105e 0x2ae09680aa91e3) (w 0x9f440949a18af2 0x3d1c080838514b3 0x2a9e56c834d0dba 0x265c70389a112d6))))) (q (q (q (q (w 0x17a407a8f270b66 0x335445a88f10dca 0x148444886c712a2 0x40c3f289151226) (w 0x3845f288d091e3 0x222c56182af040e 0x1c0435a8863120e 0x29e43cd49a18a42)) (q (w 0x35c46488abf0436 0x1f5c0708b2d07e6 0x14844d0811919aa 0x1bb45f0870d0766) (w 0x1c1438086b50d6e 0x2a042d18b7d0a7e 0x209441687691466 0x23c42fe86e5105e))) (q (q (w 0x15e43f28103122a 0x23c613e8e968f37 0x306441b85691ced 0x254241bc1d3194e) (w 0x1b9c36388d71012 0x244c2bc883712d6 0x15a40af8b9c906f 0x235c45a886902bf)) (q (w 0x22440ee81e903e6 0x20de0e98913106e 0x237c48e8aa91865 0x20945198b2c922b) (w 0x1b1c48a85fd0dca 0x24560e985790006 0x22fc44e815f10a1 0x21dc0ee81e903e6)))) (q (q (q (w 0x218a0afc1d311be 0x241c1d981f31586 0x74c5f0870d1116 0x15a423b890090a3) (w 0x15e4519811910a2 0x29e621c80129343 0x44c32d85e7080a 0x1f5c3848b7f0202)) (q (w 0x1aac35a86eb0caa 0x1e1442886530ca2 0x74c2bc87050e02 0x268466a8a751466) (w 0x57c2fe86e5104a 0x1f940818837122a 0x18c81745e78f36 0x92c22880290faf))) (q (q (w 0x3014303842d0462 0x2edc74e84150152 0x74c2bc84771202 0x2374604894c8053) (w 0x335453a85e70a7e 0x20944168a811342 0x24540af85fd0dca 0x1f9408186f3106e)) (q (w 0x238a0afc79b0af2 0x181c72045e79ae2 0x1c2466d897d0cb6 0x194435586eb17c2) (w 0x14fc38287010f0a 0xc53d479b8b46 0x335408c8e58906f 0x1e6c41b887d175e)))))) (q (q (q (q (q (w 0x20944168a331502 0x260c2fe85790dca 0x1f94081815f1242 0xf9e12f83e682bf) (w 0x3afc3ad8d030f99 0x20944168a331502 0x219c3728311008a 0x6fa3cdc57915ce)) (q (w 0x20de0f788b519aa 0x214618d85fd15cd 0x25ac755811b16dd 0x168c29f8701151e) (w 0x28cc50b81030af2 0x1b944168a81104a 0x40c0af883702be 0x21cc3378d86906f))) (q (q (w 0x244c38086550dd6 0x2c7452c8db491bb 0x237429f86f9013a 0x148444881191c0e) (w 0x2d44099896b0dba 0x16cc2df8c0505b6 0x335428146f9882a 0x74c0f788b50a07)) (q (w 0x17a407a8f270df2 0x1f940818935106e 0x290471a46f982be 0x3dc466a8be1113a) (w 0x19e448e88770fda 0x16943638521095a 0x1eec49889231d7e 0x20945198a17105e)))) (q (q (q (w 0x20b4540882b103a 0x20de49685790dca 0x1bac6f884391df5 0x1c0462886550d56) (w 0x177246ec5b311be 0x366448f865b0dba 0x168c21687f30a62 0x247446e853f111a)) (q (w 0xb6c5a885790d8e 0x10542d985bf180a 0x7bc2818b8a8a63 0x3d4793853103a6) (w 0x29da298c8370bd2 0x12b433c80bf1fb6 0x18b457085a5077a 0x1eec18d86f310a2))) (q (q (w 0x20b4540882f0f0e 0x285c731882b103a 0x20945198cfb19fa 0x20de2bc85fd0dca) (w 0x148443785031115 0x17f418d8bc50cba 0x7bc0fa81d30af2 0x7d40f78a99106e)) (q (w 0x57c37c8531106e 0x221a0afc1030fca 0x335463b45038a42 0x2f1c0b44531915a) (w 0x391a37cc1d3040e 0x20747ed47e582be 0x10e437289d11056 0x44c32a8ecf1102))))) (q (q (q (q (w 0x194435586eb0202 0x1e14628863b0ca6 0x1e1647f87050e02 0x202475d8a391199) (w 0xf9a404c8ff0216 0x181c2cc43e78cba 0xddc27f82570842 0x1c1c7504837825a)) (q (w 0x18ec343865b106e 0x209450b882f0f56 0x2744372882b103a 0x217a41bc12d07ce) (w 0xb1403683f70656 0x8c41258295148a 0x1bfc35b86ed0f7a 0xf9c4e885b3106e))) (q (q (w 0x4b471e88cd0df2 0x20bc3c3876911fe 0x221c3728825142e 0x592446c7851012) (w 0x2c941478f471b7e 0x3aec118824b01c2 0x23fc44689611b82 0x1b9441787870ed2)) (q (w 0x25e44a38809110e 0xfdc1d98374911b 0x4b471e88cd0df2 0x285c41787690f56) (w 0x202444386e5104a 0x3704125901e8df3 0x223418386f912c2 0x23fc3f286c7128e)))) (q (q (q (w 0x40c4eb82351256 0x57c298815f12f2 0x20dc53488868df3 0x42c75d48098636) (w 0x1c1c51b85b4911b 0x18b41f586871c6a 0x1da450b881d07d2 0x20bc412882b0f76)) (q (w 0x223444381e70dca 0x274c4c8863b1012 0x4dc0e745b58636 0x118c42f8c830162) (w 0x7ac03188cd0ade 0x2f54547843903a6 0x28cc4e883e9052a 0x209479b87bb0f0e))) (q (q (w 0x1b941de88ff105e 0x221c0f38c748873 0x253a21cc3bd0872 0x20bc79d8f650f0e) (w 0x221c63686e5119a 0x26c21c8961111a 0x8c4125824f058a 0x1acc35b86ed0f7a)) (q (w 0x213c2da86ff0d56 0x1b1c4a387850aca 0x8d447f8003031a 0x40c4eb86f90636) (w 0x14c43f2815f1256 0xcdc5da410382be 0xc5c1da415f9a9e 0x3ca21f2c3eb07ca))))))) (q (q (q (q (q (q (w 0x10e60f78ae712e6 0x1542298c4b1148d 0x297467745518f96 0x169468184591d56) (w 0x15e40f4875b1d7e 0x40c38d8cce8b6b 0x16d444846b78b36 0x1c1e03586348df3)) (q (w 0x167a37cc9f30df1 0x32823c2c4b10a9a 0x1ac29a47bd80d6 0x258c0af8b888f97) (w 0x340c4308cb502e2 0x168c3ad8b7d119e 0x25ec44481e90086 0x1be43c286c313be))) (q (q (w 0x20bc3b486f3150a 0x2a044128a33142e 0x15e436b86e5105a 0x5c65198d0282bf) (w 0x1e164168a81104a 0x11f408c847713b9 0x209436189e3115e 0x14840af86d70dca)) (q (w 0x57e2bc88110d6e 0x322235bc31913f1 0x343236bc5690222 0x28cc540862d0eb6) (w 0x20b43c283a70f76 0x1b943cd882f104a 0x16d23cdc1ef0af2 0x1ed450b8a33173e)))) (q (q (q (w 0xedc1df82eb0f62 0x1694677831915c2 0xbae0fa85790eb6 0x13ec3338635102d) (w 0x28cc31687bd0e12 0x1fcc3dd8769142e 0x7d42bc82eb0ffe 0x20a2175c79b0bea)) (q (w 0x15e42d28d030916 0x285c51989b68917 0x122e2bc848b0fe6 0x1e6e0fa82eb85d6) (w 0x7ec11886b710c1 0x252408886d706d6 0x1b9441787870d8e 0x1e6c4578c6d119e))) (q (q (w 0x265433b85211112 0x1b0c408815f13be 0x9f412487d48d6f 0x5ec1c68c9f058a) (w 0x6bc0de81bb02fa 0xdac36e834d08fe 0x4cc08886d712c6 0x15a435b80250232)) (q (w 0x31b4467879b115e 0x2044290888903ea 0x265448189df02be 0xfaa0d7c6c30cee) (w 0x1d1c0ddc3a70622 0x28cc41386e50bea 0x1ffc3f987f70f76 0x114c2bc81ef1d7e))))) (q (q (q (q (w 0xd347be83f8837b 0x233c163811b0dba 0x2f543a384fb12c6 0x17a401285f50266) (w 0x209c36386e51292 0x1fcc3fb8a171466 0x6f445784e71d7e 0x19dc2bc81af08a6)) (q (w 0x1b0c481815f1022 0x1b8c0af83df0e5a 0x37ea012c59b0206 0x1b7456c834d049e) (w 0x11dc4978119180a 0x10c48f88bf07a2 0x2a04290887703f2 0x20944168769142e))) (q (q (w 0x9437986e5105e 0x13d458d89311246 0x40c490871b126a 0x7e447940438b36) (w 0x3c9c29088770232 0x1c6c2db804301ea 0x942cd81031242 0x1b1c23e891c8087)) (q (w 0x1f5a021c043113a 0x348435184510462 0x196c21084150c32 0x16d43f78ead09f2) (w 0x1694255852110fa 0x25fc2bc87850b46 0x19dc38d864519ea 0x166c08180030de6)))) (q (q (q (w 0x1e1c3b48043004a 0x20945198a17105e 0x4ce372882d1502 0x13e427d80490f81) (w 0x150c2568cfb0eb2 0x2a142d185a50df2 0x28cc50b882f0ed2 0x1b944168a81104a)) (q (w 0x6fa0afc5790a42 0x224409684571a72 0x6be37988b50a42 0x181c1188cc908a1) (w 0xa4a0fcc415180a 0x4b431a826900d6 0x1f2429081f91116 0x19fc4f084290ef6))) (q (q (w 0x108402481af17c2 0x3ab427c84fb05de 0x33ec3c287ef192e 0x2a142d185a50956) (w 0x20bc3c380030de6 0x2a044128a33142e 0x4cc0af86e5105a 0x166c08180250086)) (q (w 0x15e475f40498af2 0x1b944168a810092 0x19146f5897c8093 0x2ac4b541338e36) (w 0x32a47038997154e 0x3c9c29085b30232 0x17d42bc81331306 0x1242f485fd030a)))))) (q (q (q (q (q (w 0x942cd81030086 0x126363894a8087 0x1a12055c57908ed 0x20cc1f880731fca) (w 0x12fc74e415f8202 0x377a014c1ed0052 0x57c62980290df6 0xd6c04d8a450c76)) (q (w 0x93c12585bf16a2 0x16cc60286070232 0x21c420a80ab1116 0x29d40f6889110ee) (w 0x74c0c681e903b2 0x46c62c40298e36 0xf4c19584fb0026 0x15a4279845509b2))) (q (q (w 0x57c08881be82bf 0x176c814881300e6 0x15a446b88691282 0x22d42bc81dd03e6) (w 0x1c6c0e988911226 0x57e20a859b0206 0x222c54d81b509f5 0x21bc43d8d390232)) (q (w 0x23c20d7c1dd0dce 0x29144508d7b06c2 0x4641258bb71eae 0x225c23b8901180a) (w 0x28cc0d7886f1136 0x1abc2f141b5942e 0x308c279843504f6 0x93c12581111066)))) (q (q (q (w 0x16cc60286070232 0x21d4438888b0bb6 0x46402441f9882a 0x208c717896484d3) (w 0x4b41a384211846 0x194c11485bb049e 0x39241b484fb09f2 0x1abc35a86bd09b6)) (q (w 0x44469c84f31d7a 0x6d405581f904d2 0x57c0d7841503a6 0x1e1c415881d0052) (w 0x166c0818025105e 0x209450b8a330a42 0x16fa0d7c0430dca 0x2ac48085b30c0e))) (q (q (w 0x10540d785690df6 0x20ac40e802902be 0x166c081882f0f0e 0x1b944128a170a42) (w 0xa62bc80250086 0x21f45d7847d17b5 0xa602185210052 0x1abc26c8a79080d)) (q (w 0x176c08884f31846 0x381c5c5824d0df6 0x7742df8b51132e 0x32a42d9811903d2) (w 0x3d42908f27082a 0x74c2cd81030e36 0x260a055c1850bd2 0x24842fe85f50266))))) (q (q (q (q (w 0x10c01485e90156 0xa6012859b0206 0x10e2b885430b45 0x191420a861911c1) (w 0x2a042d1853f0157 0x1b8c39686e5105a 0xf7c012859b0206 0x2aa099c5790052)) (q (w 0x7d40f7886f0ad2 0x40c37185210e5a 0x4cc1ef80250b36 0x3cec29641338052) (w 0x24bc0e8891f1bde 0x16fc127824b0b66 0x22fc48e84151a42 0xa443b8c6d0d8e))) (q (q (w 0x148409981850bd2 0xbaa0afc0250c8a 0x222c45889e9037a 0x10542df85b31332) (w 0x57c26785f50bd2 0x19dc29081330052 0x39220afc0250c8a 0x57c20a85bf0d66)) (q (w 0x4cc2f480250c8a 0x1afc1b082ae804b 0x1b8c012872c8267 0xa41ef859b0206) (w 0x1a9c3358182804b 0x16942d184ab0a7e 0x150c64c40298e36 0x3ab20afc5a50b46)))) (q (q (q (w 0xee47b541858cba 0x6be3e683e51c6a 0x3aa20dac71b1cf9 0x106c2ab85650d8e) (w 0xcfc0da86a1093a 0x6f6322861b0e36 0x6ba0fccdb70dc9 0x4b470e424d8a62)) (q (w 0x3bc072873c84d3 0x9ee25f900e81cb 0x35f2149c71b0f11 0x131410382eb867a) (w 0x2a0436388790526 0x1b9c412882d10e2 0x21d443e80250dca 0x1b92195c5210af2))) (q (q (w 0xcac1b0c12d1266 0xdbc67b81ec8657 0xdbe43a871b0c4e 0x21e423e82eb03d9) (w 0x9437288250d8e 0x15e443e832b03a6 0xbae2bc86390a42 0x1b944128a331ccd)) (q (w 0x1b0c44442eb85d6 0x9443c8e790657 0x1b1c29082eb10f6 0x188420a84508773) (w 0xfe63108faa87cb 0x3c4a20dc54d14f9 0x2e22214c245082a 0xf920dec025037a))))))))) (q (q (q (q (q (q (q (q (w 0x2e2404382c30842 0x16945be84ab10a6 0x6f44a884770fe6 0x12401286c7127a) (w 0x1cea0dec5210232 0xb9421c42c38a6a 0x1eec02183150f9a 0x285c5428a33105e)) (q (w 0x20b45408ebf104a 0x89a18ac48b0dca 0x1bcc4a48a3d1a16 0x196c361895111c6) (w 0xc5444f87ef1d5a 0x169425589510c4e 0x122c49d85a30a7e 0x230437980031466))) (q (q (w 0x20b45408ebf18da 0x1b944128a17150a 0x9467d86c70c66 0x1b944128a3305d6) (w 0x199a113c3b9037a 0x1fbc64b8ead077e 0x1f145208a11102a 0x89c4f4894b0916)) (q (w 0x2a142d285a31d7e 0x1da450b8a331502 0x1b944178825105a 0xee400186f3037a) (w 0x6f62bc85210232 0x239c0c187371e55 0x37d480e8eee844f 0x89c29f85570aca)))) (q (q (q (w 0xa4c5528cd50436 0x239c4ab896b08ae 0x942cd84f50de6 0x89e0de82eb0a42) (w 0x10e610a871b0e5d 0x46c09380231189 0x10e473c8cce8047 0x114e01281bd1ea6)) (q (w 0x942298e791175 0x3332113c1bd044e 0x2df442a80871eba 0x1fca229c95711ce) (w 0x9422984c588ee 0x114e11381bd05d6 0xe0c38182711f8d 0x404705811b15b6))) (q (q (w 0x2b6460582151cf2 0x940de82ad0cee 0x333a10ac5a30a7e 0x85442b808707f2) (w 0x9411385a5096a 0x13140de84531ea6 0x2b8c6664215844e 0xbac18a88a10222)) (q (w 0x20b454085a30a7e 0x1b944128a3319f6 0xee401281bd042a 0x9c473c87d4844f) (w 0x1a5434c86c3054e 0x1c0438180630e5a 0x40411e8adb02d6 0x2b645c68d7101c2))))) (q (q (q (q (w 0xf7c2cd86e3055a 0x114e372882f0ed2 0x46c2298be1044d 0x2a042d18c150a7e) (w 0x1b94412882d1466 0x6f41dc8025042a 0x89e3108b14842b 0x333210ac5790429)) (q (w 0x239c0de80251722 0x114e10a82eb12ca 0xbbc3338a411029 0xc543f78c971d5a) (w 0x8544b380030de6 0x20945198a170916 0x2a0475f85a30b4a 0x114c4ab86e5105a))) (q (q (w 0x38d2177c3b905d6 0x335433c88a11ee2 0x19dc3f6872d1482 0x20742d28ebf05de) (w 0x1eec50b8a331502 0x20bc412882d1056 0x114c4ab848b0dca 0x6f41dc859b0dc6)) (q (w 0x15e41758967042a 0x114e21c89ec85df 0x3d4c08d80231e92 0x3d4c229897c8047) (w 0x9cc7a68e9688a7 0x8541dc802308a6 0x8e0de834d004a 0x39e4229c6c313b9)))) (q (q (q (w 0x131601281bd042a 0x1f6c74b87a5199d 0x8c33b84c504e6 0x6f41a680251ea6) (w 0x3d2418a88b08047 0x28cc67d8c150236 0x2e4a18ac6e5104a 0x19dc3968c150236)) (q (w 0x2a042d1853f062a 0x1b94412882d1466 0x166c371802307be 0xbbc23e82150772) (w 0x8e2bc8025037a 0x1b947a48b871049 0x8c20083fd1332 0x8e01281bd042a))) (q (q (w 0x208c2de8a4507e1 0x15a44a085db067a 0x255c45088c310aa 0x74c175802511ce) (w 0x7cc0ee81e903ea 0x21a20dec3b90046 0x74c57488d7202e 0x3de0e980f6842b)) (q (w 0x2f342de86971a69 0x43c07f87fd00f6 0xd0407b8f390306 0x231442b89830ad2) (w 0x9410a88eb1146 0x7740f481f503a6 0x6f41dc802303e6 0x405c468407b8eb2)))))) (q (q (q (q (q (w 0x15e403d897d10c6 0x74c29080250232 0x8c0f981dd03ea 0x35ea03dc1bd0772) (w 0x2b645d788970fbe 0x7740de807b08fa 0x941dc802303d2 0x1ee37380d28047)) (q (w 0x940018b65151a 0x1c6c01185ed0bd2 0x17b42f8871b00ee 0x9401185e915ca) (w 0x34e2f881be80ef 0xc069807711f9 0x222a03bc5790046 0x1de03b85210232))) (q (q (w 0x1c6c47181e10a71 0x8c0ab80410d8e 0x3de36387a681a7 0x55c020802301a6) (w 0x68203bcbdb00ee 0x74449d40d38a42 0x12406980770d8e 0x12606981570082)) (q (w 0x125203bc4151a41 0x8c2f680250852 0x1c6c2bc807a8343 0x10a44bd89030526) (w 0x1ee01185e9004a 0x255c761845703c1 0x19dc379807b11ce 0x6f601185ed0b92)))) (q (q (q (w 0x6fe02481a103a2 0x17240df84291d85 0x6fe0248023004a 0x17fa10ac5211115) (w 0x38f443d42eb8216 0x21c401487f3142e 0x21f4149833f0af2 0x9410a82eb10ea)) (q (w 0x6fc02480230bd2 0x241c149835885df 0x1b0c03d431592fa 0xd1c580802880f7) (w 0x2594149833f0af2 0xbbc03d88e712ae 0x12401185e9004a 0x3f5c2294029837e))) (q (q (w 0xbac195407b9116 0x1ec6ee802505df 0x1ee0df8049004a 0x25943618ddd12c5) (w 0x6fc014807b1ede 0x89a014c049004a 0x1e0403dc245186a 0x2b42195c5c9037f)) (q (w 0x148443a887d1722 0x2a1a10ac32b042a 0x1b0c4f184fb0cf6 0x15e45db87f30b4a) (w 0x940118215025a 0xcae1228c04842b 0x8544cf4359837e 0x124011802506b2))))) (q (q (q (q (w 0x3dbc56842158052 0x22421dcc0230a42 0x168a200c88b0be2 0x1d7c3f98e1f168a) (w 0x10042bc812d09ae 0x89c11786b91f5a 0xee41228023082a 0xee41228c05004a)) (q (w 0xcac4cf4227804a 0xa410a8227140a 0xa601180250092 0x1264be85ed12f5) (w 0x39da10ac5870045 0x1c6c0da8b3509a6 0x17a4290887d06de 0x9410a86450046))) (q (q (w 0x2cd42698848844f 0x271a0dac71b036a 0x231442b834109a6 0x7740f98415036a) (w 0x854322822703d2 0x8c2f4802509ea 0x6f418a41b583a6 0x6d60148025036a)) (q (w 0x191443d8b3513a9 0x6d422b8ec3151a 0xa401180030de6 0x3b6443741b58cee) (w 0x11f4175887d06de 0x89e2908118837b 0x6d40128029037a 0x25ec4818292837b)))) (q (q (q (w 0x7746ee86c3119e 0x6d40de81570082 0x17920dac029004a 0x7d406941bd8a42) (w 0x222a069c1b50052 0x6f406981a11fae 0x6d40fa8023004a 0x377417741a18052)) (q (w 0x6d40fa81a101a6 0x3da069c029004a 0x3de0118025037e 0x11f445741a181a6) (w 0x46456881e90d86 0x34c01480230a42 0xd6411340298342 0x8c01281a10052))) (q (q (w 0x10e45c4402981a6 0x8c01286610092 0x1c6c0f040498052 0x2f6c33b8fa701a7) (w 0xa401280491cf2 0x60c1948b568093 0x2c742248ebc8343 0x2bcc15381530202)) (q (w 0x6d67a482730dba 0x3df40da86990e05 0xd341c2843917ce 0x28920dac6dd04e6) (w 0x14fc0d081b50296 0x28d43f984ab0b46 0x46c0f485791786 0x10e47a488a310fa))))))) (q (q (q (q (q (q (w 0x464156847d1ea6 0x8c2f484f50a42 0x12601280290092 0x3e9c2df85cd0231) (w 0x19142d98d511bba 0xa471c82148343 0x2b5c0e182fa836b 0x4040a280df1b52)) (q (w 0x3e1479d40df869a 0x88406f87d51eaa 0x1abc23e82ad1e56 0x9c46848da881bf) (w 0xe220dec2ad04d6 0x233c0de80df1e16 0x31b4361834d055a 0x19840da85e51712))) (q (q (w 0xa401180250b36 0x14b206fc04907be 0x31b44608f3b1542 0x3be42df86c710f2) (w 0x17a420a85211fce 0x191402480290046 0x9433b80df1f4e 0xa401280df1cf2)) (q (w 0x1a420dac22701bf 0x16641538f7d0d26 0x52c02e804f17ce 0x3a5c7a486dd1be6) (w 0x36a20dec273069a 0x1b740de8101053a 0x17a40da88a5055a 0x37c02483df0046)))) (q (q (q (w 0x37c0d080250052 0x8c2f480250cee 0x37e07b80498052 0x25ea07bc52115a1) (w 0x1043ed89830bee 0xa401280f702ae 0x12401187a301be 0x2b8434188d681ef)) (q (w 0x3cec5c18a3518da 0x46c1d98b8d047a 0xd347a481f51d2e 0x3dc290811915a2) (w 0x12401184f50f46 0x9401480df04e6 0x148412281188047 0x37c0118029980a))) (q (q (w 0x967238023804a 0x4840b240498a32 0x34a406fcc370e76 0x79c43383eb076e) (w 0x1b9441787690f76 0x686055802481ef 0x339c4e7823100ed 0x20bc3c3802304c2)) (q (w 0x1de372882515d6 0x18b407b80df1c69 0x6846cb81e70f7a 0x1eec3b48a8100ee) (w 0x221c372882f105a 0x24ac01384fd0a42 0x26444e989d10206 0x1b0c46740278046))))) (q (q (q (q (w 0x9e28c802680ef 0x38d206fc12d07cd 0x146449540f7986e 0x8c28141a18046) (w 0x1f6425b8294836b 0x1234406878d059e 0x1e1c7ed868b08e6 0x20ac40e8a17105e)) (q (w 0x2094519865d1d5a 0x37c4b041bd8dca 0xc7442f82071516 0x384c46681bd060e) (w 0x274c4c886f312f2 0x1b944128a170046 0x40c3718c8f0b6e 0x9407a802313ae))) (q (q (w 0x960d08027036a 0x92013c14b0719 0x14644e840258a32 0x32012c023004a) (w 0x13fa06fc4bd0992 0x251a07ac12b084a 0x146401186c700f6 0x27e2012c0250092)) (q (w 0x160c012407b863a 0x391441241a18046 0x6f66318654836b 0x9a0dfc6c30fa9) (w 0x6d4372402784fa 0x9cc36e8f2e836b 0x1b9418d8ac48387 0x3b3c21a8c30842b)))) (q (q (q (w 0x136c26c840700a6 0x3a0c75040538d5e 0x19144eb8979106e 0x74c0f386e5104a) (w 0x1b744568961144e 0xabc09980e10222 0x1e1c03d885f00a6 0x1bdc372882f0ed2)) (q (w 0x8d44eb88870df6 0x8a401181031256 0x19145a880290462 0x16cc30384150b7e) (w 0x9460281a1049e 0x8e28c85210092 0xa6389871b1309 0x4ac03384251425))) (q (q (w 0x14e5db896c8093 0x312a081c73d02bd 0x19a461041338226 0x88628989c48343) (w 0x27dc36285091369 0x3b2a113c9c50442 0xacc22d84c90cea 0x276c28c89bc846b)) (q (w 0xa4e36789c084c3 0xa762a986eb0e01 0xab64ba802312ed 0x2512167cc6d1359) (w 0x39143d842eb8d8e 0x7c40ed884a85df 0xc5602f838c85f7 0xcae4a180031289)))))) (q (q (q (q (q (w 0xd0601180030fe1 0x54005801111f6 0xdbe29289ba86b3 0x3c0c64343b98006) (w 0x2674011895287cf 0x14645b644019286 0x1c742cd83e70802 0x100436383b887cf)) (q (w 0x3d1c1fa43b98b36 0xee2212cb8d0496 0xf9c21283b98a32 0x146c48b43e78e3a) (w 0x2002212c8f70046 0x1002214c83f04ae 0x32345a944538da2 0x31941a684391816))) (q (q (w 0x1c7456c89f501a2 0x146421283e70426 0x14642cd89b108a6 0x39e4363840088a7) (w 0x1c742cd8fff1376 0x1ea200c4530a32 0x1d944d985f30f06 0x1a7c0b08a611372)) (q (w 0x38406882310496 0xee456c89f5171a 0x114c200892700da 0x220c464885b024e) (w 0x82c10c82130a32 0x1c7421283e703a6 0x34460b881e82c3 0xe141c186ab0dbe)))) (q (q (q (w 0xfcc5f683490e6e 0xd3438e824b1e8e 0x2dcc56c8b8d006a 0x3d4c63282199ea6) (w 0x14444dd43b982c2 0xee44d683e79822 0x141c4e5440182c2 0x141c28d82eb084b)) (q (w 0xee60b083b90802 0x10942838e7905d5 0xbae28d83b902c2 0x270428d86c31395) (w 0xbae28382eb02c2 0x302c4fa814916a5 0x3f441f38401869a 0xbac4d688f70dbe))) (q (q (w 0x58638e81610772 0x269a175c6df0801 0x1b143f143b98d8a 0x139438e8fd105d6) (w 0x245a175c51102c2 0xbac7a988e30d8e 0x3ffc14942eb8a22 0x272a1f3c0030e3a)) (q (w 0xc1f384018d8a 0xa4a175c2eb02c2 0x58400182eb0432 0x143c0b080030e62) (w 0x8662fe89b882c3 0x3a320b0c52702c1 0x254a175cd2d0006 0x141c74643e78d8a))))) (q (q (q (q (w 0x1b146084425899a 0x15f432f870e88a7 0x3c478c816a88af 0x1fd453987ff0ed2) (w 0x5a400e8164891b 0x134c19d80c8803b 0x12de3968704892b 0x1b542d986050bb9)) (q (w 0x135e3768e6c898b 0x139e1278c3915e1 0x1f52171c2e306e5 0x1b143f844fd8da2) (w 0x257c001895c8a07 0x159636282ac8a73 0x161e3b8880f0c85 0xd6c1d5810706c9))) (q (q (w 0x17363908c0e8b6b 0x170a2f2c6e314a9 0x3440a945f78c0a 0x17fe0228adc82a7) (w 0x26ba321c6131779 0x178a330c0030046 0xcaa333c22b045e 0x400a334c9450046)) (q (w 0x1b243ea4675867e 0x3fc4041834a8cf3 0x8a400882b50542 0x229a041c2bb0456) (w 0x14ec1ed467b8da2 0x208c36c8d8f188e 0xaec008800b002a 0x35c433d42c18582)))) (q (q (q (w 0x14ee00a800b0022 0x170432286cd1235 0x8a429d89030c2e 0x245c6b888a7045e) (w 0x14ee00a800b0022 0x1724041861f09f9 0x35c445382c106da 0x540058011122e)) (q (w 0xd143e940838a76 0x1ff416083bd0106 0x244c00a800b0022 0x20e43a89170a76) (w 0x8bc11586110ef9 0x20c48386d50576 0x379a041c9170a76 0x1b1447b422b8c8a))) (q (q (w 0xb06360891a8577 0x1fc43638e3711c5 0x2c00a8229045a 0x21d404186c50022) (w 0x8a432285c48107 0x186458a422d845e 0x245a1a2c22f0452 0x13f643a86c70a46)) (q (w 0x13f429dc6d311ed 0x8a45e944fd8bce 0xad42e08659045e 0x269a15ac22f0452) (w 0xf0c385467b8d82 0x19fe284881e8787 0x5400589a70682 0x36ac2e846918022)))))))) (q (q (q (q (q (w 0x1a4415d45d18ba6 0x4400a800b134e 0x2c00a89a70582 0x187415a42bb8022) (w 0x5433b86f30cf2 0xad615d80110016 0x2c00a8513103d 0x147c3f842c18022)) (q (w 0x4400a800b0006 0xad448d82c10576 0xc6c68b42b58576 0x7c41f542bb83ea) (w 0x7c411242c1863e 0x1a4636587f0844b 0x140a34bc3b90fe1 0x1a7e28989a70a12))) (q (q (w 0x1a8607380f10e75 0x178c2ee82fd0ce5 0x1b5e27a8cd68d6f 0x1f54373c6cf0fe1) (w 0x1f3c3e185d08def 0x1c163d58f928df3 0x1cbe1fa8ac707f5 0x1ba398c61d1671)) (q (w 0x1c9c1fb47378242 0x1b344054747948a 0x1a46348880a8eb3 0x14fc2a78d7b09e5) (w 0x12b42b88fe28f03 0x23bc39886788f0b 0x118c23486f30d82 0x102415a840308ba)))) (q (q (q (w 0x147c47747318cee 0x202c1a082eb0f37 0x11a434f8d2d0e62 0xd0615a845d08c6) (w 0x1cc676f8bf70b89 0xc3d1c6cb1405 0x1e9e63688d88f4b 0xa7a3e0c3071525)) (q (w 0x1b0444a47c384e2 0x4e40a0881e8f8b 0x1d403f881e8f93 0x1f4e039868480ff) (w 0x79c37a88351945 0x7dc5c747d78756 0x68621b81a08fb3 0xacc16982db1231))) (q (q (w 0x1f6e3908de8886f 0x156400647e38db2 0x1bbc0c347e58ace 0x10d40398450830f) (w 0x16cc2fb47ed89a6 0x18b46b1878e8bef 0x20063278ffa8fef 0x10ae219842b0019)) (q (w 0x10ce47484930df1 0x255427285130655 0x97c38283768657 0x1b8c1958a4886ef) (w 0x124e22d86568657 0x35da37cc6c112a9 0x1c160f98b81096a 0x202619586cb1491))))) (q (q (q (q (w 0x682334c6690df1 0x191c70141a18db6 0x203e18386a28df3 0x20460a786df0a09) (w 0x380a40ac1f90b4d 0xf0438748178c92 0x1c6c5f648298b02 0x16040ee85a4906b)) (q (w 0x181c17e85e2906f 0x19cc36d84310b66 0x331421942fd8ce2 0x104c04a84868867) (w 0x7e60fc8bbe812b 0x682209c3431dad 0x3fc27941a18c06 0x386a243c41509b6))) (q (q (w 0x2d5472946718a8e 0xef449f484b8b02 0xe661cc86e4909f 0x2392429c3bd1165) (w 0x2f8c74348558406 0x1b044de48579d92 0x219e26587d290c7 0x7ec64883cd15e9)) (q (w 0x1b7421a8b2a90d3 0x21de3628a0290eb 0x3bcc16284e1162d 0x246c32c8d671a56) (w 0x35c56c44e18dba 0xd3436e86bf01af 0xe5c57c8ad890f3 0xe3243cc2c510f2)))) (q (q (q (w 0x1bc418086bf01b6 0x21e415e827910e6 0x1b7448d84e108be 0x21d4703880b069a) (w 0x36e59b86070b66 0x9e443983010719 0x34462a43018dba 0x35c35f839715b2)) (q (w 0x35e1a685b30dba 0x5413c8b370589 0xd34821427981ae 0xda21cbc6dd04f2) (w 0x313416244e18496 0x9e42ef839709c2 0x16cc36e801501ae 0x16cc43a40d7869a))) (q (q (w 0x1fc4001881e84f3 0x244a13cc0d704f2 0x8ae11482b50456 0x236a1cbc6c11399) (w 0x381c13c44e198da 0x2fc448742798b66 0xd342d986dd04fa 0x381c13c80d70d22)) (q (w 0xd1448942798b66 0x2bc42014345856a 0x101412788738b86 0x16cc2ef85dd04fa) (w 0x1b7413c834501ae 0x80b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16979255381),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(14,1261025489527685125),(17,139102516093015),(18,1139537163857109079),(19,74357461157846294518292615),(20,1157564208629350464),(23,66800826099900788803485832),(25,108313439240333),(29,59243416400319521383055493),(32,9335092931777203462169),(33,12986944727088997072925),(34,1819512527936544812),(35,103374078517964623246032903),(36,31133308234798268361678855),(41,124830741279992131615383577),(48,693316547372087957579322564630),(55,19948751844240868136501252),(56,59848063818106017361830023),(59,125354929758238),(61,89464680084040120937947153),(63,7895967656007152246870),(65,12886237208),(74,8707854109071897763973),(76,547233879010451197975512285317),(78,12986944727638753157145),(85,1139543212245614805),(90,1031424932129742981),(95,3925366735148544090212223573428903350471229469),(102,4169401060404111065105),(105,1139543212245393570),(106,41543364900656515875497789603230171316),(107,8560329707621518319763),(108,9187550532977523703905),(109,76171071432869996620324988),(110,7637672709877039988872),(111,132505782591621),(114,15089733919008555704326),(118,77379554490089513994674333),(122,12618036868861837647879),(123,2150098845719558013830939430526982),(124,10330559509787811454981),(129,479136350120297425260026517543042636890116),(131,689132662241525788),(140,1139537711398584407),(142,983009019136208714960300400665),(145,616563055420211393316076634262),(151,1139543212245655728),(153,1031441424804364421),(154,212945636025492529259076435972),(159,983009018435182895615164186628),(163,9150553421901131186296),(169,7895918115861831000198),(172,122113314174702019414401056),(175,8276094662233603991441753449431069),(176,139103321989303),(179,8782540869556344792471200375939080),(182,711652309847171096),(183,3837386676580274069545),(184,1860180166660710432),(193,9445872508950931685538),(194,1720437186975457367),(195,986392784549593247),(196,4169428084752130695193),(197,4462669912998029629435390536597644),(199,2398355975300804935697),(200,4169428083101386858537),(201,11806335077677747380245),(206,240186059803931909357631078412),(208,1085494519158989007),(209,62870636581021727692275848),(211,1035950524204638342),(215,435580207154399965940830382033066233430045),(218,4464580488032076357657),(221,11806208965891655467037),(222,9445872497402972512418),(223,1026900988382969977),(224,557121078272726585324201902213),(225,1040435979809628329),(226,2251609936497483573855380341899308),(229,4503148070054836992469201363058833),(232,3800466176181140906009),(240,9445872508951535820962),(246,5756068777312087449624),(252,36573843403010710727557149),(256,10330469431197724491796),(266,36574175475913289959284768),(268,8855391985029087920169),(272,16710983766),(273,20871757886),(274,10330469437794794242065),(275,876630),(277,139103724937379),(278,1139543212245418147),(282,8892375605099149762725),(284,10330568516987066195975),(285,10773348927599370608644),(294,3925366735148544090211014647609288722236047389),(296,810742502202318980),(297,1026915284316102788),(298,1026919682631049348),(301,144296839149656700434263349706304727998468),(304,138546787385428),(305,6912663599),(306,10846928735012546469894),(307,9335065932172423872669),(308,84628017354219986402648089),(316,70126220964852522586398901),(317,7637744768021773295752),(319,819750800968704134),(320,117110136520857),(321,1035923583082487942),(322,1035927981531652230),(325,84628386433217747979804692),(329,125358687567957),(331,4058720593213074628633),(332,990909030104408212),(333,34155954726160522683949092),(334,140754468741339),(342,9335016377178527531072),(343,1031445275242807444),(344,307041168638452088749129302044),(346,1335409),(348,8215069155850231684807248299835396),(349,2292169806059659504054935750869000),(351,4169428084751660736537),(352,11806425149670160539665),(353,8215069155850157857294708054753286),(354,102266259734690),(357,500916249433740747871160036878566971506754),(359,7896161272852541333529),(369,1396149973036703791),(370,210013029539887),(373,9335034403677772824780),(374,9961593115210722435078),(375,1445703313504264217),(378,391848904930615321),(381,711647910324084761),(382,1080995317578129614),(384,70126220964835477874401430),(385,19647332181198187853430801),(386,1540284404713578521),(390,33248928320056223494045713),(394,74356280566225577106915463),(400,1265564827443978265),(405,136901278269492),(412,1085473625552068770),(416,80273342496881),(418,15369674915),(419,819741999438700567),(428,139102583545977),(430,29319919527907518755242016),(432,4464580493531110891545),(439,123709286187092),(440,19647332212727234408218646),(443,4169428083100715655190),(445,3210048754887929675798),(446,7121235940555177058457),(448,130857387729111),(449,104465886920854),(453,2892057),(456,210013029638203),(459,138552827387990),(460,544992733879001110),(471,1121520012474613784),(472,307041168527758110209454997532),(474,14905446628856175190060),(476,1116972980930379861),(477,29319919527907518419558425),(481,210014103363639),(482,210013029621791),(492,3579060199205053530137),(494,105015575683230),(497,2029313002487754702868),(498,8449568166842102784136),(499,136351522136116),(502,42705668583690570088764369582725144712),(508,1139536611954204808),(510,1491011),(511,32040223973969267557703684),(512,136353803845717),(513,887298196832829572),(514,71939646596778059493728437),(515,950348591616016516),(516,124804368744580),(518,633901772974109453457707761823),(519,29319919473846178935914504),(521,9445818439365110767761),(523,990909030104211589),(525,29319919505396118359113757),(526,188022595969046),(527,1026937276964839556),(530,68010121102127861117100116),(531,1468220762757849094),(532,1724970473886646375),(533,981902929958592674),(537,3992312526887182991684512591041003833197608992),(539,9445818460808271995045),(540,76473450290564168848580770),(542,77380144826425120776323206),(553,14228553849),(554,66497340275412816878534801),(555,1720437186572705854),(556,15053020595190753755202),(558,923326993851793540),(560,210014103412795),(561,932334193106534532),(563,4169428067158266970160),(564,986377388634980484),(565,810742502202318997),(566,65894242622850078675615876),(571,227056735281246),(573,4462655047742924050852074226761812),(574,139102516584605),(575,125355601207437),(577,1117010363385913439),(579,1031445275242373267),(581,53332153065504),(582,13023815693936053395461),(584,12986944727638752878617),(585,1080994217999327404),(586,8892109854234201129096),(588,4464580457792821952520),(589,3578961114513679761428),(599,12986944728737727643665),(603,76473708756679523212951744),(604,168797668150216573936684183442075429158916),(605,113949818828313847023517751),(610,1121527164602982598),(611,3468379733113528590358),(615,702645111263600673),(619,9334908288042517389459),(622,1139531116677685405),(623,76472859994752709825937568),(624,9297870650066298478617),(625,1130507972356915350),(627,8560320691626036068485),(629,138555109965948),(632,9335174030108284944436),(635,508963386433019926),(638,1335320),(640,12618009843414642122777),(641,954843394345042041),(662,124807321936022),(664,12987016787980898795549),(665,1010193228122421061514877747227),(666,10330415389651463372805),(668,1139528367697477686),(669,14228414517),(680,2515281262251981731506388558430236),(690,1139528366354800704),(697,14610298741271156064322),(698,12986944727088862855199),(703,12986944721041146249247),(705,1139537711398125655),(706,1540281106178498585),(707,307042076882518952194490089516),(712,9150589481488032718968),(715,123160269340830),(716,1071984270166769830),(725,77681785800844994575253646),(726,51083240913905368058355783),(730,54710461067571678857928765),(734,6383334645262242160775),(741,12618072903707244871767),(742,9187564022332707324064),(744,108210888628098510292172878),(748,227052842434582),(749,8117526747124434444435),(752,1031423831812808851),(754,16710795288),(755,1335348),(763,1121523316177797284),(767,1000288801113759782149544050720),(768,103372345096056920938913879),(772,14094429451891157688385),(790,1441187618040913952),(792,720660063086346375),(793,207265525981278),(794,15089828501747556081668),(795,959367336615452819),(796,4464580491881843449881),(798,210013633912911),(801,9187518980837935972488),(810,9445872497402972569762),(811,1080994217999302828),(812,1135039063399170220),(816,1139533859148005463),(819,1108013067185733795),(820,117659824758836),(824,4612122915425703157785),(825,131957436039342),(826,1085495066498506915),(828,1026900988382969981),(829,1116972980930379901),(831,959346993972412502),(832,106389641581193717604556832),(834,62870046294216368882516103),(840,1135023664128901252),(843,1117009265619419268),(847,118207298977924),(848,14942245541958624911366),(850,860240861450698784),(859,74357793388417197140459718),(875,1867991),(883,954843394345042021),(888,138555311210682),(891,1026937273072009348),(892,1085494519158907076),(894,257509664014224383754369138696),(898,34155733495824480477560849),(899,123615875086324775648419849),(904,132506654990502),(919,1153027619962527904),(920,567044850418962585529831628948),(921,1769950938648330244),(922,1787965337157812228),(923,1764733055693061634021262897496068),(924,1751958533056086060),(925,1823994134176776196),(926,1842008532686258180),(927,636377351706831180216216756393),(928,2793793),(929,28412966733120985450618902),(930,31435871731111196889522201),(931,41875712499085481434851953057690026143),(932,3547445),(933,62870636653085369849487502),(934,106690655276233193636855816),(936,12987016787982039621649),(938,3481873),(939,3547409),(940,1134987379439861813),(941,1585320401255530525),(942,16644866260),(945,29319919505384022590332953),(947,3514649),(948,3547417),(950,12987070831177568067609),(951,3350811),(952,1842030525603495980),(953,28412044404924499362005014),(954,3547423),(956,18135842811238431282331656),(958,74357793388417197140197542),(959,84628386433217748785111057),(960,527425932573040667241065750621),(961,3481897),(962,153825244086837302079562842845804893495300),(963,3547433),(964,633901773564405263816883191967),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,188029843783767),(970,1139547609955565655),(971,11252991316006586122306),(973,981901830581223544),(976,9445872501804106162344),(977,138555109081173),(978,136347495620693),(979,9150296695277598810137),(981,3547447),(982,100617461932185),(983,12986944728737794744349),(989,3547457),(990,10330361346456203501573),(991,436896996771946521),(992,797184967162724383),(993,6752301057431852613767),(994,138548666638360),(995,3318087),(996,7896030706402270937174),(997,10330415394599735599109),(998,14942340130748496445506),(999,14610298737421724516418),(1000,8892168410377017901201),(1001,7674566198024459092103),(1002,1026900988382969956),(1003,309519165960660268822827343897),(1004,11806353092076122742801),(1005,1121531563320582337),(1006,34155954870289456265691158),(1007,869295344739147911),(1008,136899667329052),(1009,1121528813735911607),(1010,995412629462950021),(1011,127004935749767),(1012,106389641590200916993515552),(1014,8892375605648301367431),(1015,20605184100368234344513846969725632540),(1016,954843394345042004),(1019,435579043897374346502137561992874783219744),(1021,125356539822133),(1022,864771401797632064),(1024,9445818460806594298029),(1025,3449191),(1026,3481959),(1027,633898146418124141091108487301),(1028,136901278236724),(1029,1134987379439861884),(1030,307042076661112988414421516332),(1031,8892402629997261094961),(1032,8191322758108935544991),(1033,1080944183911415920),(1034,4464580493531446640672),(1035,1085494519158833325),(1037,9150598493085333971064),(1038,3481969),(1039,963850593599782998),(1041,819735405523927094),(1043,3449209),(1044,1720435537305149471),(1048,1035908187637710950),(1049,684627416702812184),(1050,9335137994714264248482),(1051,1585320400517324825),(1052,125357210992693),(1053,1121524414547886164),(1056,136354743648309),(1061,436899745752399903),(1062,8560104498502420471974),(1063,36573843402994766131421209),(1064,4464621008333759127584),(1065,11806353092075787198481),(1066,7121204408210355830932),(1067,34155954888307702462160927),(1068,633901773933556344464017268898),(1073,138552693170260),(1074,139104060465372),(1075,7563885733582201782407),(1076,477898356109135971996419629198),(1081,574473397570477063281619124358),(1082,1044962122311065735),(1083,138555109113941),(1087,548888),(1088,1008886589873487968),(1095,63475357754257671850197139),(1100,636375536251859229494211821730),(1113,11806353092076256960529),(1118,711649014467035166),(1123,7822108621017824526366),(1129,633898146602645627224366383278),(1130,227055661408278),(1136,9335115478367811109060),(1140,12987016787981436035104),(1142,1130524467044843668),(1143,1117012568181407864),(1144,1040435979809603719),(1146,3468379716618840866835),(1148,1441187618913255455),(1154,188026622558295),(1156,423386197419933718),(1157,131957435982001),(1158,4706083592785844875714312574918788),(1159,8560329705973257527462),(1160,13909281931324230737945),(1170,8560329705973257527465),(1184,8117526747124300128389),(1196,11806353092076257116189),(1197,125359358738485),(1204,4169464099250867585028),(1208,197369921331294),(1216,1012738319093439244299231444996),(1221,125358553636948),(1223,15302557817),(1225,111225344864159680141066285),(1227,9335097462319832539309),(1229,815235655193903188),(1233,1000289707808124493122297569312),(1235,1116972980930379896),(1237,138553766936697),(1269,9445602261083559813265),(1278,98967322140813),(1283,99517413433477),(1284,1107989974220185750),(1285,99517144998021),(1286,210013029589023),(1287,16913301625),(1289,28412966809682178847457288),(1290,12618009843414641926169),(1291,3383639),(1292,3383607),(1293,1121523316177625223),(1294,2287643980713353723924),(1295,3136194219649335025689),(1296,210013230915615),(1297,3416445),(1299,10330568524683647590420),(1300,210014305050686),(1301,28412966809682178847457300),(1302,3468379716618840883220),(1303,23019110462),(1304,1000352269719158940293994381341),(1305,3383679),(1306,436896997979717654),(1308,5838921759),(1309,194071185047614),(1311,8744711522236567945300),(1313,1139547611097506012),(1314,869299742987010207),(1317,105561170018368),(1318,136349710483540),(1319,10268639316),(1320,136899398893592),(1321,1139547610493542593),(1322,8053751832),(1323,1139543212245655709),(1325,9076761960700511019160),(1327,136903425523796),(1329,4169428084752600662048),(1330,27717525598),(1331,3468280653921994932253),(1332,10268442708),(1333,1855536379099480096),(1334,111225640025578959729721392),(1335,57181517570127),(1336,4169432591650762768422),(1337,3416405),(1343,9076843046387410722982),(1344,3514721),(1345,29319845686888028388589600),(1347,23019241566),(1348,29319919473864323226796049),(1352,72845455256526777146785932),(1353,391848904930623519),(1354,495431697299800096),(1355,76169447826614099730939934),(1358,16577372308),(1359,869296994543542434),(1361,1441187618577842208),(1362,1153054008711389344),(1365,508965588745044016),(1366,9150274193224595308596),(1367,1153060609002873052),(1368,140754468831411),(1370,8855126288044705611828),(1372,12147990675),(1373,14295670931),(1374,968383332164452484),(1376,29319661219429147002175496),(1379,105015844151461),(1380,3416373),(1381,136353737015392),(1382,1153060609002676381),(1383,10268639318),(1385,436899747228860448),(1386,8781695141206178586793),(1388,12282405012),(1389,76473819180408546650243222),(1390,4058707070319363227680),(1392,423374103261872160),(1397,3383655),(1398,1139543212849668321),(1399,116010759012502),(1401,127005405552775),(1403,279807698175895012607363776544),(1406,4169428067158266871840),(1407,227055460081686),(1409,3579091736498750619670),(1410,1085473624411127944),(1412,11806353092076122857501),(1413,93695846661227923003334678),(1414,1585320401323089952),(1415,136353669611573),(1416,2629929),(1417,125358553669716),(1418,1044961022799683748),(1423,68009715161141307633746065),(1424,711652310518341665),(1425,11363487112520337170452),(1427,3449175),(1428,188573828309086),(1429,74357498236005667501957255),(1431,227055460081734),(1432,29319661219429147404869652),(1433,51681207705638),(1435,125906363785389),(1436,76171182117838041390874820),(1437,76171182140357687318487176),(1438,8560320698775009403044),(1439,495449289687171103),(1441,279807093712985176152765308945),(1443,1153054008711422112),(1445,138548666343448),(1446,125354526810136),(1447,968373436358566035),(1448,1139538264443338957),(1449,9076667379610442629270),(1450,23690199102),(1452,1585388571379556384),(1453,77380587539282838315892845),(1454,29319919527907518889558048),(1455,3514711),(1456,10920940892388331790341),(1457,1544788004811014176),(1460,1139534413736312985),(1461,9297861642867715055701),(1462,125358553333813),(1464,75262384554053699334561942),(1466,117661971955765),(1467,8117553768722198667412),(1468,1153027619291390109),(1469,116560447381558),(1472,10330613552982870114321),(1473,117658348167263),(1474,9076816018191838306482),(1478,12282405028),(1480,76473081517817778801025186),(1482,7748727293939270622022410609287230),(1483,138553766936661),(1485,12282404997),(1486,9445872502353861918882),(1487,3449113),(1488,139104933036273),(1489,1139547611433074881),(1490,8707655931444088512657),(1492,29319845686869884097691656),(1493,9335097462319832473764),(1494,93695551328666361425813529),(1495,864776896871931929),(1496,3579051193653321211926),(1497,138550545711189),(1499,1860039978256883737),(1500,257506036793998641153001570312),(1504,11363487112520941248532),(1508,10330424401798990340103),(1509,869299193499607185),(1511,19647258394216945212899348),(1512,9335065932723455115348),(1514,210012559908895),(1515,9187334333253817720985),(1518,1153060604975915181),(1519,1116968032187777040),(1520,210014305050718),(1522,3579060181061500870676),(1523,105565935476894),(1525,963857191877664901),(1527,125356876406952),(1529,9150409318807683252344),(1530,131957435981998),(1532,33551491928950896100589612),(1533,9150242661430939549736),(1535,74357424264358147300638888),(1536,991299),(1537,13577312604388730921008),(1538,127008962683044),(1540,1153027618351866001),(1542,16845807764),(1545,4464580488032411901977),(1548,9445602261083559821457),(1549,9224227823600260079773),(1551,12147826821),(1553,544746211905130189792035971220),(1554,138552693194873),(1555,16913170553),(1556,1153060609606951141),(1557,210013029621815),(1558,1080990368634101844),(1559,123314344747336099095494722),(1561,77380587377131808972079252),(1562,15235195044),(1563,14942159953224739758086),(1564,124806717800596),(1565,1067447680156934276),(1566,136353669947512),(1567,59847953106111429574983815),(1568,8560158547195238596744),(1569,1040432131183132807),(1571,135252212474006),(1572,614081130122138649675026276472),(1573,1031423832416747653),(1574,1108016912255041711),(1575,1107986125795221654),(1578,1040435979809628310),(1579,1080943079768596521),(1581,8117310574342186369157),(1582,47833118138390),(1583,8855301943827497287845),(1584,9150233644881339097129),(1586,76472970819338938034225314),(1587,8781650092015765151889),(1588,8855391997672062066729),(1589,6494006103054195196039),(1590,47833118138393),(1591,954848893111279751),(1592,1121500773102297223),(1596,210012559884319),(1597,1121500773102297238),(1598,140754200363191),(1599,99517748977817),(1600,532369531816794499237045960839),(1602,12148162693),(1605,3579051193653321211912),(1606,9445872512250809188533),(1608,869296994543485073),(1609,1441187618913247257),(1610,4169432591648816554025),(1611,210013231210558),(1612,123314603042287727034376258),(1613,64079746868077093224218708),(1614,139104060407987),(1617,11806425149670160670752),(1618,136354744402004),(1619,9445872497404247556256),(1622,1116972981668618360),(1623,1121523313090568342),(1624,436900847075967008),(1625,9150454357554480742416),(1627,436899197338763296),(1628,1396149973036507155),(1629,9076667379610442522774),(1630,968380035039142047),(1633,1026918033095172228),(1634,1585320401255964704),(1640,210014103412791),(1642,1153060607123431581),(1643,1867862),(1646,136353871233108),(1647,2398355985748178763798),(1648,7674638256169058181253),(1649,53199119357155448965939336),(1650,68010121088617062100770900),(1651,89464348038143194538647559),(1652,869283249304879120),(1653,170427993546777),(1654,136354743689336),(1655,277330608654923736974124138512),(1657,9298127387684947132540),(1659,76473450466210050599018641),(1660,9445872497403442266260),(1663,77380587593332631719485585),(1664,633901773896608793326840447135),(1666,207993875794555024665588318212),(1667,108312969494662),(1670,63472786966907651102848931733105393708),(1672,968378385771700374),(1673,76170185763930494244798588),(1674,4464580457792821968916),(1675,257506036793989633953746812936),(1676,74356870862035935812698271),(1677,3579060181061098192916),(1678,14610330271413866733609),(1680,1139543212245418148),(1681,125356540076086),(1682,9334908288042517389469),(1683,1589788262325731336),(1684,14905446628855839596585),(1685,8892375605650314944687),(1686,981902380337037398),(1687,1121496924677128255),(1689,9335169515514481582200),(1690,9335115471767049961634),(1691,136901412159542),(1692,117110270763165),(1693,9445818439365110784145),(1695,626470506219255790949660500104),(1696,136353737015382),(1697,1117025213370474616),(1698,170980568129567),(1699,76473450434699699634307231),(1700,1153060609002873019),(1701,1153058409979240617),(1702,1134993975838253151),(1703,1026921332502528168),(1705,6235476935654773530676),(1706,633899657538392573542959300776),(1707,77380587633869974691758242),(1708,77380587570810235804811420),(1710,227053513662486),(1713,14942340134597927993410),(1714,207262103035942),(1715,1108018014988288207),(1716,1139547610426122409),(1719,12987070831177568526368),(1720,1482915),(1721,1139547611433148585),(1722,436899747228549142),(1724,29319919473846178935898120),(1725,959366236432547868),(1728,9445687834968802443280),(1729,125354929463326),(1730,10330568524683177787400),(1732,7859209291242790887558),(1733,138552693194853),(1734,609136625549358428175966994566),(1736,1540282755445891091),(1737,1004363196553461792),(1738,138554572144741),(1740,495449291633688608),(1741,72845455265533977341075596),(1742,117110136520861),(1743,136903559782486),(1744,1445715960505622566),(1746,436899745550827551),(1747,7895918079571503816727),(1748,99517480640660),(1750,1612345848116158543),(1752,7674638256168252850309),(1753,138555311210687),(1758,11363433064927097757716),(1761,76472859994752709356159124),(1763,3579091739247999451158),(1765,896320791733518471),(1766,66498779337645340180627590),(1767,111225344855152483302244369),(1768,614066622385086949073238392952),(1769,14093821435703349223455),(1770,9297861653862831333392),(1771,279807698175895011507852148768),(1772,122113314206249757130063904),(1773,1139534415614607388),(1775,990912328840544404),(1777,8892375604550803300525),(1778,140754200436967),(1780,1153058410315260133),(1782,1121526065091354820),(1785,574474000446768720772995268740),(1787,1139547611433148645),(1788,1860034478551121945),(1790,1121527164602982497),(1791,4706091014078297540169694620868744),(1792,140754200355045),(1793,1085497268072390852),(1794,7121298998646541639825),(1795,1044961022799421573),(1796,1035925232349929606),(1798,495453140528119846),(1799,1441187618107940889),(1800,1031423832416821381),(1802,1540278906014588953),(1803,9224480049372071608498),(1804,1139543212245655772),(1807,10330613566177009647636),(1808,4058720597062372016160),(1809,12544222866020157857817),(1811,7932955736241568268438),(1814,1040432131183288470),(1816,3579082729296207519766),(1817,3579082729297818148893),(1818,14905446628856040898589),(1821,139104932995303),(1822,188022327271455),(1823,14905446626656480772125),(1825,68009715161149554038136982),(1828,1139548160517644445),(1829,1697904892972556313),(1830,47832447107103),(1832,11843246591219194896409),(1835,1080994217999245484),(1837,74357129229057803179778183),(1838,9335137996365948010660),(1841,188022998622275),(1842,10330568524683647590408),(1843,1720428389808480311),(1844,1720437186975506519),(1845,1031424932129874068),(1847,12987016787982039588881),(1848,1040424433796546693),(1849,138553498476640),(1850,140754468700371),(1851,711654512695975969),(1852,125906363785385),(1853,9482747966750479745108),(1855,981897982155816976),(1856,9335097463419545493673),(1858,1396163717603188761),(1859,1612350795918647366),(1861,111225344864159681416273961),(1862,981901280825409620),(1864,131957436039345),(1865,125906632220841),(1867,1040435979809603750),(1868,1139547611500257509),(1870,981897982155882520),(1871,981889732597473426),(1873,10330568523584068886553),(1874,792726454291046533),(1875,720660063086346385),(1877,188022998622230),(1878,210014103625815),(1879,68010268423848631332905102),(1883,855784545655709831),(1884,176477455261727),(1886,1022438075987951764),(1887,1585320401457225760),(1893,8892402627796626940069),(1894,4169428086951623770150),(1896,262470492037476332790507159556),(1901,1044931881915957381),(1904,3468379716619243560980),(1907,119687567288493311217205314),(1908,8117526774614708363397),(1909,124807321968794),(1913,1135026966690889852),(1914,8892362075606959333524),(1915,12148039828),(1920,761166618121920597),(1923,14905446628856040955950),(1924,1040455771018887337),(1927,16577372324),(1928,5756032705080064180249),(1933,140754200338615),(1937,74357424264358147099312296),(1938,1040445326530781329),(1940,11806353092076257017881),(1941,132502493905041),(1942,1040457421158785193),(1944,1085469776657326242),(1945,74962182511230070920511590),(1947,1697913688730034217),(1949,860288145685758111),(1951,14610321264217631965228),(1952,8744801638765108428936),(1953,6678405983748827086872),(1955,869299743725289634),(1959,8264843959344669401113),(1960,1040435979809603753),(1962,855784545857036423),(1965,139104060399773),(1966,8449478080004202184840),(1967,6235720160275651002503),(1969,9335065917328211648672),(1970,8264965591174996852832),(1971,15089819494548301324294),(1972,210014304714799),(1974,824254950418931862),(1975,436896996973273113),(1978,9335183037310225391812),(1981,9150409306713055330424),(1982,5132071149981424160061995609325730),(1983,9150287705672744869909),(1987,1121528813467394217),(1988,7822243731756700311687),(1990,140754200354985),(1995,9150598490336890331256),(1996,8892375574860163776647),(2000,614081130122143145027645145104),(2001,9150337241971252297848),(2002,9335178533710396661980),(2003,1139536611148849264),(2004,33615920458638984961565922998374854480223581601833),(2005,9335097462316812542088),(2008,132506520756388),(2009,99516809453721),(2013,138550679609398),(2016,8449424030210194456708),(2017,138553498271829),(2018,9297974251003831173244),(2020,125359358738517),(2030,8523220015354494574742),(2031,135805055443113),(2032,257511174986999933356833144849),(2037,1112516666678870180),(2038,262470492037476332793661743148),(2039,74356280534697629862477956),(2041,9297983259302731743356),(2042,12987016787981905371153),(2043,262474421489161483201370275844),(2044,1116992773750194263),(2046,1044949475913162761),(2053,9076870067983295602854),(2063,9445602261084499443874),(2066,34156213156237184156049425),(2068,1139536613564719249),(2076,10330613552982870097937),(2078,34155733495824480477544465),(2082,1121523316176773159),(2087,391830211957825556),(2090,62870636653088118829883534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c2eec3411025 0xc045fa481390e6 0x204c13e890f00ba 0xd1406b834d0b66) (w 0x19ea180c40504f2 0x191434780db18fa 0x21d470384150b7e 0x16cc13c84050602)) (q (w 0x10ec59540db81ae 0x341c1b442798dba 0x1a7a180c403006e 0x199c18085c3049e) (w 0x9e406b834d0dba 0x36c21885b301b6 0x36e15a891281af 0x35a13cc6c11401))) (q (q (w 0x162c75740d78c0e 0x1b74013430182fe 0x101659b8f46804f 0x310a218c1db112d) (w 0x1b144dc443b8282 0x19ee36289268ccf 0x1772347c6c512e9 0x2212439c0fd021a)) (q (w 0x24a243ac8830006 0x273243cc9270006 0x1b34501488b8d9a 0x26ec00189ca911b) (w 0x205e20a88169123 0x2a8c183812f131d 0x2b34746489783ce 0x376c0ff8d471137)))) (q (q (q (w 0x232444b829d1152 0xc0118c6d05de 0x38644c541ff8e32 0x243214ec0230006) (w 0x7844038711085a 0x154c260843d0c1a 0x137c14e856117a2 0x46438c836d11ee)) (q (w 0x786011800302ae 0x82c14eca391191 0x786001802303c2 0xc0f081ff12e9) (w 0x1c7420641e18046 0x117c2ca41ff8416 0x8e439a42ef88b6 0xd441a0440d8f7a))) (q (q (w 0x10f61b5824f06ca 0x130632286190b81 0xad4489822f0452 0xdee096837a845f) (w 0x3e9a26fc17d0399 0x8b406d42b5856a 0x154e36287a4845b 0x922aec55d17a1)) (q (w 0x19d406d40258b92 0x19d60a187c88ac3 0x2c7a115c22b1721 0x80c7af47a58412) (w 0x10e66b884388f93 0x139a0dec2290379 0x1b6465d44e78226 0x135e1e684d6900f))))) (q (q (q (q (w 0x34623f6c60d0fd9 0xad442c48978dbe 0x99e2b18266856b 0x161a212c4c30849) (w 0x1aac7be44c38c5e 0x72e0fd81ca8b0f 0xc0a317c3191fc1 0x77459843038632)) (q (w 0x11ee0fd847a90b3 0x1fba44fc12d07c5 0xf1c171447188e2 0x9360f7824c85c7) (w 0x279a05fc1ef017d 0x21321e3c9f10bda 0x70c1e58f47153e 0x28020e1c56104e6))) (q (q (w 0x27c22b0c9390bfa 0x3cc4aa47ef8be2 0x1fbc500484d912a 0x2286360896e8fdf) (w 0x1be2451cf471ea1 0x162c07646f98822 0x172c38440ed8aaa 0x279c2fd89388b97)) (q (w 0x229600685dc8bf7 0x229e4d985f5124d 0x1894457c7210dd1 0x270400189b0916b) (w 0x22fe0948f669177 0x26122b1c5630361 0x181c53f48c18d1e 0xdaa462c6db0b66)))) (q (q (q (w 0x24443348cf8212 0x2346364896290cf 0x235e00180231365 0x1774439808d0ac5) (w 0x22e2108c211169e 0x249a012c8a9004a 0x236a2b1c9390046 0x37fc7a848dd900e)) (q (w 0x260048beb02aa 0x5560f8831f1545 0x325246fcbb31379 0x2cdc79d48e38be6) (w 0x46c0938a0911b6 0x2132472c8951236 0x2372426c0e115b2 0x300a46ec11b024e))) (q (q (w 0x1b443648e78be6 0x1b1428489bc91d7 0x5fc2aa853c91e7 0x3a4c54f82a08a7b) (w 0x7cc4364555848a 0x283c122895491fb 0x70c1e349018d8e 0x1c846a541c38bd2)) (q (w 0xf045eb88da9207 0x39e446f49078766 0x28042f589e70a3e 0xd4c54f8f0891bf) (w 0x12d451a490d8d76 0x224436889503e6 0x3b6c67989cd010e 0xf2c198811b1882)))))) (q (q (q (q (q (w 0x24347a888a31c5a 0x280446f89f104e6 0x14944ed85e91236 0x1ffc0b848a39206) (w 0x125246fc75f0ed2 0x228c5b8872b011e 0x21b47808a0303f6 0x1ac03489390d8a)) (q (w 0x22e42458c2f0c6a 0x246c4d489fb0a92 0x46c513896f00c6 0x166c0b2812711b6) (w 0x32c4697832a8917 0x15e424586d30aa6 0x59408d8a2712de 0x125629288768917))) (q (q (w 0x2252481c2470551 0x23ac6bc490d8a56 0x28b2475c4ab09a6 0x7d45d988e5109a) (w 0x14ac44a87e3130e 0x17cc2f78a0113ce 0x12544ed85791272 0x2eca487c8770db2)) (q (w 0x243c4f889e701ae 0x201a487c6cf12de 0x3dbc48648079fe6 0x21dc24a89db1227) (w 0x1dfc604886c922b 0x393448cc75f11b6 0x97c29588951bf2 0x261c3908e0113e2)))) (q (q (q (w 0x280436789e7122a 0x276c49c88771236 0x13ea48ac90f092a 0x14ac44a812d150e) (w 0x21dc6fe865b0af2 0x27c448ec49513b6 0x24542fc85f313ce 0x261a487c939121e)) (q (w 0x12544ed87211ede 0x24745cb491590ee 0x15e41bb491d93e2 0x276c5008377825a) (w 0x247e48e8939092a 0x39342ec8919130d 0x246c48f89151ede 0x4b412f849513b6))) (q (q (w 0x32c248ac91d1272 0x276c08288b903de 0x24660828b6b092a 0x245643b89151219) (w 0x1fcc1078e6f10d9 0x13ec2a48a171172 0xcac1a688dd1b8e 0x25bc43b81d30da6)) (q (w 0x28042bc8987122a 0xfb248ec49513b6 0x2b644398c7100e6 0x152425588b91832) (w 0x21dc48d8dc70b4a 0x276c27d8a170fe6 0x2e6c40343ed892a 0x21b41f681dd11b6))))) (q (q (q (q (w 0x13ec50b87f31cde 0x21dc195834d11ba 0x12544ed8a010af2 0x25bc4c3891d0da6) (w 0xf445eb43ed922a 0x1fcc5328c7a900f 0x76471885a30236 0x22e42a4880711b6)) (q (w 0x21dc195834d18fe 0x1b4c24a89db0af2 0x24544b783ed112a 0x1f6c5cb41d9930e) (w 0x24544b786d903b2 0x2e5a0ecc98710ee 0x24544b786d91bd2 0x122c0b543ed90ee))) (q (q (w 0x168c3ff8769109a 0x22540fa891512de 0x122e24a89db03b2 0x21b416c81fb0fa5) (w 0x63c475880b171a 0x43407e83b31e76 0x2b6463d884d0246 0xf7c48d811b11ca)) (q (w 0x76444a81f51272 0x14ac24585491172 0x24544b786d90656 0x276c43b83ed0af2) (w 0x3841b242d9892a 0x7d416c8a2d07db 0xd342bc852b112a 0x25bc24a89db0656)))) (q (q (q (w 0x1b4c0ec8877122a 0xcac06b8b9685b3 0x122e43b891512de 0x12b466287cd0bfd) (w 0x18fc0fa8af70962 0x14ac34389e7112a 0x11dc3f988190c3a 0x27ec24589f10cba)) (q (w 0xc6c48788771352 0x276c2bc89391402 0x1b4c24a82d903b2 0xf7c3958c7c8917) (w 0x21dc48a896f03b2 0x76616c84950916 0xfea079c0f31dc1 0x3d745cb42d983a6))) (q (q (w 0x246c0b180630917 0x1fac3b482d907da 0x228c4b7812d09f6 0xcfc24a89db0af2) (w 0x1ac44fd8d530e42 0x1b4c19581d9116a 0x58e43b890d10ee 0x39bc43680870915)) (q (w 0x4b427d8a170fe6 0x58c500852b112a 0x246c451896f0af2 0x21dc195849513b6) (w 0x27ec0ec86d31aa6 0x7643958f8c82c7 0xb6624a816310ee 0x31f448681d112dd))))))) (q (q (q (q (q (q (w 0x17a443b849513b6 0x27ec0ec86d31aa6 0xb644f88163130e 0xb6624a81630e56) (w 0x261c7b780891129 0x12544ed81d902c6 0x5ce0b98ad887db 0xfb44b78ad90655)) (q (w 0x1a92245c8770da6 0x34445c8a090a92 0x1e4405848b01fa 0x5cc44a81f50102) (w 0x261c1f6896f0db2 0x764195857902c6 0x12544ed88770da6 0xfb62bc8cb082e7))) (q (q (w 0xfb42a48fc51171 0x28241c483b304e2 0x1b640ec849513b6 0x21dc369832b069a) (w 0xcc10f81ac87db 0xf6c2288f2b072a 0x31c41388f9917ce 0x202c7f98fef0956)) (q (w 0x22e43f9810d0b4a 0x13ec29f8549142e 0xfb408d80d11b8e 0x5cc16c85791236) (w 0x7d4195834d0db2 0x55c4ed8163130e 0x27ec6a985e9092a 0x2b640ec88770da6)))) (q (q (q (w 0xce43b86d30656 0x2254483891915b1 0x58c4c3834d0066 0x21dc369832b0af2) (w 0x25ba019c49513b6 0x58c4c380331226 0xce24a89db10ee 0x2f464881810351)) (q (w 0x95c3888ef282e7 0x7a445c89090ab2 0x15e45db875f02d2 0x25bc4e689db025a) (w 0x35c15785090a32 0x202c12884db0202 0x205c602806300fa 0x17ec20a87ed0df2))) (q (q (w 0x24e42fa89f10ac2 0x15e45b185008303 0x14fc2ac88b903d2 0x35c6c48ddf12de) (w 0x76621084151236 0x49c4b78fdd11b5 0x15e4515811b025a 0x156445c81e901d6)) (q (w 0x25541288035055e 0x273477984d903b2 0x11442848421085a 0x1be43f6818104c2) (w 0x13946028415102e 0x27c42fd85e91236 0x24e42b084d30bea 0x26f201ac895184a))))) (q (q (q (q (w 0x14544e680330a42 0x1dfa01ac0350303 0x136470b41d98642 0xb1477983530dde) (w 0x246c36e8d2b1ace 0x98637c88170b66 0x225401a81d910d9 0x26f4130896f0a42)) (q (w 0x24e42fa89f10066 0xd62f485610bf6 0x26f401a851913b5 0x23cc4e640358066) (w 0x9842294035806a 0xd844ed41d981ae 0x26f429088950a32 0x25bc47989cd0066))) (q (q (w 0xaba0ecc03503b2 0x373423542618ab2 0x3d042df42d9855e 0xd844e643218822) (w 0x1464284889513b6 0x1cf4773815e8657 0x23e2002c0050e6a 0x1eec45943619d72)) (q (w 0x30dc08f8d14872b 0x1ef43dd8a310e76 0x79c372882f0ed2 0xc8c22b824c87db) (w 0x30dc3c9849900d2 0xb8c71a87390e76 0x28cc5408aa3192e 0x4a408f87bb0f56)))) (q (q (q (w 0x2094416839d074e 0x1b944278399105e 0x26f2171c3bd03ea 0x10b63628901162a) (w 0xe6409483ed05c5 0xd22171c36d07fa 0x1b2c019434985e6 0x594383816a8733)) (q (w 0x11ae12f8e0c87db 0x1f42245cc4d1e45 0xf0442544958676 0x1ee454081708a03) (w 0x153c54145618f62 0x20222fdc1ef0756 0x8fc73845ff8dc6 0x18fe0478a90847f))) (q (q (w 0xf9a343c11d0f9d 0x142433443e78bfe 0x17fc4a983e71286 0x364400e8ff687cf) (w 0x15ec0ee8a15024e 0x19a626d82ae8bff 0x30ea352c0811205 0x14414242dd85ba)) (q (w 0x1bbe6fc8824850b 0x61e702834f030d 0xd92383c6c51359 0xfd239cc35101f6) (w 0x1c841fa47938e2e 0x20d45f783388fa3 0x85c5b48f630fb7 0x1f6e19f87da8fdb)))))) (q (q (q (q (q (w 0x26b2403caaf0f41 0xb240e248098526 0x325c1e28ebf0b4a 0x2a0447c882905ca) (w 0x209441687bb1466 0xf040f18ae1105e 0xb966148cd6838b 0x344a1e2c3bd08d5)) (q (w 0x205e6d4846b9576 0x246c50786210aa9 0x8c50745558046 0x3f0408084089053) (w 0x20a4310842d0d4a 0x1554011832504da 0x20a40288f5c885b 0x8c48d842d102e))) (q (q (w 0x36b4677442d8aaa 0x1d6c75f880502be 0x1ac54086350b4a 0x1264416882b00da) (w 0x15e40f486e51a2a 0x26a44fd851913b6 0x24e401a8d391172 0x2b640708181112a)) (q (w 0x3214405827d13e2 0x2a5a2aacabb069a 0x413c4b788db1fe6 0x2b6464280e10aaa) (w 0x25bc69c88b9069a 0x2bda2aac181112a 0x147c50146a58cba 0x4cc66b45558aaa)))) (q (q (q (w 0x20164e6834d19e6 0x2014688840519ad 0x246c4b78555139a 0x2914125836a8aab) (w 0xd40c0832a900b 0x180c6f1432b8aaa 0x30d459e46038b66 0x20a62a489bc902f)) (q (w 0x20d601186c51361 0x2dda425c1f519bd 0x1b4c1f3484d8ab2 0xcdc52284de909f) (w 0x30044d248779922 0x22ce04680c29147 0x2b3c45ac0030731 0x4de09b85dc91bb))) (q (q (w 0x26e2213c7c7084d 0x17344e488e5916a 0x1b64289851f14b6 0x2a9449545cd8a56) (w 0x13ec3f587ab175a 0x274446681310b12 0x2a944934131937e 0x151c3d589b3175a)) (q (w 0x7745108cb1108a 0x273401989bc91d7 0x2c9c1a384fa91e7 0x23ac38688cb107e) (w 0x4c60988b8311e6 0x4c2475c7db07f5 0x1f4452283b31bca 0x4c639088eb168e))))) (q (q (q (q (w 0x230c4af867112b9 0x1f44522813112c2 0x1c8447588f3168e 0x21ec0b688848263) (w 0x1494289851f0262 0x1c845a387d1148a 0x22d44e441319ae2 0x147c4dc416d8a26)) (q (w 0x1734098816d0ce3 0x26e2098c52b07ce 0x5b6098851f0da6 0x26b44af81f3143d) (w 0xfea2e6c85d1196 0x77407947d18e42 0x2e0c26388c312ba 0xf2c1e685cd068e))) (q (q (w 0x1b3447940f38766 0xd0c07983f4898f 0x1c8428f87d10672 0x5b428f853b0a26) (w 0x1d7c3bf40f38262 0x15ca0b6c12d0bb2 0x1b4c098453b8002 0x3ce07986e314aa)) (q (w 0x21d4098c6cb11e5 0x26bc0018fc28b9b 0x144c28f89bf0fa3 0x33aa079c0f30a4a) (w 0x147c5b6487b9a8a 0x3a645d048c38da6 0x1b2c49348f99186 0x147c28984c69203)))) (q (q (q (w 0x24e247cc8f91207 0x21d41cc49079202 0x144c28f88851106 0x13d428f81308733) (w 0x1dfc5108ce8921b 0x1da442188a9124e 0x1fac5af854f048a 0x1b247558dc71362)) (q (w 0xd8c2bc812d03a6 0xe64486895d135e 0x1ba43588c7d0a4a 0x1c8428f88f30c46) (w 0x35d44d7490d89ea 0x14e4001853f025a 0x1ba4355890d0e02 0x188c28f852518fa))) (q (q (w 0x74c1f383990e42 0x14ac07988f909ea 0x26b4172813081e7 0x147c39086e90d56) (w 0x3ce07986230a26 0x4c6079851f11c9 0x4c4172c5131391 0x1b424c413181e6)) (q (w 0x14f62c5853c8733 0x162e01180031371 0x4da13cc9c904f2 0xdac12188550f92) (w 0x4c413c89fe826f 0x27fc284866684f3 0x3d7213cc2790262 0x164c40846678112)))))))) (q (q (q (q (q (q (q (w 0x5440a485dc8e43 0x204636288828f93 0x58442ac6c111e5 0x22a2472c5190a1e) (w 0x13c1c148f98d8a 0x193c469490d80a2 0xf2c7a383cf0672 0x34e41f343cb88b6)) (q (w 0x193e21c83e6879f 0x201e38d8439100d 0x2734479842d0655 0xd473c81c28657) (w 0x10b673c8a0e8387 0x10b42aa81f91379 0x70e0e1836d03d2 0x10147088cf31a21))) (q (q (w 0x22e466b891b069a 0x13d465e8d4d0386 0x70e1f386c10656 0x233a0fcc1811129) (w 0x153c45442498492 0x1b040fc442d8a8e 0x26ba0e1c1c30aab 0x70c73948d38d8a)) (q (w 0x18341e541c391ca 0x35621e5c4c91002 0x94c32683cb09da 0x321406983f3034a) (w 0x2b6447587db100e 0x179c38d8439171a 0x9e41f3834d0386 0xf2e36381c391ca)))) (q (q (q (w 0x270a21ccebf0aa1 0x19844df47db91ae 0x239641a89c09003 0x147c487c5130a71) (w 0x24564ae8fbb1227 0x1cfe2d9873f1e59 0x56248cc51f1229 0x220a0acc62d1e0e)) (q (w 0x240c1f3491b8a56 0x144c5ba491d81ae 0x35c1f3891d0232 0x246628f852b1232) (w 0x25d2263c4c707cd 0x14944ed491d8d96 0x248600189be923f 0x24942ef890b1e11))) (q (q (w 0x242e13986130daa 0x2f9c3f381450811 0x3d44139823f05a6 0x107c792423f8d76) (w 0x8fc79d834b17d6 0x116c13980db1132 0x1aec6268f510ce6 0x9566d48254847f)) (q (w 0x131a1a5ca3b0b45 0x9545f3823d1ad2 0x2bcc204814501a2 0x313411f8edb0542) (w 0x14ac36a851f04e6 0x3d442898caf18fa 0x8fe309890b0d76 0x34416982f304a9))))) (q (q (q (q (w 0x246f98643054e 0x8fc56a84350886 0x32bc48586bb1ea2 0x184c06d852b0a26) (w 0x13fa004c91904e6 0x2464468423f96c6 0xd0212ac00912de 0x348a20fc9410bb6)) (q (w 0x244c12a44c79232 0x364420640098012 0x131e2638d3684ab 0x246a091c12307cd) (w 0xc45544ff969a 0xc33846439152 0x24644f18cd71b2a 0x23461e88eb69133))) (q (q (w 0x241a461c9191185 0x2b8243cc51f10f2 0x1ac033873b008a 0x2e3416382311a2e) (w 0x2b6407088f51a9e 0x17e40fa831b0af2 0x26c44ba89b51312 0x184463e872b0006)) (q (w 0x147c404852b09fe 0x1b2c589406790f2 0x1c5c2fcc8f309ff 0x147c033861118fa) (w 0x153c3eb406787ce 0x144c46180668e57 0x149426380091232 0x1b244e740099132)))) (q (q (q (w 0x131e3ca89da80cf 0x26ba033c9bf00ce 0x19c28587959f92 0x2600485251232) (w 0x19e2ad856b1d19 0x326a285cde50011 0x17e23ebc8a9021a 0x1c4c48c85130a3e)) (q (w 0x22ba004c0090a16 0x1652285c6d50c16 0xda22cac4a50b52 0xdaa1b4c3510202) (w 0x2a222d4c3e70222 0x1b2c2f2431f863e 0x3eac2f0807e8bf3 0x184c42780030526))) (q (q (w 0x179427285f911e6 0x144c2f284e50b9a 0x17365198cd080ff 0x26ba2f0c207039d) (w 0x14a41d745e58a46 0x182c2f288868c17 0x24844d745e58d96 0x148c29485170c17)) (q (w 0x139428888749013 0x247c4048887075e 0x32141f343af8bca 0x202636589868bcb) (w 0x21f23d0c7170f41 0x62c0d8484f94a6 0x14ac308884e8317 0x14ac528852b1696)))))) (q (q (q (q (q (w 0x2ccc12b8600909f 0x399c2bc883f164e 0x22143648889077a 0x14ac42783af0012) (w 0x21e61b283e68c03 0x2d42300c5130c01 0x180444a86050b66 0x2266289887490fb)) (q (w 0x22be20a8601112a 0x286c43a84d905b1 0x119433986b70a26 0x16cc1ef80830daa) (w 0x1fc42787130c0a 0x1bec2fb83af1bfa 0x22bc6f686531c02 0x114216cc601112a))) (q (q (w 0x12743be8d8d00a2 0xb6474e866f0942 0x3804389887d115e 0x22542d986051bfa) (w 0xebc1b686d51112 0x1fe004860100fe 0x1fa16cc85310b5 0x18046c5407f8a56)) (q (w 0x226203fc51f00fe 0x147c03f83af8a56 0x12865aa87e880ff 0x369a2fbcf6f1239) (w 0x342364601825a 0x19ce0fa8d7488db 0x31c06082d50135 0x1ade00988a485ab)))) (q (q (q (w 0x1ada339c12d0ce5 0x13fc48f46b7802e 0x197e32f8e208df7 0x1fda3bec8e91da1) (w 0xf0c3878f290622 0x1d7c3b38a330f72 0x7d41de836d07fa 0xde48228e148787)) (q (w 0x211441f87ab164e 0x1fc09683bd19a2 0xc4bb470f8012 0x95c1bd47f792ea) (w 0x196c26285df0842 0x25e44df83bd0e1e 0x1fc00486d50a4a 0xdee28986050b66))) (q (q (w 0x13161bd85110f29 0x270400184ff0065 0x297c262837b0d9e 0x1b2c0b1437b8a3e) (w 0x13d428f89af0c16 0x144c4df416386f6 0x319437d416382c6 0x380428580db1f1a)) (q (w 0x146c1f3837b0e46 0x4c236416382c6 0x15c42a18dc686f7 0x64e0c9816488db) (w 0x1b541f3873f0dd1 0x3dbc4d644c58c26 0x2428f850b8a26 0x4c4525816300fe))))) (q (q (q (q (w 0x38ec17245df8dc6 0x23ca172c5df0006 0xb9436586cf8a26 0x362172c5df09ca) (w 0x1aec1a782c505ee 0x58c1b5836505a6 0xf9c172867701b6 0x137c2528dfc81b3)) (q (w 0x2844338bef1d1a 0x232442d8e05030e 0xfc406c8873116a 0x19dc06d816319d2) (w 0x3661f3851f05ca 0x17dc06c86cb1151 0x1fcc3b68e6f0a3e 0x1efc1d98611176e))) (q (q (w 0x58c17285791472 0x13fa06cc00900fe 0x1bcc06c84c50a3e 0x3e47b3813e81b3) (w 0x4fe1b683fd1792 0x26b21b2c5131251 0x1b2c262c51f0a26 0x181466b40d981b2)) (q (w 0x2a8c2e687b089bf 0xd946fe831b0cb6 0x2e8c4bb81f519ae 0xc36a84df0a26) (w 0xb9406c84e50d9e 0x177e004807f02c6 0x177c0438fab0525 0xb941de80cd10ba)))) (q (q (q (w 0x137c5d189770012 0x1b3c00186d507ce 0x58c28980d909ca 0x137e28f89bc8527) (w 0x19cc525861114a5 0x1b8c14984c509be 0x3640b1807f0012 0x1c5c70087a08527)) (q (w 0xa4c29f83e71ad2 0xc14b8a4a89bf 0xf643f987e88bbf 0x177c5258d5d03ea) (w 0x177e09680030af2 0x15f42b9813f185d 0xef418d83c315ba 0x37f44bb865b03ea))) (q (q (w 0x335c1b285450a26 0x1b8c2ef8221098a 0x1fc004836d07fa 0x137c0b182e50526) (w 0x3a442498702827f 0x8f42f185990d66 0x9d43f38af3086a 0x190c55c8a0b0bba)) (q (w 0xb9433b86d50a26 0x58c26285490a7e 0x184c28f8e810526 0x137c2ef813f07ce) (w 0x58c03f80090dc6 0x147c367400985ca 0x2606c8009027f 0x10406cc6d30989))))))) (q (q (q (q (q (q (w 0x2403f815706b6 0x156c2b586b680ff 0xf245aa883682c7 0x15cc61542218b02) (w 0x1fc48180088527 0x40e41c58ff48013 0xb960f38f1080ff 0xe2e50b8a330b95)) (q (w 0x1dc471085330695 0x1dd464981b70726 0x211418783170f76 0xf042c08dd3167e) (w 0x24020dbc1f50cba 0xc493430f8a3e 0xc3c49c83650a3e 0xc5e1258362861f))) (q (q (w 0xd961a783cd1835 0xf0e2bc81e91b31 0xf3618786c1126d 0x158a249c78107cd) (w 0x22fc22c44df8d8a 0x9c13e900a88b3 0x24a2013c6dd086a 0xc3c49b85630a12)) (q (w 0x71213ec3cd09ca 0xf3637281c58b02 0xf9a299c5cd1049 0x4141f341118222) (w 0x156e63d83e6820b 0x1bd21a8c35107cd 0x1da451187ff0d02 0x172e5e781650ec2)))) (q (q (q (w 0x26d22e6cb9b07cd 0x23222efc9fb0046 0x23dc71e858303fe 0x160e01184f51002) (w 0x114a2fbc0d3131d 0x75444186058fda 0x18120eac00311ee 0x304a302c00311ee)) (q (w 0x28cc1d9870b1616 0x20bc4128d3b0f56 0x4b40f286e510b6 0x232427a860510ea) (w 0x756001871b03aa 0x1f6c0f085271105 0x75600184f503aa 0x1c6c6ed8aaf131d))) (q (q (w 0x1bbc37241e58006 0x1e2414e460584be 0x23dc38d86c707ce 0x97c37746118006) (w 0x9a41f38789124e 0x1da447b81e503aa 0x2edc400871d105e 0x232427a86e5104a)) (q (w 0x114a0eac0031472 0x26e427b84df1ec6 0x4b4379820b03aa 0x2edc4008a391192) (w 0xc4d986e5104a 0x173c37741d589ea 0x28cc0ea87f719a2 0x13d43728c13104a))))) (q (q (q (q (w 0x3cc20eac0031366 0x200438c812f1a92 0x1fda0f2c4f503a2 0x26e447281e50c22) (w 0x7542f888a70bda 0xc47b84f51366 0x34c10c892683ab 0xc47b898f0456)) (q (w 0x7960ab81d50232 0x190c6ed88731845 0x74c0f3827504de 0x17f433e83710ac6) (w 0x7842cc89b904ae 0x334440084210cb6 0x21144cb83051c2a 0x1ea43d585b316be))) (q (q (w 0x1fdc1de8375131e 0x13d437985e903ca 0x28e4464812d11ee 0x55c0ea81190006) (w 0xc5db85828233 0x20940da8565142e 0x13d40ea81190dca 0x351c076889a8233)) (q (w 0x376c10484d50e32 0x2843a540ed831a 0x21ca0dac8a90fae 0x1c5458741d58fa6) (w 0x115404781d483c3 0x4644ae83d71e76 0x143c2938811135a 0x6346ed820911ee)))) (q (q (q (w 0x26ec0f083e703ab 0x5340e787150b5e 0x109410885b10142 0x376c104858d09ba) (w 0x33920f0c0ed031a 0x21cc23d41e5899a 0x1e9418086b68417 0x75408c895d0296)) (q (w 0x149c43389bb1106 0x82c050852509a2 0x8241f381e1135a 0x3b6076818d1bb6) (w 0x3b60768525161d 0xf9a0eac23d07cd 0xd8c1f341e198fe 0x82e1b383e68413))) (q (q (w 0xf9a108ca0707cd 0x42c1f342199412 0x8ae1b583e68217 0xf9a08ac35b0229) (w 0x3f41f3410d821a 0x3ee07d83e681fb 0xf9a080c10107cd 0x44c1f341098212)) (q (w 0x8f612183e68227 0xf9a121c34d07cd 0x9141f3434d869e 0x92e12583e6848b) (w 0x942127c24f07cd 0x2b641f3425186b6 0xd8e5c683e6869f 0xf9a1b3cc1f07cd)))))) (q (q (q (q (q (w 0x2fcc1f3436b97ba 0x109662783e686e3 0xf9a229cc4b07cd 0x30e41f3447b986a) (w 0x158e5a783e689bf 0xf9a2b2cbef07cd 0x32341f345839866 0x16be68883e68b1b)) (q (w 0xf9a2d8ccf907cd 0x35ec1f345cf9b3a 0x184663883e68bdb 0xf9a309cb3707cd) (w 0x266c1f3467d9c22 0x1b3e73583e68d03 0xf9a36aca9d07cd 0x33541f346ef9b9a))) (q (q (w 0x1c3e6c483e68df7 0xf9a38ecbff07cd 0x3c3c1f347239dd2 0x2d605a83e68e7f) (w 0xf9a3b6cadb07cd 0x31541f347818f5a 0x1e567ae83e68f13 0xf9a3d0cf4307cd)) (q (w 0x3bd41f347ad9e5a 0x1fa655c83e68fcf 0xf9a3f6ce7907cd 0x3bdc1f348379b86) (w 0x214e7d983e6909f 0xf9a43ecfab07cd 0x265c1f3447d88fa 0x226670383e69113)))) (q (q (q (w 0xf9a140c28107cd 0xd6c020489b9fbe 0x3561ad80d48083 0xf9a452cda907cd) (w 0x16d41f343f987f2 0x139e27383e68b6b 0xf9a453cc0d07cd 0xd6c4fe48af9576)) (q (w 0x101620283e686b7 0xf9a0ffc1ff07cd 0x21cc1f348139026 0x10f621e83e690e7) (w 0xf9a099c13307cd 0x233c1f340d781ae 0x4de09b83e6917f 0xf9a461c8eb07cd))) (q (q (w 0x61c1f3432b8656 0x201640283e6830f 0xf9a40bc81707cd 0x9241f3436986d2) (w 0x105e20b83e68493 0xf9a235c46b07cd 0x201c1f347d78fae 0x1ce639c83e6900f)) (q (w 0xf9a333c66707cd 0xc5c1f346038c06 0xd961b283e6862f 0x26ca0dac1b507cd) (w 0x5ca1f3c9bb0012 0x272a06dc34301b6 0x19742e841739ff2 0x52c0a2881e8ba3))))) (q (q (q (q (w 0x15642b386b6919f 0x185c7ba8c288ab3 0x232400188ca91d7 0xf9c00189c29203) (w 0x241e1a6820a9207 0x3e8226fc4df0b85 0x21aa485c4ab096a 0x245c25a890b10d2)) (q (w 0x237c7f6491983fa 0xe9c0cc8225031e 0x24762a6854303ce 0x1ed450b8b9f04a9) (w 0x6ec02242558f62 0x1f343e7825512b2 0x15342a1857903de 0x1cd461b88f49243))) (q (q (w 0xedc022878b0472 0x25640dd862d0f7a 0x7bc490856111be 0x3afc68649218af2) (w 0x28cc3ff875b1247 0x6ec3af876911be 0x38c47a48df8c5a 0x95446f840c924b)) (q (w 0x95649289a513ee 0x18265198f7b0c11 0x218a46fc2791305 0x4644d6492b8232) (w 0x23dc333898e925b 0x2572497c52b1376 0x24b444149319472 0x263c3f6866712ba)))) (q (q (q (w 0x226c2c6466791ee 0x1c5c31486e91137 0x24cc33389ba9267 0x46449788828ccf) (w 0x193c098895d1376 0x193e4d686670cee 0x160a2fbc8f70bed 0x36041018751020e)) (q (w 0x3a9a2c1c8f71192 0x80c0838667920a 0x199c4d64905935a 0x3a3425f82d48ccf) (w 0xecc0e7818705de 0x28461f82571aca 0x42434088c7086a 0x214482818d0cce))) (q (q (w 0x166c464820311ee 0x1b9441284771366 0x193c49389bb0bfa 0x14fc4538702810b) (w 0x373c2cf81070c76 0x216c63484b50ea2 0x20ac540881d010a 0x26ec2fe86e5105a)) (q (w 0x193c49389b90e2e 0xdac1a440858a2a 0x21460483fb07ea 0x145410188f70c9e) (w 0x1b041f340859192 0x26e44de8be10693 0x26ec2fe86e48b3f 0x20942c186678e2e))))))))) (q (q (q (q (q (q (q (q (w 0x2144938a170fe6 0x14544dc859f0c9e 0x160c3338926810b 0x209c54088630c9e) (w 0x26e4042883f1086 0x15e45348a4f0a2a 0x28e446481ff135e 0x14544d6408591ee)) (q (w 0x3afc3e74085810a 0x276c28389cc83ff 0x167e363832a8b07 0xe02019c0030065) (w 0x1b3401942fd85fa 0x21ac6598ce28ccf 0x18642df42b7856e 0x25a323c4110c8e))) (q (q (w 0x9142e340318062 0x7bc45547518c42 0x2b3c2908706904f 0x23de3608034918f) (w 0x18044af4815902a 0x23dc24c4347868e 0x224c0368ba88c03 0x2764435893703d2)) (q (w 0x2eba47bc8b71126 0x982482c1d307f6 0x3a740f684d90222 0x1b0443641ed8a42) (w 0x205436381ed03e6 0x39fc0888dde84c3 0x7b40f481f31092 0x98429f86c7082a)))) (q (q (q (w 0x12ac26984c9097a 0x3bcc203849283db 0x132406f8013002e 0x1b430040df897a) (w 0x24e240ac86f113a 0x153c0fc80350732 0x3840888dd5102a 0x7b436380df1bbe)) (q (w 0x10541a282610a7e 0x132426984ab0a42 0x38424c40df897a 0x1b42ab81f3055e) (w 0x34b442e85f50d72 0x1f6c2df88851252 0x105406f86450046 0x134c28486190a42))) (q (q (w 0x76206fc4bd0992 0x37c70186450d82 0x225206fc619082a 0x7cc42e41d991fa) (w 0x7660ec8023110a 0x19140f6c6c70ea1 0x15e44e64261882a 0x37c25585a504c2)) (q (w 0x142426986c103b2 0x1fb44b743998a42 0x1b1c3f380e1144e 0x22541cc87ff0ed2) (w 0x76406f8415139a 0x148428484d30d82 0xdea06fc0df04c2 0x39ca0ecc4db09b2))))) (q (q (q (q (w 0xe6628482619002 0xe6206fc51901be 0x13c1c643998a32 0xc521c6c45100a2) (w 0x92c2e3431580ba 0xd431c44d98c92 0x1f142bc86450d82 0x155e29086450732)) (q (w 0x18e62848645072d 0x19142848557072d 0x7441958986872f 0x225436387ad13e2) (w 0x19141cb86390d82 0xe642848521082a 0x7b620a81ed072f 0x2bac1488ffd0ba9))) (q (q (w 0x1b9441788250f0e 0x24a44e185f504be 0x17562fa86048aaf 0x9f42ea86c113e1) (w 0x155c01187c50046 0x380c2e3823103da 0x18642908415072e 0x22820f6c0df0a12)) (q (w 0x7b4284895f0046 0x261c48886e483db 0x1b0444a89cd006a 0x196c40740358a7e) (w 0xe0c12b85d3051e 0x2bac46588cf1e76 0x20bc41281c50f0e 0x271449485f50dca)))) (q (q (q (w 0xab43ed8231049e 0xd43228d210046 0x35c0e186cf1146 0x14841a284e503da) (w 0x37c28f85090cee 0x1b1c26c84ed0732 0xe3201ac4150c32 0x24744904315862a)) (q (w 0x261c43688b9071b 0x22544e689fb1272 0x196c73b86c10696 0x25c10f84a90362) (w 0x2e0c2cb8073009a 0x228c1d98f3b08a2 0x19142038315085e 0x226435784db03b2))) (q (q (w 0xabc36785bf0c8e 0x147c29083451d7a 0xd41cc80df0a32 0x70c20a861909b2) (w 0x7b436382430cee 0x372c22840978a12 0x52c3f6860100c6 0x136406f83451e76)) (q (w 0x2ebc07084150c32 0x7b433b81c30732 0x138436380970222 0x22544e6846b130e) (w 0x19dc0e185090a42 0x25e04b81ed0d8e 0x2aa06fc64511c1 0x1b0404b4035806a)))))) (q (q (q (q (q (w 0x1e9c5254035806a 0xd1418a8f471e76 0x3fac26c84e514aa 0x142401a89cb082a) (w 0x186458a86bb0a3e 0x2ae03c8794812f 0x30c063820f05b9 0xd0c039845100b2)) (q (w 0x24dc12f816d10d6 0x139452a83450156 0x14244e5851913b2 0x27bc30c84150b8e) (w 0x147c4b68007180a 0x3dbc5254059806a 0x295404b896d00b2 0x272c28c89d909ca))) (q (q (w 0x166284851f006a 0x82a04bc369134d 0x269a061c6bb0202 0xd402c80c309ce) (w 0x16630c8b150a3e 0x26620b87e50131 0x30e35c84931ae9 0x2ac3b4877f126d)) (q (w 0x3dbc2d289850ffe 0x25b409680c30af2 0x12ac28489cb068a 0x139452a886b03e6) (w 0x146428f803513b2 0x186458a805909a6 0x46c10c40c3882a 0x28cc38683b302d2)))) (q (q (q (w 0x16943ff87f30ed2 0x295403681f30af2 0x30c04b87c3126e 0x113434d886b0132) (w 0x16425584d3097a 0x3fac58a85c70d72 0x272c28c89d909ca 0x1364284851f006a)) (q (w 0x23da02cc4150c32 0x38408888b70a9e 0x12ac269834f13b2 0x147c01a85190a42) (w 0xa5204bc059048a 0xf8439d806b0716 0x15e465880451b22 0x8e43f98a170f0e))) (q (q (w 0xea40fa87ff0ed2 0x2663fa8a230dea 0x272a061c4ed069d 0x29540fa8509161a) (w 0x147c01a89d909ca 0x139452a80990a32 0x18ec11889f7134a 0x27bc28489cb0b7e)) (q (w 0x164122893701ae 0xd44ec84150c32 0x1e9a04cc5190a3e 0x136c4d383151e76) (w 0x22dc08882af0d5e 0x139452a80990a9e 0x30c121851913b2 0x147c28489cb012e))))) (q (q (q (q (w 0xd426c8059049e 0x2661a284150c32 0xe0c22888af1f45 0x371c569811b0842) (w 0x22dc2a781e90af2 0x2644c283cf080a 0x295430c8415068a 0x93c28c89d909ca)) (q (w 0x142401a89cb00b2 0x1a8a04cc0970a3e 0x101438e848b065a 0x1a8a061c24301ae) (w 0xc5424583851c12 0x16e412180d7082a 0x91404b80990d5a 0x1aa20b6c61900b2))) (q (q (w 0x3cec39488d90f82 0x30c52581f502da 0x25c04c86ad0b72 0x27642728a55068a) (w 0x136428489cb0a32 0x91437984150c32 0x25e01a851f00b2 0x26652a83b30f7d)) (q (w 0x25c4b68f6f14a9 0x14644ec85091396 0x30e272851f006a 0x14644ec85090905) (w 0x1820b6c51f006a 0x1ffc21080618ed2 0x153c0e1c5a3047e 0x272c096861903d2)))) (q (q (q (w 0x1fac217806083db 0x191c27d89a706f6 0xabc75e8ddf09b6 0x44409681c30a7e) (w 0x5b412781ed116e 0x25c4b684150c32 0x276428489cb00b2 0xd42728a550a32)) (q (w 0x97c79940618a3e 0x165424f890904ae 0x159c47780a9039a 0x213462485db02f6) (w 0x21ac46c83430826 0x1840e981f303ba 0x5b40f688b70222 0x295409680c3130a))) (q (q (w 0x16412289370132 0x105430c809712da 0x14644ec85091396 0x186272851f006a) (w 0x7cc255816d0b41 0x21ac5c087690ffe 0x91449b806109a6 0x25c4b6812d00b2)) (q (w 0x147c4ec85091396 0x139401a8a550a32 0xabc08888b680b3 0x76402c853f0a9e) (w 0x276403084c9097a 0x16628c851f006a 0x1e2c1db839112b1 0xa40dd82550c5a))))))) (q (q (q (q (q (q (w 0x1fcc3dd8a331852 0x7a42bc85a30ffe 0x1c0c29f8569116e 0x16fc3a886b3126e) (w 0x105402c8a030c8a 0x27dc2728a550c32 0xd44e5851913b2 0xa202cc5090a3e)) (q (w 0x1d240758c291646 0x7a42bc85a30ffe 0x16fc11888b70d66 0x10543228d210ad2) (w 0x27642728a550c32 0x147c01a89cb0a32 0x223429f80590a12 0xa602c851f006a))) (q (q (w 0x280a02cc6cd00b1 0x186420a805901be 0xa6014851f006a 0x224c4c281f51595) (w 0xddc4f740358a42 0xf94303893700b3 0xa44ff841508a2 0x272c56585211126)) (q (w 0x30144f740618a12 0x27fc49b825106ee 0x2b2c29088930052 0xac204bc5091396) (w 0xd7c34482c904c6 0xe3c57f87991032 0x18ec2dc865d01aa 0x10472489ef0dc2)))) (q (q (q (w 0x8c41fb87270de6 0x112c04b833d0546 0x14dc4b680610956 0x46c0a5805b00ba) (w 0x38408881cd0af2 0x5fc1578a45038e 0x1cc35b81d9056e 0xd1400380a110ce)) (q (w 0x27dc01489ff082a 0x166c01a83df03a6 0x77446c81f310d6 0x224c56581e9116e) (w 0x16e28489cb0a42 0x27bc04bc37712d9 0x21a430389370296 0x10bc624845107ca))) (q (q (w 0x284039805b097e 0x27fc20a8345083e 0x21ac01a81d30052 0x22dc0ee88d903e6) (w 0x14844498acb03d2 0x25b202dc5091396 0xd6c05e8061079e 0x3bac24f85c50352)) (q (w 0x21dc522865902fa 0x312419b8c91067a 0x159c2b484bf0152 0xd1402d855909da) (w 0xd40e98029082a 0x77446c81f310d6 0x224c56581e9116e 0x127c030405b8a42))))) (q (q (q (q (w 0x74c1a280c710ee 0x12fc31b896d006a 0x16c24385590152 0x21ac01481e9116e) (w 0x2b2c0ee88d903e6 0x1d1a030c5211126 0x2a403080db0e96 0x121c2ac8569097e)) (q (w 0x236445b805b01fe 0x7cc0ee81e910d6 0x74c01a8acb0b36 0x14844498029068a) (w 0x16e31b8096806b 0x23642bd81270385 0x2ce42d989ef00b6 0x113c22689cb13b2))) (q (q (w 0x14fc2af85670ad2 0x2f7c2ee84870a12 0x1054059807d00e6 0x1484449802913fe) (w 0x349c248405b806a 0x224c28489cb024e 0x276429f80350a42 0x2162030c0630abe)) (q (w 0x27fc0708acb096a 0x14244e5886b0052 0x25e290889300b6 0x113c39880311629) (w 0x18404b8ebd0362 0x236422d805b082a 0x18625a8ac08063 0x15e4710409793b2)))) (q (q (q (w 0x276432d83b3096a 0x27fc28c84a9039e 0x27bc2f986a48133 0x25b41e880270167) (w 0x16943ff87690efe 0x163c25289d9096a 0x2fec18e80990ade 0x1c057842f009e)) (q (w 0x2ca013c9ff001e 0xb449b8c05063a 0x27fc25a80350102 0x39944b640998052) (w 0x1da404c89a70c6e 0x15e425a85a50ffe 0x18c01a802913fe 0x224c28489cb10d6))) (q (q (w 0x9c28c89d90a42 0xd429088930052 0x272c018805b10d6 0x6c2013c44d0a12) (w 0x113c0ec85bf090a 0x156420a82af1d7a 0x25a013c029004e 0x272c01380e10a32)) (q (w 0x27fc02d886b0a12 0xd429088930052 0x97c5dc402780c6 0x17cc1c4896d025a) (w 0x13c0288bfb18ae 0x18c4ff800f00e6 0x2232018c893130a 0xc44d3405b8ad2)))))) (q (q (q (q (q (w 0x16c2438ebd021e 0x148420a85091396 0x1aec35680350052 0x2ce2018c5b313de) (w 0x2fec24385670ad2 0xb416d8251050e 0xc42278b150b7e 0x21e2018c029082a)) (q (w 0x16e018811106a2 0x2ce404bc6bb10f1 0xa420a85670ad2 0x26622780310222) (w 0x21ac4f785f31685 0x8c431d8bfb0bc6 0x2264357807300a2 0xabc4098b150b7e))) (q (q (w 0x276402d80991d7a 0xd1428c844f0886 0x148444989ff082a 0xc601480310222) (w 0x272c093857b081d 0xd429088930a12 0x27fc25a88d900c6 0x2764107886b0052)) (q (w 0xc401381fd0426 0xd7c1858e3e804f 0x1cf43e682371a2e 0x57c07a84ad0a86) (w 0x17cc2bc8d790b46 0x285c56489f7134a 0x1da43ff85310ebe 0x1b34501804113de)))) (q (q (q (w 0x3ac031816b0ec2 0x1845ef40319126 0xac08a80cb0062 0x22dc0758063006a) (w 0x224c01489ff004e 0x14fc334402b8a42 0x1e40408ff50bba 0x1484449827d17be)) (q (w 0xaba018c02913fe 0x16e01a84db16b2 0x150c2bb880d0d19 0x12d47fa8e6f063a) (w 0x184656886a80c3 0xc46de85f300b6 0x2b244d285b70056 0x1ffc2988765103a))) (q (q (w 0x280c02089ef0ed2 0xd40b587610d9a 0x9c45b80eb00c6 0x1484449802913fe) (w 0x9141b48bfa8057 0x3fd2018c9370102 0x89402dc0bb032e 0x1ee45cf87551502)) (q (w 0x12d418d87b50f6e 0x6543a68ff480c3 0x2ea04cc4b50332 0x1fc3b2819b0eaa) (w 0x184160809902d6 0x269a030c31b096a 0x1f40398099915e 0x2614018806110d6))))) (q (q (q (q (w 0x9c45b8063006a 0xa44ff85211126 0x1a0c14640318056 0x8c44b6825d008e) (w 0x14fc2d38369069e 0x27fc03184db055e 0x1d7c50b802b0052 0x224c11c87650f06)) (q (w 0x16a023c0350a42 0x1f443584b5063a 0x1d943aa80470bba 0x14c4002803d0472) (w 0xd44fb89a509ca 0xac01489ff00c6 0x22dc07480e301c2 0x9e2908893004e))) (q (q (w 0x25b406b8e6913dd 0x1da45198169025a 0x27fc01387ff0fe6 0x224c03180350052) (w 0x1d7a013c02b0a42 0x18c013816b00a6 0x9e01a85211126 0x90c099890d0131)) (q (w 0xac1a28027080a 0x40426f40278062 0x2ac0408245134e 0xc4013827d0c42) (w 0x9e20a83450056 0x3502015c83d17c1 0x10141c14027804e 0x9e0138aca8063)))) (q (q (q (w 0x40a023c7c90b5d 0x1d7c3f980f50f7a 0x15e423b8b29124a 0x24dc56589f7134a) (w 0x35c4f783cf116e 0x90c09980471396 0xd40138795080a 0xa44ff85211126)) (q (w 0x38c0024053868a 0x1fcc14587bd0a62 0x22dc5db80058ebe 0x10d41908b3908fa) (w 0x226445789a7007a 0x105427285b30c0e 0xd44fb8893134a 0x24dc290805312da))) (q (q (w 0x27fc01383450f2a 0x1e5449b80590052 0x14c4b68027068a 0xa44ff85211126) (w 0x21e2029cacb1a82 0x93202cc6bd09d2 0x1da42b887b90ffe 0x59451588b70ece)) (q (w 0x16415780e10222 0x27dc4d2812d0fba 0x261401489ff006a 0x276428489cb00a6) (w 0x16e29088930a32 0x1c0445b872b1405 0x914088863b126e 0x3fac15785bf0e5a)))))))) (q (q (q (q (q (q (w 0x3fbc57786ab0d5a 0x110402d896d0486 0x17421a805f13de 0x10541a2800f000e) (w 0x14c4c2802913fe 0x1484449851913b2 0x1104409405b8842 0x1c3c3778ebd09b6)) (q (w 0xa420a834500b6 0xd74320878480b7 0xeac39585fb0b96 0x12dc0358a030a9e) (w 0x269411885bb0576 0xc6c2f489d913ee 0x1202ec9ff130a 0x25b4096825f0bb2))) (q (q (w 0x27dc4d2805d06c6 0x27bc49b89ff13b2 0xd427286070c42 0x14244e580530052) (w 0x38429088930a32 0x269c01e8111116e 0x105439182af0202 0xa3c1ce825a800b)) (q (w 0x1e1c0dd8ca302ca 0x1ac41087bb0ed2 0x8c431d82bb0d1a 0x17ec5018817096e) (w 0x27dc4d2831b0be6 0x3844ec898513fe 0x2cea02ec111116e 0x10543a883f908f2)))) (q (q (q (w 0xf644b6405f8052 0x1744f780d700c3 0x12ac02f89370636 0x164157800508a2) (w 0x224c01489ff082a 0x261401380350a42 0x272c28c89d900a6 0x182002c05b0a12)) (q (w 0x14c4c2831b069e 0x14644ec802913fe 0x1427685211126 0x120459d40539a82) (w 0x24dc310875107f2 0xa420a800500a6 0x8e40724005804e 0x16142ff405387da))) (q (q (w 0x280c366800480b3 0x15dc2118b2e80b7 0x17e0778a2a80bb 0x10841f284ab1605) (w 0x2b2c013803500be 0x17e2908893000a 0x3db43ef872d1739 0x4b4093896d11b2)) (q (w 0xa41a2805f0236 0x2b2c2cd85211126 0x16c2b48487134e 0xe44158405f8036) (w 0x1d7c18583131466 0x1de429a8d170576 0x24dc2f9806b046e 0xd44fb818d00be))))) (q (q (q (q (w 0x27fc56580ef0de6 0x1402089ef0052 0x17e290889300b6 0xc2c3ff877102bd) (w 0x345c3b483ad073e 0x1ac11b87bd0ef2 0x27dc4d289370be6 0xf92030c89301de)) (q (w 0x1ffc2d284ab0f22 0xd43af8769142e 0x2f2a04ccacb004e 0xe8c4c2833d07a2) (w 0xd7c23b87988157 0x7c034886b0156 0x9a40b588d912da 0x18407780991d46))) (q (q (w 0x1044f7805f116e 0x14565889300b6 0x148401489ff006a 0x17e6a08acb0af2) (w 0x272c56580351a35 0x46c29088930a12 0x210c756855080c3 0x371c3f98b5f1d7e)) (q (w 0x15e432e8aff09f6 0x18407580998fba 0x27dc4d284e50236 0x27fc56586f3006a) (w 0x1402089ef0052 0x272c290889300b6 0x72c43540618a12 0x2e74737896d0566)))) (q (q (q (w 0xd14396857903a2 0xa44ff8acb0b36 0x14244e5804113de 0x1842908893000a) (w 0x16c2b489850fe6 0x236409381b68157 0x2b2c4fb89a50156 0x1044f7802913fe)) (q (w 0x261428489cb00b6 0x2ae2908893000a 0x328c160812b0e6d 0x3ac1d1816502d6) (w 0x26944c280ab116e 0x224c02f8005006a 0x27fc28489cb0a42 0x2ae3af87b10052))) (q (q (w 0x15e40af863502c9 0xd44fb89a501d6 0x1484449805f000a 0x27fc56585091396) (w 0x17e3f9875f0052 0x49c052891911b1 0x1adc4a080990bba 0x11c4814820f0a5e)) (q (w 0x39bc2d2886b095a 0x15a424385790b46 0x1fcc055805f116e 0xd44fb89a509ca) (w 0x27fc56586f3004e 0x1402089ef0052 0x272c290889300b6 0x2b2a02fc0610a12)))))) (q (q (q (q (w 0x27bc01489ff1cd2 0x224c02d80050082 0x28cc28489cb0a42 0x1ada02fc05f00c3) (w 0x63481485510a5e 0x2ae379802909ca 0x2ac0ec8115055d 0x69c24f800f000e)) (q (w 0x2d6a057c53f0a42 0x24641ad88e70e5a 0x2a406083070236 0x2ac0fd8c490132) (w 0x14c0af88b7090e 0x165c05783e5126e 0x21ac25584ad05de 0x3afc73785a50a7e))) (q (q (w 0x1d7c3f988190b46 0x27bc02f856f00c2 0x1bcc28489cb0082 0x14565859b00b6) (w 0x224c4fb8035004e 0x105427289ff134a 0x24da013c0290a42 0x9f433d4035861e)) (q (w 0x23408681b08083 0x16e2588d6280a7 0xd202fce511611 0x1bb41b240358082) (w 0x18636480328083 0x143c293851910e9 0x2ac08c87068157 0x149444840ab8a1e)))) (q (w 0x2ae28c850f0156 0x263a057c6d11175 0x1bac38140b38046 0x3062a18ad2817b) (w 0x2b3a061c9711d0d 0x1cec0ac40d589ea 0x17944d340db8f96 0x37e7aa82430fd2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16979255381),(2,1117018615964434484),(4,2040039),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(14,1261025489527685125),(17,139102516093015),(18,47152682302493003382161436),(19,136354811519096),(20,16175112405),(21,228706002722910),(23,66800826099900788803485832),(24,69218124440399974285623348),(25,8322211925),(26,1376296),(29,59243416400319521383055493),(32,9334921798840124416052),(33,12986944727088997072925),(34,1819512527936544812),(35,8855405533766356074548),(36,31133308234798268361678855),(41,8117288054693976645684),(44,6937277362911205783907758458003481),(45,122407908677576755488890946),(46,1860043277463117903),(47,240186059804080545189710766105),(48,6778708053),(51,9335047913376740253780),(55,19948751844240868136501252),(56,59848063818106017361830023),(59,125354929758238),(61,89464680084040120937947153),(63,34155733486817281222803473),(65,12886237208),(66,626470203249868062948648738868),(74,8707854109071897763973),(75,15234924596),(76,168798831488416402769369662298159027814422),(78,12986944727638753157145),(85,16980385847),(87,1139536064413335605),(89,139103522725975),(90,1031424930250530868),(94,139104060408027),(95,479170744036687511012234322928332928524317),(96,3579078225699197419549),(97,508963389520461894),(102,4169401060404111065105),(105,1139543212245393570),(106,14429659256),(107,127008962437172),(108,16710811701),(109,435607954788752551007933974169184330989574),(110,7637672709877039988872),(111,614075690214249837972197146676),(114,15089733919008555704326),(118,76472860080309007312625748),(121,136905372475504),(123,2150098845719558013830939430526982),(124,10330559509787811454981),(125,84122639949876),(126,86321663205428),(128,117107988783156),(129,479136350120297425260026517543042636890116),(130,86321931657268),(131,689132662241525788),(132,84122639835188),(133,117108257234996),(134,86321663090740),(136,117108525670452),(137,117107988668468),(140,9335007330944328065049),(142,983009019136208714960300400665),(145,616563055420211386168579899444),(151,1139543212245655728),(152,16711688304),(154,212945636025492529259076435972),(155,72542670381285960838185012),(159,16913473660),(163,9150553421901131186296),(169,7895918115861831000198),(170,11806425149669824995345),(175,8276094662233603991441753449431069),(176,139103321989303),(177,1139542661952815261),(179,8782540869556344792471200375939080),(183,3837386676580274069545),(184,1860180166660710432),(185,1117010367547162744),(192,16912687228),(193,9445872508950931685538),(194,1720437186975457367),(195,66195809922886399515828276),(196,4169428084752130695193),(197,544759510864017286549810069644),(199,2398355975300804935697),(200,4169428083101386858537),(201,6491064347700458010627545504096278),(206,240186059803931909357631078412),(208,1085494519158989007),(209,62870636581021727692275848),(215,435580207154399965940830382033066233430045),(218,288594010646978690688823422592209390043164),(221,11806208965891655467037),(222,1153060607593136293),(223,1026900988382969977),(224,557121078272726585324201902213),(226,13909322466468246855711),(229,549700692145365843257385468049),(232,3800466176181140906009),(234,95119098552372),(240,97867072217140),(242,8302016734450324480084),(252,16912449560),(255,8032705744873831707122461506551840),(256,10330469431197724491796),(260,11946721332),(261,97867541938228),(264,95118292983860),(266,36574175475913289959284768),(268,1107989974219931700),(272,436893148011290649),(273,20871757886),(275,876630),(277,11007066164),(278,139103590449315),(279,16980418723),(282,8892375605099149762725),(284,10330568516987066195975),(285,10773348927599370608644),(286,92919806599220),(289,12282388532),(290,125905424130100),(292,95118024548404),(293,125905692565556),(295,125905155432500),(296,774711505958502453),(297,1026915284316102788),(298,540409607172448953590687496436646177644569),(304,123159664599136),(306,10846928735012546469894),(307,1139534413736198301),(316,16107708528),(317,7637744768021773295752),(319,819750800968704134),(320,117109934989364),(321,1035923583082487942),(322,1035927981531652233),(329,980563967440941009382442229815),(331,4058720593213074628633),(332,990909030104408212),(333,34155954726160522683949092),(334,954849988260298807),(342,9335016377178527531072),(346,77380587638373577205080233),(348,8215069155850231684807248299835396),(349,2292169806059659504054935750869000),(351,4169428084751660736537),(353,8215069155850157857294708054753286),(354,102266259734690),(357,500916249433740747871160036878566971506754),(359,7896161272852541333529),(362,515044717463179285298995593348),(364,792345703524182139857755627561),(369,299613529878641466431978577945),(370,702640711069343769),(373,9335034403677772824780),(374,9961593115210722435078),(378,391848904930615321),(381,711647910324084761),(382,1080990919531618510),(384,68010157743385838343037070),(385,2398355975300804952081),(386,1540284404713578521),(390,33248928320056223494045713),(395,125906028175412),(399,34155733495845923638968337),(405,9298122889581065871412),(412,1085473625552068770),(416,80273342496881),(418,15369674915),(419,963870386418819095),(420,116556621987924),(421,4058720597063177322528),(422,12550823988),(423,12282134580),(424,12013690932),(428,139102583545977),(430,29319919527907518755242016),(432,391848905735929887),(433,12282265652),(435,9195003956),(437,1153060604707446836),(439,123709286187092),(440,9150409302313867870260),(443,34155954870289454655152153),(445,981900731069595794),(446,7121235940555177058457),(448,130857387729111),(449,104465886920854),(454,17614238568164833406926889995250901009),(458,15975317252734615625745),(460,14295179360),(471,139104932757528),(472,307041168527758110209454997532),(474,14905446628856175190060),(476,1116972980930379861),(477,29319919527907518419558425),(481,4058720595963329880089),(482,4058752127206559244329),(483,9298194966416557285481),(485,106115153993840),(486,36573917221513850950000671),(487,117110270566452),(492,3579060199205053530137),(494,105015575683230),(497,2029313002487754702868),(499,116556286443604),(510,1491011),(511,32040223973969267557703684),(512,136353803845717),(513,887298196832829572),(514,8449478085502699847732),(515,950348591616016516),(516,124804368744580),(518,8052809885368284702762095335383058),(523,990909030103818292),(525,29319919505396118359113757),(526,188022595969046),(530,1107986125392363572),(531,1824005133320118278),(532,1724970473886646375),(533,981902929958592674),(534,954848891298914397),(536,5829873724570430832665),(537,3992312526887182991684512591041003833197608992),(539,9445818460808271995045),(540,3925099952609621029030692009547774545323360284),(541,1040432131183157383),(542,1031405687521812532),(553,1031422181135917108),(554,66497340275412816878534801),(555,1720437186572705854),(556,17614096571487847502513097820594167829),(558,923326993851793540),(560,210014103412795),(561,932334193106534532),(563,4169428067158266970160),(564,986377388634980484),(566,3579078225696647258134),(571,227056735281246),(573,15235055668),(574,139102516387892),(575,125355601207437),(582,13023815693936053395461),(586,1085469776657268881),(588,4464580457792821952520),(589,3578961114513679761428),(592,34156250018198482768502816),(599,12986944728737727643665),(603,76473708756679523212951744),(604,168797668150216573936684183442075429158916),(605,113949818828313847023517751),(608,1139543212245663908),(609,37480722248663321169739820),(610,16710811732),(611,1121519460839850071),(615,702645111263600673),(619,9334921798841399500947),(622,1139531116677685405),(625,1130507972356915350),(629,138555109965948),(632,9335174030108284944436),(635,508963386433019926),(638,1335320),(639,15302557821),(640,53332488495135),(641,954843394345042041),(645,75263454127393266681176089),(662,124807321936022),(664,12987016787980898795549),(665,207265324343351),(668,1139528367697477686),(669,2150175607069490846926199471661060),(670,9224385467181551575197),(681,16643711061),(682,16912424984),(685,1121500773102043188),(686,1139534415615606868),(688,176478126465056),(689,968361341596360756),(690,125356876300340),(697,14610298741271156064322),(698,12986944727088862855199),(703,12986944721041146249247),(705,1135024212408008790),(707,626473528865958842727098843298),(709,1139542655241158743),(710,9445872512250809188404),(712,9150589481488032718968),(716,1071984270166769830),(719,1135024766794563705),(724,117108995498036),(725,77681785800844994575253646),(726,51083240913905368058355783),(728,9445872497402301284404),(730,53802844239533690669473844),(734,6383334645262242160775),(742,12282011700),(743,117109935022132),(744,108210888641609309174284366),(746,4464575984431777783833),(750,131951194325124),(751,558512881428783188),(752,67102504287595721525436558),(754,11946467380),(755,1335348),(758,959348643239198748),(763,9335137985368414953556),(764,16711131160),(769,1085494519158644788),(772,1022613432602728661172758437953),(773,1139533865390080096),(776,1121500773101920308),(777,125906363719732),(790,1441187618040913952),(791,31434469571377318393446417),(792,720660063086346375),(793,207265525981278),(798,210013633912911),(799,72845455256526777952116878),(801,1139528367697264668),(803,132506520928461),(807,76472454251958078204969012),(810,9445872497402972569762),(811,1080994217999302828),(815,34155733495845924578508832),(816,1139533859148005463),(819,5839167541),(824,136905304703060),(825,3579082729298489434137),(826,824242854582845526),(828,1026900988382969981),(830,1031422181739896884),(831,959346993972412502),(832,689132665597231156),(834,62870046294216368882516103),(835,381133865048022566926482073413704879431705),(839,116561118437440),(840,1135023664128901252),(843,1117009265619419268),(847,118207298977924),(848,14942245541958624911366),(859,131956026753228),(874,16577101876),(875,1867991),(883,954843394345042021),(888,138555311210682),(891,1026937273072009348),(892,132506655170765),(893,1153060607123234868),(894,257509664014224383754369138696),(898,34155733495824480477560849),(899,117661972242518),(904,132506654990502),(912,7933045821429597528223),(919,1153027619962527904),(921,1769950938648330244),(922,1787965337157812228),(924,10268860468),(925,1823994134176776196),(927,16577232948),(928,2793793),(929,28412966733120985450618902),(930,31435871731111196889522201),(933,62870636653085369849487502),(938,3481873),(939,3547409),(940,1134987379439861813),(941,1585320401255530525),(942,16644866260),(945,29319919505384022590332953),(947,3514649),(948,3547417),(950,76473819180403598176731188),(951,3350811),(953,28412044404924499362005014),(954,3547423),(958,3925084980185476497832361012339828235668865028),(959,84628386433217748785111057),(960,100615851286580),(961,3481897),(963,3547433),(964,1040435979809374260),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(969,1139547607875960992),(971,11252991316006586122306),(973,981901830581223544),(976,5608481308422950846488),(977,138555109081173),(978,8301967182756440096913),(981,3547447),(983,12986944728737794744349),(989,3547457),(990,10330361346456203501573),(994,138548666638360),(995,3318087),(998,14942340130748496445506),(999,14610298737421724516418),(1000,123159530176599),(1001,7674566198024459092103),(1002,1026900988382969956),(1003,7822090597270244720668),(1004,11806353092076122742801),(1005,1139537163924217958),(1008,136899667329052),(1009,1121528813735911607),(1012,10537295924),(1014,125906363686964),(1015,9298240003512342618217),(1016,954843394345042004),(1019,1139528367697559616),(1021,125356539822133),(1022,864771401797632064),(1024,1139533865389334624),(1025,3449191),(1026,69218124476426572079988788),(1027,9335137989766461972532),(1028,138551350698048),(1029,1134987379439861884),(1032,116558434082840),(1035,1044961021926866996),(1037,9150598493085333971064),(1038,3481969),(1039,963850593599782998),(1041,819735405523927094),(1043,7895909078421643730977),(1044,9298113844446847803421),(1048,1035908187637710950),(1049,684627416702812184),(1050,1139536058171293783),(1051,76472859994742263861379124),(1052,125357210992693),(1053,1121524414547886164),(1056,136354743648309),(1061,29318849481640505665331222),(1062,8080633258977015341204),(1063,10939957300),(1064,4464621008333759127584),(1065,90170490822708),(1066,138552828133497),(1067,34155954888307702462160927),(1073,138552693170260),(1074,139104060465372),(1075,7563885733583007129735),(1076,477898356109135971996419629198),(1081,1080950232232017972),(1082,1139528367697231896),(1084,11946590260),(1085,53330005188633),(1086,9335097462316006965300),(1087,548888),(1088,1008886589873487968),(1092,9335097462319832473652),(1093,138552827101237),(1095,63475357754257671850197139),(1096,1139547059529613432),(1099,7932955736241568268447),(1100,1044961022799028276),(1101,9445872512250808705076),(1103,3209981187697835974676),(1106,95668854226996),(1107,16845537332),(1111,14295392308),(1113,62870636581019528467644549),(1114,712789),(1117,1139536064413335652),(1118,711649014467035166),(1119,90170222223412),(1120,136353670496320),(1121,77380587593311188155629620),(1122,127008962699430),(1123,14362550358),(1127,7896030709700805820502),(1128,869295344537821319),(1129,123159530381408),(1130,227055661408278),(1131,1139537157682937943),(1134,10268639317),(1135,16107044928),(1137,508963387104223273),(1138,1139536064412590180),(1139,13577312604388663361577),(1140,12987016787981436035104),(1141,9445872513350387933380),(1142,1130524467044843668),(1143,1117012568181407864),(1144,1040435979809603719),(1145,138552828133500),(1146,3468379716618840866835),(1148,116558702518300),(1152,1139528367697281054),(1153,9335088446873300566118),(1154,9445525685042124431385),(1155,102815344263220),(1157,5030473384961714991453310915715153),(1158,104465886683271),(1159,1139547609150963766),(1161,139104932511798),(1162,136903426228278),(1165,136903425425432),(1167,138555176222816),(1168,17614238568164833406926900441416704025),(1169,4259921468106212272031499244111837058151317536),(1170,3468379716619109343251),(1173,7821964470642155118617),(1174,76472454251918490081878041),(1176,954863182399832095),(1197,125359358738485),(1204,4169464099250867585028),(1216,1012738319093439244299231444996),(1223,15302557817),(1225,111225344864159680141066285),(1233,1000289707808124493122297569312),(1235,1116972980930379896),(1237,138553766936697),(1269,9445602261083559813265),(1286,210013029589023),(1289,28412966809682178847457288),(1291,3383639),(1292,3383607),(1294,2287643980713353723924),(1300,210014305050686),(1303,23019110462),(1304,1000352269719158940293994381341),(1305,3383679),(1308,5838921759),(1311,8744711522236567945300),(1313,1139547611097506012),(1314,869299742987010207),(1317,105561170018368),(1318,136349710483540),(1319,10268639316),(1322,8053751832),(1323,1139543212245655709),(1327,136903425523796),(1329,4169428084752600662048),(1331,3468280653921994932253),(1333,1855536379099480096),(1334,111225640025578959729721392),(1335,57181517570127),(1336,4169432591650762768422),(1337,3416405),(1344,3514721),(1353,391848904930623519),(1354,495431697299800096),(1361,1441187618577842208),(1365,508965588745044016),(1366,9150274193224595308596),(1368,140754468831411),(1370,8855126288044705611828),(1374,968383332164452484),(1379,105015844151461),(1380,3416373),(1383,10268639318),(1390,4058707070319363227680),(1392,423374103261872160),(1397,3383655),(1398,1139543212849668321),(1403,279807698175895012607363776544),(1406,4169428067158266871840),(1407,227055460081686),(1410,1085473624411127944),(1416,2629929),(1424,711652310518341665),(1427,3449175),(1428,188573828309086),(1433,51681207705638),(1439,495449289687171103),(1441,279807093712985176152765308945),(1446,125354526810136),(1448,1139538264443338957),(1449,9076667379610442629270),(1450,23690199102),(1454,29319919527907518889558048),(1455,3514711),(1456,10920940892388331790341),(1468,1153027619291390109),(1469,116560447381558),(1472,10330613552982870114321),(1473,117658348167263),(1474,9076816018191838306482),(1482,7748727293939270622022410609287230),(1487,3449113),(1489,1139547611433074881),(1490,8707655931444088512657),(1493,9335097462319832473764),(1496,3579051193653321211926),(1499,1860039978256883737),(1504,11363487112520941248532),(1508,10330424401798990340103),(1514,210012559908895),(1519,1116968032187777040),(1520,210014305050718),(1522,3579060181061500870676),(1532,33551491928950896100589612),(1538,127008962683044),(1540,1153027618351866001),(1548,9445602261083559821457),(1555,16913170553),(1556,1153060609606951141),(1557,210013029621815),(1558,1080990368634101844),(1566,136353669947512),(1569,1040432131183132807),(1571,135252212474006),(1572,614081130122138649675026276472),(1581,8117310574342186369157),(1582,47833118138390),(1583,8855301943827497287845),(1584,9150233644881339097129),(1587,8781650092015765151889),(1589,6494006103054195196039),(1590,47833118138393),(1591,954848893111279751),(1596,210012559884319),(1598,140754200363191),(1600,532369531816794499237045960839),(1605,3579051193653321211912),(1608,869296994543485073),(1611,210013231210558),(1612,123314603042287727034376258),(1614,139104060407987),(1617,11806425149670160670752),(1618,136354744402004),(1619,9445872497404247556256),(1624,436900847075967008),(1627,436899197338763296),(1628,1396149973036507155),(1633,1026918033095172228),(1643,1867862),(1646,136353871233108),(1648,7674638256169058181253),(1651,89464348038143194538647559),(1654,136354743689336),(1655,277330608654923736974124138512),(1659,76473450466210050599018641),(1663,77380587593332631719485585),(1664,633901773896608793326840447135),(1666,207993875794555024665588318212),(1667,108312969494662),(1674,4464580457792821968916),(1677,3579060181061098192916),(1678,14610330271413866733609),(1680,1139543212245418148),(1682,9334908288042517389469),(1684,14905446628855839596585),(1686,981902380337037398),(1689,9335169515514481582200),(1690,9335115471767049961634),(1695,626470506219255790949660500104),(1697,1117025213370474616),(1700,1153060609002873019),(1706,633899657538392573542959300776),(1707,77380587633869974691758242),(1710,227053513662486),(1715,1108018014988288207),(1719,12987070831177568526368),(1721,1139547611433148585),(1722,436899747228549142),(1729,125354929463326),(1730,10330568524683177787400),(1737,1004363196553461792),(1740,495449291633688608),(1741,72845455265533977341075596),(1743,136903559782486),(1744,1445715960505622566),(1746,436899745550827551),(1750,1612345848116158543),(1752,7674638256168252850309),(1753,138555311210687),(1763,3579091739247999451158),(1768,614066622385086949073238392952),(1769,14093821435703349223455),(1771,279807698175895011507852148768),(1772,122113314206249757130063904),(1775,990912328840544404),(1780,1153058410315260133),(1787,1139547611433148645),(1796,1035925232349929606),(1799,1441187618107940889),(1807,10330613566177009647636),(1809,12544222866020157857817),(1811,7932955736241568268438),(1817,3579082729297818148893),(1818,14905446628856040898589),(1825,68009715161149554038136982),(1828,1139548160517644445),(1829,1697904892972556313),(1835,1080994217999245484),(1837,74357129229057803179778183),(1838,9335137996365948010660),(1841,188022998622275),(1847,12987016787982039588881),(1850,140754468700371),(1853,9482747966750479745108),(1858,1396163717603188761),(1859,1612350795918647366),(1861,111225344864159681416273961),(1864,131957436039345),(1867,1040435979809603750),(1871,981889732597473426),(1874,792726454291046533),(1875,720660063086346385),(1886,1022438075987951764),(1887,1585320401457225760),(1893,8892402627796626940069),(1894,4169428086951623770150),(1933,140754200338615),(1937,74357424264358147099312296),(1947,1697913688730034217),(1949,860288145685758111),(1951,14610321264217631965228),(1959,8264843959344669401113),(1965,139104060399773),(1970,8264965591174996852832),(1972,210014304714799),(1975,436896996973273113),(1981,9150409306713055330424),(1983,9150287705672744869909),(1987,1121528813467394217),(1988,7822243731756700311687),(1995,9150598490336890331256),(2002,9335178533710396661980),(2004,33615920458638984961565922998374854480223581601833),(2008,132506520756388),(2042,12987016787981905371153),(2043,262474421489161483201370275844),(2063,9445602261084499443874),(2066,34156213156237184156049425),(2068,1139536613564719249),(2076,10330613552982870097937),(2078,34155733495824480477544465),(2090,62870636653088118829883534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d43e2802310e9 0x9dc1eb8e2681df 0x204444940f582a2 0x43e3f6803481ff) (w 0x45621688291171 0x2172099c6c512b9 0x35520acc85b0006 0x2436c84050e2e)) (q (w 0x3cec1c3416d8486 0x182c59f8901119e 0x17341258f1b0e2a 0x23ec32e824306c6) (w 0x240c36c8df71392 0x1fdc18d86e30012 0x1b646fb89c902da 0xa6a0b6c8fb050e))) (q (q (w 0x2c4254417d877a 0x10fc222856f0cda 0x140465882eb1202 0x14fc37582c50822) (w 0x290c6148d4911d6 0x92c0be89c90e26 0x2448188fb0462 0x1b8c567887503ea)) (q (w 0x1acc37f40b1877a 0x191430b87130b82 0x27220bfccd702fb 0x65600489c311c6) (w 0x2c20cbc61719ad 0x14944df8cd70052 0x1c4c06c8c7d12be 0x34b2058c17f032e)))) (q (q (q (w 0x1acc37582b50c8e 0x1c4c6cf89c11852 0x15b2058c0b1006a 0x25da0bfc45b08ca) (w 0x2c633b80b101e6 0x34041d98b8314e1 0x36436a81a50f26 0x1aac36c895f04be)) (q (w 0x27242f9861d0dd2 0x1c5c00489c30162 0x335c47d8267137e 0x12d415f40f3806a) (w 0x83c0fe885d1196 0x99c4df80f3194e 0x221400489c311f6 0x2c44e486e3159e))) (q (q (w 0x152426240f38e2e 0xc7425a8dd7032f 0x66632e81e90be6 0x30245c181971b31) (w 0x23ec32e819910ba 0x2c44e480091386 0x2b3c44281e90e2e 0x22ac01a89bf0dc6)) (q (w 0x5844af40f381e6 0x5b2079c0f30156 0x335c28f84c50da6 0x6544af416d806a) (w 0xd4079897702da 0x18a437440f38162 0x3cc058889b01e6 0x156c2e688ce82db))))) (q (q (q (q (w 0xef41e0895f1196 0x5140a941958766 0x54e308855b0bba 0x9943bd87c70ba1) (w 0x46c0dc82e9092e 0x12c3ba88030712 0x3b34422883f04ae 0x232c5c18dd310ae)) (q (w 0x7542f581531e76 0xd8c2e6834f1382 0x257c36c87ed0486 0x270c4e4828711f6) (w 0x2b3c44281f50012 0xdd20cbc1950dc6 0x270c4e4865d0446 0x26fc0cb81950012))) (q (q (w 0x25dc05880f30e2a 0x21720ccc16d0e2e 0x200c0aa8e870b5a 0x10cc4d6419b8f76) (w 0x3a9403885dd115e 0xc1c42e82570842 0x2a8c0aa85d31d0e 0x210c3dd88031502)) (q (w 0x26344e28845107e 0x27242f581f50cba 0x270c4e4865d0e16 0x2b3c44281950012) (w 0x11242e140718dc6 0x187c122887d08f6 0x20fc136819a82ab 0xd445148341108a)))) (q (q (q (w 0x22941158879047a 0xd1c0aa89c100e2 0x65c1b681990236 0x221400489c3032a) (w 0x2c44e486e3159e 0x26fc38b897701e6 0x1c606c816d0e2a 0x1c4058c7071395)) (q (w 0x1c44e5859b0732 0x3ce154803481b3 0x27620aac6cb0301 0x11a0b6c5170d8a) (w 0x1b040c04047880a 0x65e1228034832b 0x66607d83510415 0x22fa0cdc71b1185))) (q (q (w 0x145446341a5849e 0xfd41a68ac6834f 0x83442981e107f6 0x6de0a184248363) (w 0x6e60d38003149d 0xce41be824b19d9 0xa041a6872f0e4e 0x166c1158203122e)) (q (w 0x37420dcc1b91406 0x4ec31841c38406 0x70a0ecc503039b 0xdf412483510d82) (w 0x8c0c0822b0452 0x80c66181d90502 0xdf20e1c22b034e 0x8a40ea8137067e)))))) (q (q (q (q (q (w 0x1a642df41378456 0x100c1be83f50d3a 0x73412588050bba 0x4dc04b82030386) (w 0x25e39c822b0452 0x1c9c00180850a71 0x13d429085650672 0x4f410183f5034e)) (q (w 0xd9c522837d02ea 0x80c04b8249034a 0x25e1158229026e 0x27640dc88dd1375) (w 0x151c7194097812e 0x27644b688b711b2 0x2144ae41378066 0xd3c52781a70046))) (q (q (w 0x5d60c081a70066 0x69c29581371499 0x4de0ba86c1069e 0x4dc0d8852b0e4d) (w 0x6c614e895c82eb 0x5d4001834f08fa 0x5ca09bc1a7026e 0xd3c0d384f50d82)) (q (w 0x8a441b81810a52 0x4de09b82170456 0x8a441b84ff0301 0x5ce09b82030456) (w 0xb1409d80ad0b55 0x69412588050bba 0xd3439783510452 0x4dc101822b10f2)))) (q (q (q (w 0x25a09dc51d02e6 0x4de09b813b0a56 0x4ee2958553034d 0x25c09d85210361) (w 0x25e1a781a70a56 0x1c94397834d10f1 0x8ac09b8097042e 0x4de48d89ba812f)) (q (w 0x6520b9c4e5149d 0x2ac0ca417582c2 0x42c362817512ba 0x1b2c5564175812e) (w 0x42c0ba88910302 0x14a40d384f5012e 0x2574042819482eb 0x19dc04b810b155a))) (q (q (w 0x2f842148030834b 0x6942bc8f89131e 0x197445a8aad135e 0x4241a085f30a56) (w 0x25c07d810b020a 0x5d40d3815709fa 0x17dc0ca4175806a 0x237c09d8aad034b)) (q (w 0x42c1ef81750a56 0x193c0ca4175812e 0x42c0d384f5155a 0x4ec0ba80970a56) (w 0x1d603a803482eb 0xd220d3c2430875 0x25c09d810b02ea 0x6c404281808363))))) (q (q (q (q (w 0x5d44d981a712ba 0x25c085813b0d02 0x69455a40858cee 0x42c09d83e7010a) (w 0xd2042c175012e 0x2c1401a4097854a 0x5d623984c28277 0x21c20d2c0091385)) (q (w 0x21ba0d3c1e703ae 0x221a0d3c1a70862 0x6c659088cd03b6 0x6e62678f4f110d) (w 0x216a0e1c6c51191 0x246a0e6c86b0d8a 0x22f429180b51b06 0x46c0ab8c5d11b2))) (q (q (w 0x2b3c09c8141027a 0x22040f188bc83af 0x78c400819483b3 0x1dc29381d70286) (w 0x4e40ec80b503ae 0x1de293813d0282 0x22b40f58ea710bd 0x149c0e980770f02)) (q (w 0x26bc305815480ef 0x1dc08589af02da 0x1b1408340778a4e 0x145c45a88aa8217) (w 0x414083810b116e 0x1de03b834f03de 0x3bc44285071021 0x76c03b81b30362)))) (q (q (q (w 0x236c23e81c2820b 0x1f5a082c1050d82 0x42e0a581078d8a 0x1a1209cc0ef1109) (w 0x71c009819f099a 0x14f41bf80510f4a 0x50605086af0d56 0x1b1456381e50369)) (q (w 0xe0c79d83d50e7e 0x440f881cd0282 0xd3c08581070272 0x1abc36f853d079e) (w 0x63403b81d30d56 0x6a2083c1050dc6 0x23604683670382 0x1a12076c0ed10a9))) (q (q (w 0x1b14076410b80a2 0x7c408286e3039a 0x3b628c80770272 0x86479d8613131d) (w 0x53c2838c4702ab 0x3b6082810701da 0x41642381f510bd 0x41e0f881f7110d)) (q (w 0x7e419d872d06d5 0x90c41986c11902 0x7d4469416d8dc6 0x173c108808f02da) (w 0x158c62382191e76 0xf7c12186df029e 0x41c08281b103a6 0x9820b6c07701da))))))) (q (q (q (q (q (q (w 0x1dc0b6813903ea 0x2b1c63540ed81da 0x3f4047888106c6 0xe2479d83d5021a) (w 0x276436c855b069e 0xd8a0b6c24311fe 0x23c2de8c6b1986 0x3cec08687a10c26)) (q (w 0x1b642ad834f0712 0x5b40fa80831126 0x6340e983df0486 0x41c08281b101da) (w 0x1e8443c410580ee 0x21e2083c18d0486 0x7d47b2816d821a 0x6c4082814b020e))) (q (q (w 0x36c2082c0770486 0x3dea083c0a709a2 0x65617881070a4a 0xe1436c816d1ef5) (w 0x5b612183d7032a 0x3c8a046c10d0119 0x3e1c35f82eb1b66 0x118c20480090db2)) (q (w 0x11a42ee840708ba 0x90c2e7808d1ef6 0x2360a2814b029e 0x5b40468525122d) (w 0x23640ed8892811b 0x1dc0e9808d0a4a 0x224a046c10501da 0x41407680770a4a)))) (q (q (q (w 0x7c4292886a82db 0x414076808d02da 0x1444030885c811b 0x444309885b10c2) (w 0x156c1a78c471e76 0x7c417d886b0db2 0x186046810501da 0x246c79d86131699)) (q (w 0xd3c0ef811110e2 0x20c44988470ab6 0x3b403b83df00c2 0x13440634061811a) (w 0x14402b827118be 0x4340e983df0bba 0x42a0cac36301fa 0x37a4141812308fe))) (q (q (w 0x65426a871f1f0e 0xd3c1c4842506c6 0xf7c12180090db2 0x184046810503a6) (w 0x206c04886848217 0x18fc79d81cb121a 0x48e26a89170142 0x14f46cd809111dd)) (q (w 0x37c35586af0506 0x8643c483830f4a 0x269a0cac12309aa 0x67e79d82110fd2) (w 0x48e48b8123032a 0x269a0cac917033d 0xa0c704888f020e 0x1e241c180df0d5e))))) (q (q (q (q (w 0x48c43981950432 0xe0c0a086d481bf 0x330c10441078432 0x3cec30985bd0e96) (w 0x2841808f97020e 0x236448b80df000e 0x1840b681db0216 0x90c0768105011a)) (q (w 0x79c449406183a6 0x2b1c1b1408d916e 0x163c00c8093018a 0x52c0078e9f0392) (w 0x2841ea80111e76 0x1cfc1699054801f 0x117c16a80510712 0x52c0038243001e))) (q (q (w 0x134405080111e76 0x6e40e981e705ca 0x1e03b8061034e 0x4e42838c6f10f1) (w 0x1840dc8243000e 0x146c637400780ee 0x6e4003808d069e 0x92003c07700c2)) (q (w 0x22c445586c50d82 0x1b7c046813903ce 0x310c00382190ab6 0x1840d382430296) (w 0x17b443c400780ee 0x18412181e711f2 0x141c0aa4007800e 0x20c09c86df029e)))) (q (q (q (w 0x6e40d383df000e 0x6e2003c07700c2 0x184003808d0a4a 0x3f40d5400780ee) (w 0xf046d2400f82f6 0x257c01185388033 0x1462b48066804b 0x6fc030c51f122d)) (q (w 0x1a42033c6f70806 0x102468380671cba 0x39743ac40778bba 0x341c20485dd0c2e) (w 0x13bc427408380ce 0x185c03b80830806 0xd1434b80670bba 0x1b5a033c40300ce))) (q (q (w 0x18203bc067045a 0x1f54373807706b2 0x1864058067045a 0x118c23480230f35) (w 0x19fc405806108ba 0x1de313803480c3 0x177a041cd730069 0x5c1bd408d8066)) (q (w 0x37e1ab84d68127 0xeba076c5ed0fad 0x1f6c48140fd8a3e 0x34e11780d2820b) (w 0x23aa083c1fb10cd 0x35bc019410b8e26 0x4e61078c188247 0x16d20a0c0230231)))))) (q (q (q (q (q (w 0xef44254155874a 0x6562fa83c482db 0xd20cfc4b5063d 0xcc401a41a78c4a) (w 0x6ae19980348353 0xd20d8c3350069 0xc9401a41b383aa 0x6e619e8034836b)) (q (w 0xd20dfc33f0069 0x18a401a41c18c3e 0x71e30d80348387 0xd20e4c6210069) (w 0x185401a41cb8c1e 0x756194803483a7 0xd20ebc3270069 0x22401a4087810e))) (q (q (w 0x1e603c80348113 0xd20ecc23d0069 0x9b401a41db84d6 0x786137803483bf) (w 0xd20f1c2750069 0x90401a41e584e6 0x7ae123803483cf 0xd2040c0810069)) (q (w 0xa8401a41ed84e2 0x7de14f803483e3 0x9fa01ac2a70069 0xa1c1414203850e) (w 0x83e1438252841b 0x18aa108c28704a1 0x7d412a4213850e 0x2660198098842f)))) (q (q (q (w 0xee210fc0610ded 0x87c32285bf0c2e 0x1fc42ee80670812 0x1b04030c80b00c2) (w 0x87e0cb85c280cf 0x182111c6cd00c1 0x65c33c42258d96 0x8a603086cd00c2)) (q (w 0x1fc2116c69f103d 0x145c291881f116a 0x1ff2033c067134e 0x20c41a081d10262) (w 0x19e03388330012 0x1fc4033851b1101 0x8341144067844a 0x1bc41c282bd06c6))) (q (q (w 0x101c23486bf1b66 0x208c12186d90bce 0x184379840900ce 0x8b411189a70012) (w 0x18603086c100cf 0x1412111cebf1fed 0x1ab42c88225887e 0x51c2e385c10822)) (q (w 0xeea114c5c70832 0x134062422d8b02 0x8c441404d8192 0x1aec5ca40c5912a) (w 0x46c1c183890766 0x285c36e81e515fe 0x78c2cc40c99466 0x76411541e5886a))))) (q (q (q (q (w 0x148c3e841098212 0x6c60d880f2845f 0x8bc4ec84f504c1 0xc441da8372845f) (w 0x1ac11b86fc847b 0xc6c0228466847f 0xa540ae80da8483 0x2b243c187670f66)) (q (w 0x8cc5e0879d0f3e 0x17cc11f873b0482 0xa41e340db8636 0x4c00b806082bb) (w 0x5844ae400d801a 0x171a009c9750156 0xb7a00bc1c7032e 0x23e0f3808f0356))) (q (q (w 0x2ae32981e70b81 0x58616b82db01e5 0xd3a0d5c1b306c5 0x8bc4df40fb81f6) (w 0x24405286b683cf 0x182026c04d018e 0x2e00a800b0022 0x23a008c4ad0afd)) (q (w 0x106401d40158ca6 0x23e0d981b08077 0x3ca021c1ef0085 0x221a052c1b9010e) (w 0xd3410441b183ce 0x7540f080348373 0x181c5a841e78396 0x15d4343422f8b66)))) (q (q (q (w 0x396a008c8e90022 0x82a119c5dd157a 0x8ca11fc10d18b6 0x21cc21e42338016) (w 0x9161a68b848483 0x2e92106c2b30419 0xea123c24b0ca6 0x361201dc24f00fa)) (q (w 0x86203ec06b16c2 0x47c70f41438286 0xdb41fe873b0d42 0x7240f580f28493) (w 0x219472e41eb8102 0x9462be865e849b 0x1b4c4dd80271081 0x144c3698cdc804f))) (q (q (w 0xb141a9838684a7 0x19a12ac00b1e76 0x41c04a81ad02f6 0x7ec477864b0122) (w 0x32033c4d309ba 0x24632286f91eb6 0xe0c05581db04a9 0x2a0400840958a5a)) (q (w 0x4642288430ed2 0x407a06fc0df00c1 0x6fc03b84d319fe 0x34cc03341078016) (w 0x5ee00582c480cf 0x32420d6c00b1489 0x2c67b425b8016 0x9860058d5684bb)))))))) (q (q (q (q (q (q (q (w 0x34d2131c00b0855 0x2c3b642658016 0x9a60058f3a84cf 0x161a135c00b13d5) (w 0x2c32a426d8016 0x9c6005845484df 0x4e20c1c00b0305 0x2c20241398016)) (q (w 0x9d6005886884e7 0x66a13ec00b0929 0x2c0c3419b8016 0xc60058030830f) (w 0xfd2005c00b008d 0x1b442614047835a 0x27943228f5a84ff 0x7f40d480468507))) (q (q (w 0x8341c4404796f2 0xa14079420d96a6 0x22d44dd41f183e2 0x15e421180c2850b) (w 0xa2e0fa8742850f 0x17602e84ad14d5 0x1cea14dc3d71c85 0x1994186429d80d2)) (q (w 0x1cd439d878b008a 0x5ea022c06500d2 0x7c4c040658352 0x1fcc1af816b02be) (w 0x2ca423b8ac90ebe 0x48407583a30056 0x222a00fc5790516 0xae013825300e2)))) (q (q (q (w 0x9c3b1891312dd 0x57e0198a5480d3 0x1a6015857900d2 0x26f2145c1e914a9) (w 0x70c28f89751746 0x9ac480429f8db2 0x40f468d885b024e 0x147c52587170af2)) (q (w 0x94c46f829f027e 0x3ae07580270066 0x26cc4da8989003d 0xcc004851f1372) (w 0xcc52a80eb004e 0xac01980690516 0xcc3f0401f8d9a 0x1ac11b82ba80d3))) (q (q (w 0x4ac06d89a30e76 0x15e42f98d1b11ea 0x9c366806881b7 0x7e00f82531156) (w 0x7c4df86cd098d 0x239a00fc02704a6 0xc6c32e81851f52 0x3ae292802680d3)) (q (w 0x1c44e6401f803e 0x4fe28f802680e3 0x11c464829f1261 0x4fc4de89750e2e) (w 0x9c0388033003e 0x39bc0ac404784a6 0x14e423b81390fe6 0x41438b83770af2))))) (q (q (q (q (w 0x25d448d81398012 0x11c09f89bd135e 0x9c0388033003e 0x262023c8df04a6) (w 0x1141614099831a 0xe841cd89a30ed2 0x7d4737819f0ffe 0x67e25f800c808b)) (q (w 0x328c47383a104fd 0x206425883bf076e 0x235457b8add0f62 0x7d418d865d0af2) (w 0x21140c242378be6 0x56c07281671932 0x197457b812b01b6 0xc6c2f9857903ea))) (q (q (w 0x36c5948e6281b7 0x17cc18d85791556 0x39621c85a281b7 0x26244da8099003d) (w 0xcc4de8009020a 0x7d4129802700e2 0x25400a82688133 0x1b4402288bb10b6)) (q (w 0x232436c81c30af2 0x48409581270a72 0x7c04c811b025a 0x26f40048105008e) (w 0x4fc4d78989136a 0x94c01380710066 0x4144d78237003f 0x4fc02389bd0012)))) (q (q (q (w 0x94c01380710066 0x414023801f01b6 0x4fc4d789bd0012 0x94c01380710066) (w 0x26f45278874803f 0x9c12980710066 0x19c200fc13f003e 0x7c12980710066)) (q (w 0x7e0138525004e 0x116040807900c1 0x20e200fc6cd003d 0x19dc09889750052) (w 0x11e3698027003e 0xc144d7802912b5 0x7c74287a916be 0x1fea023c02b008e))) (q (q (w 0x11c4ae801f0052 0x7c0d38c7d01d6 0x199c0154047804e 0x23ca023c0470057) (w 0x11c38982530a3e 0x11e3668027003e 0x247c28f85250c15 0x106421b82108103)) (q (w 0x39ec41d810b02fa 0x4fc00486cd137a 0x11c00f86770da6 0x1b344de80af004e) (w 0x7e09f82530da6 0xe00180130c15 0x1b1c015801f14a9 0x7e000876a8027)))))) (q (q (q (q (q (w 0x27c2013c2c91325 0x6d4032402b8fb6 0x19633089da808f 0x261a012c02512dd) (w 0xd545a94095855a 0x126204cc6df0292 0x20bc3b48165007e 0x9a444b403f8dca)) (q (w 0x36e265819e815f 0xbf42538593039d 0x68404840eb8702 0xc7425a80ba8123) (w 0x1c82085c06d03e6 0x3ec435c800d04c6 0x2344e2412b9cba 0xfc090829c811b))) (q (q (w 0x1fba090c16502d6 0x1cc026413f82ba 0x96c026cce100c2 0x36c026414981b6) (w 0x31601980c4809b 0x56e4ae82d912e9 0xe1c376827707b5 0x57664e87030712)) (q (w 0x1cb41f486fb104d 0x59e009859b077a 0x14340c08023118d 0x14244e6417382e6) (w 0x5ec009824482fb 0x1b943198a008303 0x35c015813f0052 0x22542bc8f6f004a)))) (q (q (q (w 0x4c0be84f502e6 0x14cc37241858b06 0xaa0cfc5f10cba 0xa4500819f180a) (w 0x4c0cb818509ea 0xde40258968833f 0xef42998e4b1972 0x1e1c03e87ab025a)) (q (w 0x1b9441787690636 0x67c0148a010bfa 0x12e0b98895030a 0x13d4025810f0049) (w 0x1a203ec013030a 0x1974168868b1b5a 0x2804651831b11ce 0x28cc40e807d0052))) (q (q (w 0x209441587bb15d6 0xac09f86e5105e 0x12c01280d7000e 0x26a42db818509ea) (w 0x13d4195404b8026 0x4c0be804b130e 0x1a60da817a8097 0x205a03ece351bb1)) (q (w 0x4fe00981970392 0xff427b853b08ed 0x9c261417d86da 0x18b442888e70962) (w 0x1c18d84611d16 0x2094519882f0f76 0x1974372882b103a 0x16043d741858026))))) (q (q (q (q (w 0x69e009847c833f 0x1394156831b02cd 0x59e01189c90dc6 0xa5400082931a39) (w 0x61c006421182d2 0x81c108806301ba 0x6b403d809b10ba 0x8bc4448231049e)) (q (w 0xac2d98c050c0e 0x7a429887bd02fa 0x232c0b381a71156 0x1eec4c6808d10f6) (w 0x28cc41787870ed2 0x1b944168a81104a 0x4fc01489c90bfa 0x12c0118509110a))) (q (q (w 0x2e0a031c01302e6 0x2f8402b856f0bc2 0x21740b2811b0062 0x22ac03d806103d2) (w 0x8c412780e10202 0xd8c1a783cf04e6 0x35c0158185055a 0x1e1c3b484e50b6e)) (q (w 0x1b944128a33105e 0x4fc01489c90bfa 0x12c0118509110a 0x92014c01302e6) (w 0xa6284802900c6 0x142401480d9137d 0x4c002804b0046 0xd8c127800a8053)))) (q (q (q (w 0x3043e7400b8026 0x7d44d289f7042e 0x147c014402b8af2 0x4c39f8ba28053) (w 0x9cc2e681528063 0x12e00987e3069e 0x5ea02bc8c71109 0x11ec2e04063920e)) (q (w 0xa6360802880f7 0x12046c0130b51 0x1628f80130052 0xdac0ef81b902f5) (w 0x4c03a80f3012e 0xa408480608053 0x15a014c0130332 0x1d600280ff0a2a))) (q (q (w 0x30f204bc005184d 0x21434740c1800a 0x144088013000a 0x15f42ce82ca81b3) (w 0x261206ec65d08ee 0x397207fc893010a 0x4c0cb81c708f6 0x235a084c005184e)) (q (w 0xef43728f370976 0x7bc7ad8642827f 0xa243888ae105d6 0x235c37c8b3304ae) (w 0x15e430c813f0bea 0x1b044798645077a 0x14099800509ea 0xa2084c0750212))))))) (q (q (q (q (q (q (w 0x13d400288f30392 0xa63608013032e 0x17f446b8607027d 0x1b04479858b0322) (w 0x4cc2bc84f5000a 0x166c084872d0052 0x3bc00283df00ea 0x58403d402980ea)) (q (w 0xa1203dc013032e 0xa603a80050052 0x4c01480ff01b2 0x287408d82248053) (w 0x38429f8cb10ade 0x1aec35c820b0e06 0x397400b86ad0d66 0x1b041de89bd147e))) (q (q (w 0x7d400285b7135a 0x4c0e381970cee 0xa400281330d8a 0x1d67b78132802f) (w 0x9f406cc0730345 0x99442d80ad09a6 0x384076824b031e 0x327437688a70412)) (q (w 0x4c002818d0e06 0x1be405e800c815b 0xb8c2fa89b30342 0xef44da80ad1152) (w 0x16dc3608a3f137a 0x1443d88c90cee 0x1eec633815a815b 0x5bc32d882f0842)))) (q (q (q (w 0x26cc2fa81950dca 0x15bc43d88c90342 0x26b4056853f1962 0x7d403a801707be) (w 0x2f60148005077a 0x1be433581810019 0x16cc36d86030702 0x22a417185f51366)) (q (w 0x26f405680bd00a2 0x5c4d689b50d82 0x4c014800500ea 0x5e00281330d8a) (w 0x43400685930465 0x39d42d886ab0ca2 0x158c26e8701096e 0x78413740518026))) (q (q (w 0x26cc2d988c51756 0x22a417185e90be2 0x166c1ef872d00a2 0x1b044de89b9136a) (w 0x65c002887b1192 0xbdc03140ad8026 0x319c054827b005e 0x540fd826301b6)) (q (w 0x65c26e81630ad6 0x26ca00ac013010e 0x5fc17182fd0be2 0x216c2b780151152) (w 0x2b429f80cd1962 0x26e44da81f50b36 0x232436089bd077a 0x852017c00510f6))))) (q (q (q (q (w 0x26b44dc802f0bfa 0x4cc36281f5000a 0x140148075002e 0x218c00285f6802f) (w 0x12ba017c00512ea 0x40e400084b90ae6 0xba031cbc91702 0x182017c0170d8a)) (q (w 0x1d600987e906ce 0xfc40fe81eb022d 0x140d6817b036a 0xd341a8822b02ae) (w 0x2b600981970412 0x11ec05681c90155 0x21ec464819710c6 0x3412055c013000a))) (q (q (w 0xc7481c8b8116c2 0x9d402640ad8026 0x7f405ec4dd029a 0x107407240db8142) (w 0x26b4096857902e2 0x216c029806101b6 0x1da44da8bc9015a 0x209450b882f0f0e)) (q (w 0x17f4372882d1502 0x3c0c686f31372 0x4c43d88c903fa 0x18405080bc815b) (w 0x4c0fe800f00a6 0x2b40f9885b125a 0x25c055887b1192 0x14e29f800512ea)))) (q (q (q (w 0x222404d87d30405 0x81c44c849d0cde 0x231417e822f0c0e 0x216c4d685b30702) (w 0x37403181411366 0x7a42a1854d0f7a 0x26d42db80531152 0x1da4412887b1192)) (q (w 0x20744168a81105e 0x2ac2fe86e51056 0x25d404b86f31372 0xa4002802f002e) (w 0x102029c01307fa 0x158c02640418026 0x10412d801309ba 0x38c68a404d840e))) (q (q (w 0x168c2b980010e6a 0x7a429887bd1792 0x4644d6804d1152 0x25c0298ff510b6) (w 0x20bc41687691502 0x232405585fd0dca 0x26d44dc897510f6 0xbc00b800507fa)) (q (w 0x18a000c6c50052 0x15142a081f301f2 0x3cc03d8068802f 0x9041048079069a) (w 0xbe00981c9032e 0x600280010265 0x151c50186450499 0x65c00289bb0a7e)))))) (q (q (q (q (q (w 0x1d2029c013038e 0x65c0df80f300f2 0x2362031c013038e 0x397435c822d0452) (w 0xcc50189cb0c8a 0x14c03189850182 0x144dd8197038e 0x362029c01313fe)) (q (w 0x21ac19780a31a86 0x92c030818f04ca 0x229c104867d01c2 0x3d6c3818c9d077a) (w 0x151c50186450fd2 0x4c00289bb0a7e 0x1a600080c080c7 0x12cc1818459031d))) (q (q (w 0x9f43498d4880eb 0x312413180a90952 0x1d4435902900ce 0x168c2d3856f0afa) (w 0x26ec1de8cb713ee 0x3d6c6a181f5000a 0x92411e40678c8a 0x1eac3b48aa31792)) (q (w 0x19c3ff848d0f76 0x26ec04889ef04be 0x8b446c81f513ee 0x280c4e587e9000a) (w 0x26ec03180690066 0x25b402989ff000a 0x4c000802907fa 0x143d189ba80a7)))) (q (q (q (w 0x2614069800100c7 0x14e00089ff00a6 0x191426086b90451 0x65c3658a0300cf) (w 0x19cc4e580051376 0x1a600989ff0c32 0x33c0bc806b003d 0x322c5d8805f0726)) (q (w 0x33bc23a846f033a 0x8b42d185a70afa 0x63c0f48cb70a92 0x32e415c401f877a) (w 0x1eec3d587691462 0x1a400f87ff091a 0x23641de81e913ee 0x144dd8549045a))) (q (q (w 0x27fc0698062803f 0xff44b6801f130a 0x55c0298f7f116e 0x400289bb0052) (w 0x384092849a803f 0x280c02885b111b2 0x166c396853f0a8e 0x26ec4c28f6f1396)) (q (w 0x52029c013000a 0x65c02890290b22 0x236443587a30026 0x65c029822d019a) (w 0x272c2cd86770e5a 0x144dd83bd1ede 0x6ba00ac013130a 0x844748e230e82))))) (q (q (q (q (w 0x47c094806f091a 0x15240fa820102d6 0x1ffc47481ae8043 0x843b387690f72) (w 0x12b4128402183ea 0x3dfc2a480cd0042 0xef465b8015116e 0x26ec0ab898503ea)) (q (w 0x87a00ac9f7000a 0x29cc711840b08f6 0x15244358ff50fea 0x26ec01788b7014a) (w 0x7240cb8677000a 0xa41fe80150026 0x5600f800112da 0x32e422b80f90ef9))) (q (q (w 0x28645198b9f1502 0x1ec43da87b9007a 0xef45518cb70482 0x26ec1fe81f50636) (w 0x7c33b89f7000a 0x4c000896d0052 0x16040088a0c8043 0xbb47b4405183ba)) (q (w 0x62c439803d013e 0x1d3c05d80b90116 0x15f43c68a330eaa 0x15042a2875f0eca) (w 0x1fc81c903d0a7e 0x7cc036831d096a 0x158c020804d10d6 0x26ec02888d909ba)))) (q (q (q (w 0x4c33b89f7000a 0x1dbc0bb8772807b 0x4465b8c991856 0x7741e482210b02) (w 0x1fe400b4011824a 0x42c3a98755173e 0x5e29f818b0116 0xaac12c823b0519)) (q (w 0x62c6998489013e 0x1ccc04587770e9e 0x2f2405d80b90d42 0x1ffc3b487870eae) (w 0xc7425a80171fea 0x13443581f300da 0x236426e85630082 0x38407880e70022))) (q (q (w 0x272c0108985007a 0xff42db80331406 0x25b44fb80051376 0xa400a801f0cee) (w 0x304009818d0002 0x164411940118002 0x4c2e188990822 0x1402889ba802f)) (q (w 0x14c41ff402193ee 0x2a0422b8e2301f2 0x1ee45198a73173e 0x32dc3d887b30f6a) (w 0xc6c0f483bd1546 0x22dc4fb85b7130a 0x25b400f80150022 0x400289bb0052))))))))) (q (q (q (q (q (q (q (q (w 0x364c2208504807b 0x197412f83e30236 0xd4400b860713de 0x19dc35886bb0d7a) (w 0x272c0f482090026 0x22dc2a4802111b2 0x55c00289bb1efe 0x37c0bd40178026)) (q (w 0x15bc0e780a70142 0x3ac4f7865d1b32 0x92c12781ad028e 0x272c01e8207002e) (w 0x7a433b80331406 0x8446c807f10d6 0x447bf88b70a92 0x540ab80051376))) (q (q (w 0xff4014896d003e 0x26ec36580130002 0x7e2000c001000a 0x42fc800101fa) (w 0x144c0e880708023 0x1b8c00283e712ea 0x144c03840158262 0x25ba00ac0150066)) (q (w 0x40028015121e 0x1428540158022 0x4c4365800512ea 0x5c0028b7a802f) (w 0x560088001002a 0x26b200bc0130075 0x44289800503a2 0x1b2c038401f8002)))) (q (q (q (w 0x144c00f8f6f0043 0x1c200fc0010022 0x3dbc4e140298066 0x40048513003e) (w 0x1b2c014401f8022 0x245201ec5130077 0x7e0008005003e 0x26b445481150785)) (q (w 0x65c0188513005e 0x19dc0028c2d0382 0x26b2017c0130012 0x141f3851306ee) (w 0x144ba802f0dc6 0x4400a801f007a 0x1448a40118002 0x822000c0010022))) (q (q (w 0x4c10540118026 0x7e0098878802b 0x442017c0130455 0x4c08040318026) (w 0x1360098112807b 0xd32028c0130485 0x4c12540538026 0x18e009824e80bf)) (q (w 0x156a034c01306c5 0x4c1a7406f8026 0x1ee00985cc80eb 0xdc203fc01306d5) (w 0x4c229408b8026 0x25e00985628123 0x86204dc0130b19 0x4c1d8409f8026))))) (q (q (q (q (w 0x28e0098d048143 0x184a052c0130bc9 0x4c33e40a78026 0x2ae00986fa8153) (w 0x2d2056c01309e1 0x4c13340b58026 0x2ee00987808173 0x22ba05ec0130501)) (q (w 0x4c13940c18026 0x33e00980d6819b 0x105a069c0130335 0x4c40340d78026) (w 0x36e00983ce81b3 0x43206ec013062d 0x4c04240df8026 0x38e00981d8810b))) (q (q (w 0x1a007c013001d 0x4c0d940078026 0x3ae00981b681cf 0x3ea076c013021d) (w 0x4c0d540ef8026 0x23e009808e81e3 0x8fa079c013048d 0x4c0a140f98026)) (q (w 0x400288d28027 0x1fc17b817a81f7 0x1c646a48aed025e 0x3ec28989d880ff) (w 0x43e840fb8002 0x3ec00089bf000a 0x204207dc50f0003 0x26b449580050a4e)))) (q (q (q (w 0x3ec00086c5000a 0x3fe002836e81fb 0x1b2c47980291121 0x3f407f800501f6) (w 0x6944e540018002 0x2c600280b081fb 0x3ec4ae88b512bd 0x3b4000c001000a)) (q (w 0x3ee61389ba81db 0x23240ae853f0031 0x184034805f04aa 0x2d433a80ef01d6) (w 0x1b7c27a800707be 0x6600289af0002 0xdc7ad80cb022d 0x1864690812b026a))) (q (q (w 0x126468a803f00d6 0x1441b6801501c2 0x3b42fa898909ea 0x220c00080cf1366) (w 0x34a201bc0051192 0x11842eb863d084e 0x134c30c86a30cb6 0xa3c183831910b6)) (q (w 0x17c67380af04ae 0x13d411380510462 0x144d980ed0bea 0x232401b8001019e) (w 0x7143c38aeb1466 0x220c372882f104a 0x89c00389af0032 0x3b42fa898909ea)))))) (q (q (q (q (q (w 0x406780051366 0x26e42db8a3f0a1e 0x26ea00cc005137a 0x1b7c4dc80191bee) (w 0x6600289bd0002 0x29b4473802702e9 0x2074651862d08c2 0x209441587bb1466)) (q (w 0xc6c00385b7105e 0x197407680010be6 0x17cc4dd86e5006f 0x33c00289b30032) (w 0x6628980ed0002 0xfe379800501f5 0x1b1400cc5130032 0x9a428088d880d7))) (q (q (w 0x22dc2a4806900be 0x6436f80bb0026 0x992009c9d90002 0xd2c006853f0cda) (w 0x21ac32d902901e6 0x3b418383190d46 0x18643228001000e 0xa0c6a185810782)) (q (w 0x4740ff40af8b6e 0x1ee43318b9f1502 0x16047078b3f0f6a 0x140205ac3c1196e) (w 0x2d405788b70a92 0x13d4113800701da 0x33c4f789a50032 0x186403340af8002)))) (q (q (q (w 0x3d4692817a80cf 0x25e028809700c2 0x19c02f8269070d 0x14405788d9029e) (w 0x224c4ec80010dbe 0x1ac4ff8a030026 0x1c54a40138a1e 0x33c4f7865d0636)) (q (w 0x21aa02fc0ed0002 0x25c5a180df002e 0x28416382d1059a 0x17cc50184f5044e) (w 0x3b400080cf13de 0x16c6cc4017831a 0x22dc2a48e351bae 0x13d41138007002e))) (q (q (w 0x23642f989a50032 0x276406a8893167e 0x27bc32e80ed0636 0xefc1d98001019e) (w 0x4c035805f076e 0x3b42f98da0802f 0x5c651405b8cba 0xecc44b825700b6)) (q (w 0x2364003805100be 0x3b418d89d9167e 0x406789ef0cba 0x4e287801300d6) (w 0x4e00986cb0031 0x4a00bc0a704d1 0x17d41e640138a26 0xcc0828891136a))))) (q (q (q (q (w 0x3b4067800511e6 0x6c4000805710fe 0x1b0409b40198026 0x2f544218a810246) (w 0x15c2bd8007000a 0x6400981b10002 0x6445a891a8033 0x660098057000a)) (q (w 0x23cc019807f1371 0x640098057000a 0x220c0aa83608033 0x15c0038051000a) (w 0x15c45a80010026 0x2a4a00cc0190026 0x40098057000e 0x6607680190636))) (q (q (w 0x6416780130801 0x6463680050026 0x1da4593805880af 0x32c4422883f0a96) (w 0x39ec38f8c79135e 0x26b44dc85891bd2 0x33c00289b51366 0x1b6400c8013000e)) (q (w 0xec1e0800100ae 0x3f201dc0570026 0xec18d8afd05ea 0x4c00080070782) (w 0x15c37180ed0032 0xee00980b08033 0x5e000801700dd 0x144d680210075)))) (q (q (q (w 0x10c49140218026 0x10e519857902e2 0x3e94130829b0ab9 0x15e38c8d490002) (w 0x81402b80a70171 0x18b40dd8043135e 0x209441687bb1502 0x2ec45486e5105e)) (q (w 0x26e44da8021000e 0x33c4d980ed0bea 0x1400c88c9027a 0x4dc4418c270002) (w 0x842a9887f000a 0xa5403681588087 0x1a8c118830704fa 0x1acc376865b0982))) (q (q (w 0x3b400287030e12 0x169429f84ab0c32 0x1e1c0038579013a 0x2a044128a33105e) (w 0x17d400986e5105a 0x406780051366 0x3dc090405781da 0x11841f581cd0f1e)) (q (w 0x196c183827d0376 0x2bb409788a91a92 0x15c4d78a570e32 0x26e44da88f3147e) (w 0x209451985b71312 0x1da411c87bb0c5a 0x26cc2fa86e5105e 0x1400989bb019e))))))) (q (q (q (q (q (q (w 0x10c00080070042 0x842a9803f01da 0x2a42168dc68027 0x5144d780610af2) (w 0x39ec38f811b0296 0x26e44648de9002e 0x640038051000a 0x400986d90042)) (q (w 0xda009c021116a 0x17cc37280130d82 0x33c00289b31376 0x154c00980ed0002) (w 0x346c52f40138076 0x46c48d8021000e 0x514030809101c2 0x6446480170296))) (q (q (w 0x40098051000a 0x1a2009c021116a 0x27c0a8806100c6 0x33406e80990dbe) (w 0x1440028975135a 0x22a00bc0130002 0x33436f809f02a2 0x436289851396)) (q (w 0x309a00cc0170026 0x1446040038006 0x8600083cb0026 0x8423b85790005) (w 0x26cc2fa86e5104a 0x427a8013019e 0x1b1400c800501da 0x26ec45a80188007)))) (q (q (q (w 0x2022001c0050006 0x664ba8983015a 0x4c4bb85130005 0x4c0028975116a) (w 0x1f8c0058070800b 0x1b2c0008003000a 0x214025400b802e 0x13d400280030002)) (q (w 0x1b0c4dd40018016 0x163608cec8007 0x294030400b8002 0x466b40138182) (w 0xf40268060802f 0x13407180148043 0xe0c0f68012806f 0xee02880f104d2))) (q (q (w 0x16941f480b702d1 0x35745aa87b10ebe 0x195a01ec1f5077a 0x438087030e36) (w 0x6a407381f6807f 0x6fc38d83f28087 0xbe071802e8097 0x77c09d405780c2)) (q (w 0x39c0f8405980f2 0xba02dc3d3035a 0x15a017c061009a 0xc400f404d8182) (w 0xbe060802e803f 0x15e03c81e30275 0x6fc025807700b5 0x1934558801080b7))))) (q (q (q (q (w 0x1c6c02581ad01ce 0x14c02c817a8023 0x23400f804d01ce 0x14fc1a5401f8062) (w 0x1a9c17c865b04de 0x21c26983dd006a 0x1c6c0df810700ee 0x12e02583b30022)) (q (w 0x1552026c00109fd 0x16600089e5106a 0x17e01185211125 0x1640fc80330006) (w 0x5c02c86c9002e 0x1b24362809480c3 0x1840e8897b130a 0x18e000801709ea))) (q (q (w 0x23c0bd80530179 0x27bc04481cb03ce 0x14e00b80630046 0x224a031c0011949) (w 0x7e4031802300a6 0x27fa029c0170066 0x5c0fc80530b16 0x14e00b80590d92)) (q (w 0xcc27a8f6f0129 0x1074247879680b3 0x28bc2d283231d7e 0xf416482e716aa) (w 0xa5c1de81f502da 0x15e44fb898507b2 0xf6096836d07fa 0x14c01e86c100b1)))) (q (q (q (w 0x44d5403d802e 0xd2029c0010166 0xbc38180790d32 0xba031c0770306) (w 0x18c0ea803500f2 0x2e427a889100ee 0x7b4017406781e2 0x35d429f806680d7)) (q (w 0x7d401d88d9024e 0x13d4448806b130a 0x1bb4031403b802e 0x1124279406382f6) (w 0x1e4022802109b6 0x1dc03181d5006a 0x18243f985a30a7e 0x26140fa85790076))) (q (q (w 0x1ac028803701e2 0x25b400b84f51122 0xf402989ff1406 0x1b04010c01700c2) (w 0x86000802119da 0x74452a40378a3e 0x1b8c01b83e712ea 0x5c27a80210052)) (q (w 0x257436c80828077 0xec01b88f31372 0x8400b84f50052 0x8401b804c8043) (w 0xde02f81f88043 0x64c45b403b802e 0x19cc1de87b10ebe 0x280c6ae81a703ea)))))) (q (q (q (q (q (w 0xf602c812d130a 0xcc072840d0f9d 0x13aa022c1f51d7e 0x318456e40538002) (w 0x3b2c224865b1a7e 0x39240068d4311da 0x15a432682351eb6 0x1fac1ca886a80b3)) (q (w 0x108425184f91166 0x192c34c8451001a 0x23b46ef8e491a86 0x1641078039005a) (w 0x15a405580230af2 0x2c4414840598002 0x138c03687d904ae 0x9c40508e4910d6))) (q (q (w 0x3dec15982c70c9a 0x15a40c689f7041e 0x402880150462 0x10840518a1280bf) (w 0x21ac228806d0c5e 0xb46ef81fb1a86 0x17c00d803901f2 0xf041df83b711b2)) (q (w 0x269401980590766 0x8c4f285ef0b92 0x6342bc81f50092 0x14400a82310ad2) (w 0x23b4724401b8002 0x15a400d8695088e 0x34fc435401b8156 0x32c40068449071a)))) (q (q (q (w 0x8d438186eb11da 0x27dc2bc81f50c9a 0xaa024c023134a 0x29bc22884210836) (w 0xe40168ddf1a86 0x7d42bc8049041e 0x8c4f285ef0b92 0x111c476402b8002)) (q (w 0x1c0c34a8700805b 0x24841ae402d805a 0x7d42bc8311074e 0xae016802a8093) (w 0x2d741a5839d1e7d 0x7d4015853f005b 0x27dc0248579042e 0x1e2a015c023134a))) (q (q (w 0xac02cc3bf076e 0x22dc10b80150092 0x27dc4d285790036 0x2b7200dc0510046) (w 0xe745fc878b0612 0x15e42a689210a86 0x7d42bc802d03ea 0x85c02480590092)) (q (w 0x15e400d8031116e 0x6e01189f7134a 0x377c3258d670125 0xe406b8e491d7a) (w 0x183436e820f04da 0x402880150ad2 0x359c14c800c802b 0x3d6c72486b30d6a))))) (q (q (q (q (w 0x1b742b480150c9a 0x2a0464b8044801b 0x1ee42b08a33173e 0x1e2c31687b10f6a) (w 0x7d42bc892514ce 0x85c02480590092 0x564fb89a50af2 0xc400d800d13dd)) (q (w 0x5c0118015116e 0x5c029802312da 0x26140118986801b 0x3401189fe8037) (w 0xec01e801b00a6 0x22ea006c021002e 0xcc00688f30006 0x2c000801709ea))) (q (q (w 0x2572006c51f0007 0x188c48d8c7d03a2 0xa41f389b91cf6 0x3402686e309ea) (w 0x3400c80170006 0x31444940038006 0x34c025821a801b 0x21400b857900b6)) (q (w 0x862cf8a028033 0x86c02b81070031 0x34c008802f120a 0x7c0df80210e36) (w 0x5c042800d09ea 0x6638d80aa8023 0x7e50185d513e1 0x11b444f80e90445)))) (q (q (q (w 0x1fcc0f4812d124a 0x17bc12f88d50e8a 0x27dc4f288b713de 0x15e400f80230032) (w 0x4042800d025a 0x236412e886a8033 0x1d7c3bf80530046 0x28e400c860d15fe)) (q (w 0x2140068579025a 0x7e012896c8033 0x280c06c84ed00e9 0x4400c801f0796) (w 0x5c00184f504f2 0x263a008c001000a 0x4414280198002 0xe0018131002e))) (q (q (w 0x5c0fc802302bd 0xf6425082968023 0xc00b857903ea 0x6c0088025877a) (w 0x5c0198ca5002e 0x23944f3402b8002 0x1f2016c00113ca 0x1f3429f826f05c2)) (q (w 0x1ec43f9875b0b46 0x298c23b82870962 0xe607880070af2 0xbcc17f8bdf018d) (w 0x21ac29f84ab04de 0x39bc2d185a5043a 0x32474b87f304d2 0x27dc45b803913de)))))))) (q (q (q (q (q (w 0x2ac03580f1134a 0x440ab80530046 0xc33b872d0af2 0x6c003802d00a2) (w 0x5c27a802b003e 0x2ac00a88b68023 0x4401b80530046 0xc33b872d0036)) (q (w 0x5c0198ca5002e 0x147c005c00b0002 0x25d40128a548023 0x13d400586e30052) (w 0xd200ac011002e 0x395c13281db03ae 0x21c2d184510a7e 0x12ac210885b0fe6))) (q (q (w 0x298c061902508ee 0x544ae80f1000e 0x25d447985790386 0x17ac33b8009185a) (w 0x1b8c01483e71362 0x5c27a80030016 0x28200ac0010022 0xedc65180bf004e)) (q (w 0x1ec43f98819077e 0x1c02e847715ba 0x540c8831b12ba 0x26241f38c2d0bd6) (w 0xa44ba89b1136a 0x19dc00b857909ea 0x2c37180090006 0x132003c0010022)))) (q (q (q (w 0xfa003c0070022 0xf0c22d86ed0a7e 0x10c32d8e91008e 0x74c03c81e5006a) (w 0x19dc0c489ef03c6 0x8c0d388b7005e 0x3845f288d88017 0x7c035807511a2)) (q (w 0xbc45b81e90016 0x340108023034e 0x214001801709ea 0x40a005c51f000e) (w 0x1d7c3f98bc9003a 0x4b42bc8925176e 0x460f4836d07fa 0x104007884d0291))) (q (q (w 0x4445b80310ad2 0x236410389f70cee 0x1c14011886b1472 0xc0298579025a) (w 0x1c042800d0016 0x13bc228400f802e 0x169443584ab00e6 0x84c21087f31cde)) (q (w 0x15e42e480c308ee 0x242a008c0010cee 0x14fc0cf81bd07de 0x2bfc6ba88d90fe6) (w 0xf4408d804f00aa 0x1442bc88f11886 0x444f7401580d2 0x7a415982d3002a))))) (q (q (q (w 0x29400988b7041e 0x84011806900ea 0x3c00f805101b6 0x5c27a800d005a) (w 0x2c00380850006 0x4002851f0002 0x34410640058a3e 0x1d403d8c6f022e)) (q (w 0xddc09c895d00a2 0x1c5c04d8ba30386 0x644dd83e70012 0x13d401988f31106) (w 0x2140018677002e 0x13fc0008005000e 0x202001c001000a 0x5c03289d909ea))) (w 0xc4e786c90006 0x1d7428c80038002 0x149400140018002 0x2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h58 h59 h63 h64 h92 h94 h100 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692073 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z808,Z4163,Z808,Z808⟩,(R u37 (R u1 Z1672 1) 37),(R Z2671 u36 36)⟩,⟨⟨(R u100 Z183 100),Z3927,(R u100 Z183 100),(R u100 Z183 100)⟩,Z984,(R u101 Z1939 101),Z2875⟩,⟨⟨Z495,Z4001,Z495,Z495⟩,(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z650,Z4074,Z650,Z650⟩,Z1386,(R u63 Z2392 63),Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,Z829,Z1765,(R u100 Z2689 100)⟩,⟨⟨Z331,Z3945,Z331,Z331⟩,(R Z1037 u92 92),(R u101 Z1996 101),Z2907⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1203,(R u108 (R u100 Z2264 100) 108),Z3308⟩,⟨⟨Z706,Z4095,Z706,Z706⟩,Z1511,(R Z2457 u44 44),Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,(R u108 (R u100 Z1852 100) 108),Z2767⟩,⟨⟨Z401,Z3964,Z401,Z401⟩,(R u85 Z1069 85),Z2045,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z546,Z4037,Z546,Z546⟩,Z1227,Z2330,Z3331⟩,⟨⟨Z761,Z4125,Z761,Z761⟩,(R u63 Z1563 63),(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,Z946,(R u101 Z1892 101),(R u63 Z2815 63)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,Z1129,(R u121 Z2109 121),(R Z3050 u127 127)⟩,⟨⟨(R Z586 u28 28),Z4056,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1322,Z2369,Z3433⟩,⟨⟨Z786,Z4143,Z786,Z786⟩,Z1608,Z2643,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,(R u101 (R u65 Z1704 65) 101),Z2677⟩,⟨⟨(R u100 Z187 100),Z3932,(R u100 Z187 100),(R u100 Z187 100)⟩,Z996,Z1958,(R Z2883 u64 64)⟩,⟨⟨Z499,Z4005,Z499,Z499⟩,Z1187,(R u108 (R u100 Z2251 100) 108),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4081,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1391 u92 92),(R u63 Z2401 63),Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1788 u36 36),(R u100 Z2693 100)⟩,⟨⟨Z335,Z3950,Z335,Z335⟩,(R Z1041 u92 92),Z2009,Z2911⟩,⟨⟨Z520,Z4024,Z520,Z520⟩,Z1215,(R u108 Z2268 108),(R Z3313 u127 127)⟩,⟨⟨(R Z718 u94 94),Z4099,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1515,Z2464,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,(R u108 (R u100 Z1859 100) 108),Z2792⟩,⟨⟨Z405,Z3970,Z405,Z405⟩,(R u21 Z1078 21),(R u100 Z2049 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,Z1231,Z2342,Z3339⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,(R u63 Z1572 63),Z2594,Z3651⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,Z962,(R u101 Z1898 101),Z2838⟩,⟨⟨Z470,Z3987,Z470,Z470⟩,(R u21 Z1141 21),(R u108 Z2147 108),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4060,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1339 u94 94) u122 122),Z2374,Z3439⟩,⟨⟨Z790,Z4148,Z790,Z790⟩,(R (R Z1631 u28 28) u64 64),Z2647,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,(R u100 Z1750 100),(R u100 Z2681 100)⟩,⟨⟨Z288,Z3936,Z288,Z288⟩,(R Z1013 u28 28),(R u37 Z1962 37),Z2889⟩,⟨⟨Z504,Z4009,Z504,Z504⟩,Z1193,(R u108 Z2255 108),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z683,Z4085,Z683,Z683⟩,(R u21 Z1449 21),Z2421,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u100 Z1799 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z3954,Z346,Z346⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u121 Z2938 121)⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,Z1219,(R u37 Z2278 37),Z3318⟩,⟨⟨(R Z723 u94 94),Z4116,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1525,Z2485,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,Z930,(R u100 Z1867 100),Z2796⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),(R u100 Z2055 100),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z558,Z4046,Z558,Z558⟩,(R u121 Z1271 121),Z2354,Z3390⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1585,(R (R Z2615 u49 49) u59 59),Z3666⟩⟩,⟨⟨⟨Z173,Z3919,Z173,Z173⟩,Z970,(R u37 Z1907 37),(R Z2853 u127 127)⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,(R u85 Z1156 85),Z2161,(R Z3155 u127 127)⟩,⟨⟨(R u108 Z604 108),Z4065,(R u108 Z604 108),(R u108 Z604 108)⟩,(R (R Z1362 u25 25) u28 28),Z2383,Z3454⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,(R (R Z1653 u92 92) u94 94),Z2652,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z823,(R u100 Z1754 100),(R u100 Z2685 100)⟩,⟨⟨(R Z297 u69 69),Z3941,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1021,(R u37 Z1972 37),Z2900⟩,⟨⟨Z509,Z4013,Z509,Z509⟩,Z1199,(R u108 (R u100 Z2260 100) 108),Z3304⟩,⟨⟨Z690,Z4089,Z690,Z690⟩,(R Z1496 u94 94),(R Z2433 u127 127),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z378,Z3959,Z378,Z378⟩,(R u85 Z1064 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1223,(R u101 Z2317 101),Z3323⟩,⟨⟨Z749,Z4120,Z749,Z749⟩,Z1558,Z2574,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,Z941,(R u37 (R Z1888 u5 5) 37),Z2803⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨Z566,Z4051,Z566,Z566⟩,Z1282,Z2362,Z3412⟩,⟨⟨Z781,Z4138,Z781,Z781⟩,(R Z1601 u127 127),Z2630,Z3690⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3923,(R u100 Z177 100),(R u100 Z177 100)⟩,Z980,(R u101 Z1934 101),Z2862⟩,⟨⟨Z484,Z3997,Z484,Z484⟩,(R u85 Z1166 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3192⟩,⟨⟨(R Z644 u5 5),Z4070,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1366 u28 28) u59 59),(R u63 Z2388 63),Z3501⟩,⟨⟨Z804,Z4157,Z804,Z804⟩,(R Z1657 u92 92),Z2660,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,Z4165,Z809,Z809⟩,(R u101 (R u65 Z1692 65) 101),Z2674⟩,⟨⟨Z184,Z3929,Z184,Z184⟩,Z985,(R u101 Z1940 101),Z2878⟩,⟨⟨Z496,Z4002,Z496,Z496⟩,(R u85 Z1171 85),(R u108 Z2201 108),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z651,Z4075,Z651,Z651⟩,(R Z1388 u92 92),(R u63 Z2394 63),Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,Z830,Z1782,(R u100 Z2690 100)⟩,⟨⟨Z332,Z3946,Z332,Z332⟩,Z1038,(R u101 Z1997 101),Z2908⟩,⟨⟨Z517,Z4020,Z517,Z517⟩,Z1205,(R u108 Z2265 108),Z3309⟩,⟨⟨Z708,Z4096,Z708,Z708⟩,Z1512,(R (R Z2458 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,(R u108 (R u100 Z1853 100) 108),Z2778⟩,⟨⟨Z402,Z3965,Z402,Z402⟩,(R u85 Z1073 85),Z2046,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z548,Z4039,Z548,Z548⟩,Z1228,Z2333,Z3333⟩,⟨⟨Z766,Z4126,Z766,Z766⟩,(R u63 Z1566 63),(R Z2591 u122 122),Z3642⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z954,(R u101 Z1894 101),(R u63 Z2823 63)⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u21 Z1130 21),Z2112,Z3052⟩,⟨⟨(R Z587 u44 44),Z4057,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2371,Z3434⟩,⟨⟨Z787,Z4144,Z787,Z787⟩,(R (R Z1628 u28 28) u64 64),Z2644,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,Z813,Z1712,Z2678⟩,⟨⟨Z247,Z3933,Z247,Z247⟩,Z999,(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨Z501,Z4006,Z501,Z501⟩,Z1189,(R u108 Z2252 108),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4082,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1392 u92 92),Z2412,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1796 100),Z2695⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,(R u21 Z1044 21),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z521,Z4025,Z521,Z521⟩,Z1216,(R u108 (R u100 Z2269 100) 108),(R Z3314 u127 127)⟩,⟨⟨(R Z720 u94 94),Z4100,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1516,(R u108 Z2467 108),Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,(R u108 (R u100 Z1861 100) 108),Z2793⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,(R u21 Z1080 21),(R u100 Z2050 100),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,Z1232,Z2343,Z3341⟩,⟨⟨Z773,Z4130,Z773,Z773⟩,Z1580,Z2600,Z3661⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,Z967,(R u101 Z1901 101),Z2839⟩,⟨⟨Z471,Z3988,Z471,Z471⟩,(R u21 Z1142 21),(R u108 Z2154 108),(R u121 Z3137 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4061,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2375,Z3445⟩,⟨⟨Z791,Z4149,Z791,Z791⟩,(R (R Z1632 u28 28) u64 64),Z2648,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z819,(R u100 Z1751 100),Z2682⟩,⟨⟨Z289,Z3937,Z289,Z289⟩,(R Z1014 u28 28),(R u37 Z1969 37),Z2894⟩,⟨⟨Z505,Z4010,Z505,Z505⟩,Z1195,(R u108 (R u100 Z2257 100) 108),Z3301⟩,⟨⟨Z684,Z4086,Z684,Z684⟩,(R u21 Z1455 21),Z2426,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,Z3956,Z353,Z353⟩,(R u85 Z1060 85),Z2026,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4029,Z532,Z532⟩,Z1220,(R u37 Z2285 37),Z3319⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,Z1553,(R u121 Z2516 121),Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z932,(R u37 Z1873 37),Z2797⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),(R u100 Z2056 100),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,(R u121 Z1274 121),Z2358,Z3394⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1587,(R (R Z2616 u49 49) u59 59),Z3668⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3920,(R u100 Z174 100),(R u100 Z174 100)⟩,Z971,(R u37 Z1908 37),(R Z2856 u127 127)⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,(R u85 Z1157 85),(R Z2168 u122 122),Z3158⟩,⟨⟨(R u108 Z606 108),Z4066,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u63 Z2385 63),Z3465⟩,⟨⟨Z795,Z4154,Z795,Z795⟩,(R (R Z1654 u92 92) u94 94),Z2654,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z825,Z1755,Z2686⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1022,(R u101 Z1986 101),Z2901⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,Z1200,(R u108 Z2261 108),Z3305⟩,⟨⟨Z691,Z4090,Z691,Z691⟩,Z1501,Z2435,Z3564⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,Z908,Z1811,Z2753⟩,⟨⟨Z379,Z3961,Z379,Z379⟩,(R u85 Z1065 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨Z543,Z4034,Z543,Z543⟩,Z1224,(R u101 Z2320 101),Z3325⟩,⟨⟨Z751,Z4121,Z751,Z751⟩,Z1559,Z2580,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z943,(R u101 Z1889 101),Z2806⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨Z567,Z4052,Z567,Z567⟩,Z1288,Z2365,Z3417⟩,⟨⟨Z783,Z4139,Z783,Z783⟩,(R Z1603 u127 127),Z2636,Z3707⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,Z981,(R u101 Z1936 101),Z2865⟩,⟨⟨Z488,Z3998,Z488,Z488⟩,(R u85 Z1167 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3198⟩,⟨⟨Z645,Z4071,Z645,Z645⟩,(R (R Z1367 u25 25) u59 59),Z2389,Z3505⟩,⟨⟨Z805,Z4158,Z805,Z805⟩,(R (R Z1658 u92 92) u94 94),Z2662,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,(R u101 (R u65 Z1698 65) 101),Z2675⟩,⟨⟨(R u100 Z185 100),Z3930,(R u100 Z185 100),(R u100 Z185 100)⟩,Z988,(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨Z497,Z4003,Z497,Z497⟩,Z1180,Z2222,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z656,Z4076,Z656,Z656⟩,(R Z1389 u92 92),Z2395,Z3514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),Z1785,Z2691⟩,⟨⟨Z333,Z3947,Z333,Z333⟩,(R Z1039 u92 92),(R u101 Z1998 101),Z2909⟩,⟨⟨Z518,Z4021,Z518,Z518⟩,Z1213,(R u108 (R u100 Z2266 100) 108),Z3310⟩,⟨⟨Z710,Z4097,Z710,Z710⟩,Z1513,(R (R Z2460 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,Z924,(R u108 (R u100 Z1855 100) 108),Z2790⟩,⟨⟨Z403,Z3966,Z403,Z403⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z550,Z4040,Z550,Z550⟩,Z1229,Z2340,Z3335⟩,⟨⟨Z767,Z4127,Z767,Z767⟩,(R u63 Z1569 63),(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨Z146,Z3912,Z146,Z146⟩,Z957,(R u101 Z1895 101),(R u63 Z2824 63)⟩,⟨⟨Z462,Z3985,Z462,Z462⟩,(R u21 Z1131 21),Z2117,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4058,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2372,Z3436⟩,⟨⟨Z788,Z4145,Z788,Z788⟩,(R (R Z1629 u28 28) u64 64),Z2645,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z815,(R Z1735 u36 36),(R u100 Z2679 100)⟩,⟨⟨Z284,Z3934,Z284,Z284⟩,(R Z1010 u28 28),(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨Z502,Z4007,Z502,Z502⟩,Z1190,(R u108 Z2253 108),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,Z1393,Z2415,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z873 65) 85),(R u100 Z1797 100),Z2700⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R u21 Z1049 21),Z2019,(R u121 Z2936 121)⟩,⟨⟨Z522,Z4026,Z522,Z522⟩,Z1217,(R u108 Z2272 108),(R Z3315 u127 127)⟩,⟨⟨(R Z721 u94 94),Z4114,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1517,(R u108 Z2474 108),Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3898,(R u65 Z115 65),(R u65 Z115 65)⟩,Z928,(R u108 (R u100 Z1862 100) 108),Z2794⟩,⟨⟨(R u1 Z408 1),Z3972,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1081 21),Z2052,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,(R u121 Z1265 121),Z2344,Z3351⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,Z1582,Z2604,Z3663⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z968,(R u101 (R Z1904 u69 69) 101),Z2842⟩,⟨⟨Z472,Z3989,Z472,Z472⟩,(R u21 Z1143 21),(R u108 Z2156 108),(R u121 Z3138 121)⟩,⟨⟨Z592,Z4062,Z592,Z592⟩,Z1341,Z2377,Z3446⟩,⟨⟨Z792,Z4150,Z792,Z792⟩,Z1641,Z2649,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z820,(R u100 Z1752 100),(R u100 Z2683 100)⟩,⟨⟨Z291,Z3938,Z291,Z291⟩,(R Z1015 u28 28),(R u37 Z1970 37),Z2896⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1196,(R u108 (R u100 Z2258 100) 108),Z3302⟩,⟨⟨Z688,Z4087,Z688,Z688⟩,(R u85 Z1487 85),(R Z2429 u127 127),Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z363,Z3957,Z363,Z363⟩,(R u85 Z1061 85),Z2031,(R u121 Z2940 121)⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,Z1221,(R u101 Z2313 101),Z3321⟩,⟨⟨Z730,Z4118,Z730,Z730⟩,Z1554,Z2537,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,(R u37 Z1875 37),Z2799⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1105 85),Z2057,(R u121 Z3027 121)⟩,⟨⟨Z562,Z4048,Z562,Z562⟩,(R u121 Z1277 121),Z2359,Z3395⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,Z1591,(R (R Z2618 u49 49) u59 59),Z3670⟩⟩,⟨⟨⟨Z175,Z3921,Z175,Z175⟩,Z972,(R u37 Z1909 37),(R Z2858 u127 127)⟩,⟨⟨Z477,Z3995,Z477,Z477⟩,(R u85 Z1158 85),Z2170,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z612 u92 92),Z4068,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2386,Z3467⟩,⟨⟨Z796,Z4155,Z796,Z796⟩,(R (R Z1655 u92 92) u94 94),Z2656,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,Z826,Z1758,(R u100 Z2687 100)⟩,⟨⟨(R Z323 u5 5),Z3943,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1028,(R u101 Z1987 101),Z2903⟩,⟨⟨Z513,Z4017,Z513,Z513⟩,Z1201,(R u108 Z2262 108),Z3306⟩,⟨⟨Z693,Z4092,Z693,Z693⟩,Z1503,Z2437,Z3568⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,Z920,Z1817,Z2764⟩,⟨⟨Z391,Z3962,Z391,Z391⟩,(R u85 Z1066 85),(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨⟨Z544,Z4035,Z544,Z544⟩,Z1225,Z2325,Z3327⟩,⟨⟨Z753,Z4122,Z753,Z753⟩,(R u63 Z1560 63),Z2586,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z944,(R u101 Z1890 101),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨Z570,Z4054,Z570,Z570⟩,Z1305,Z2367,Z3427⟩,⟨⟨Z784,Z4141,Z784,Z784⟩,(R Z1605 u127 127),Z2641,Z3708⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3925,(R u100 Z180 100),(R u100 Z180 100)⟩,Z982,(R u101 Z1937 101),Z2866⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3205 u122 122)⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,Z1384,(R u63 Z2390 63),Z3508⟩,⟨⟨Z806,Z4159,Z806,Z806⟩,Z1659,Z2665,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z3931,(R u100 Z186 100),(R u100 Z186 100)⟩,Z989,Z1957,(R Z2881 u64 64)⟩,⟨⟨Z498,Z4004,Z498,Z498⟩,Z1182,(R u108 Z2250 108),(R u63 Z3231 63)⟩,⟨⟨Z660,Z4077,Z660,Z660⟩,(R Z1390 u92 92),(R u63 Z2399 63),Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R u100 Z2692 100)⟩,⟨⟨Z334,Z3948,Z334,Z334⟩,(R Z1040 u92 92),(R u101 Z2000 101),Z2910⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,Z1214,(R u108 (R u100 Z2267 100) 108),(R Z3311 u127 127)⟩,⟨⟨Z715,Z4098,Z715,Z715⟩,Z1514,(R (R Z2461 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z925,(R u108 (R u100 Z1858 100) 108),Z2791⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,Z1076,(R u100 Z2048 100),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1230,Z2341,Z3337⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,(R u63 Z1571 63),(R Z2593 u122 122),Z3649⟩⟩,⟨⟨⟨Z149,Z3913,Z149,Z149⟩,Z959,(R u101 Z1896 101),Z2829⟩,⟨⟨Z463,Z3986,Z463,Z463⟩,(R u21 Z1133 21),(R (R Z2139 u41 41) u44 44),(R u108 Z3095 108)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4059,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1338 u92 92) u122 122),Z2373,Z3437⟩,⟨⟨Z789,Z4146,Z789,Z789⟩,(R Z1630 u64 64),Z2646,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,(R u100 Z1749 100),Z2680⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,(R Z1011 u28 28),(R u37 Z1961 37),Z2887⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,Z1191,(R u108 (R u100 Z2254 100) 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z681,Z4084,Z681,Z681⟩,Z1447,Z2417,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1798 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z344,Z3953,Z344,Z344⟩,(R u21 Z1053 21),Z2020,(R u121 Z2937 121)⟩,⟨⟨Z528,Z4027,Z528,Z528⟩,Z1218,Z2276,Z3317⟩,⟨⟨(R Z722 u94 94),Z4115,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1524,(R u108 Z2478 108),Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3899,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,(R u108 (R u100 Z1864 100) 108),Z2795⟩,⟨⟨(R u1 Z417 1),Z3973,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R u100 Z2054 100),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z557,Z4045,Z557,Z557⟩,(R u121 Z1268 121),Z2345,Z3384⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1584,Z2613,Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3918,(R Z164 u36 36),(R Z164 u36 36)⟩,Z969,(R u37 Z1906 37),Z2851⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,(R u21 Z1144 21),(R u108 Z2158 108),(R u121 Z3150 121)⟩,⟨⟨(R u108 Z595 108),Z4063,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1358,Z2382,Z3449⟩,⟨⟨Z793,Z4151,Z793,Z793⟩,Z1642,Z2651,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z822,(R u100 Z1753 100),Z2684⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1016,(R u37 Z1971 37),Z2899⟩,⟨⟨Z507,Z4012,Z507,Z507⟩,Z1197,(R u108 Z2259 108),Z3303⟩,⟨⟨Z689,Z4088,Z689,Z689⟩,(R u85 Z1488 85),(R Z2431 u127 127),Z3551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z372,Z3958,Z372,Z372⟩,(R u85 Z1062 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,Z1222,(R u101 Z2316 101),Z3322⟩,⟨⟨Z747,Z4119,Z747,Z747⟩,(R u63 Z1557 63),Z2541,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,(R u37 Z1879 37),Z2802⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1106 85),(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,(R u121 Z1280 121),Z2361,Z3399⟩,⟨⟨Z780,Z4137,Z780,Z780⟩,Z1596,(R Z2619 u59 59),Z3689⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3922,(R u100 Z176 100),(R u100 Z176 100)⟩,Z979,(R u37 Z1914 37),Z2859⟩,⟨⟨Z480,Z3996,Z480,Z480⟩,(R u85 Z1159 85),Z2188,Z3186⟩,⟨⟨(R Z643 u5 5),Z4069,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2387,Z3495⟩,⟨⟨Z797,Z4156,Z797,Z797⟩,(R Z1656 u94 94),Z2658,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z828,Z1763,Z2688⟩,⟨⟨(R Z326 u5 5),Z3944,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1036 u92 92),(R u101 Z1995 101),Z2906⟩,⟨⟨Z515,Z4018,Z515,Z515⟩,Z1202,(R u108 (R u100 Z2263 100) 108),Z3307⟩,⟨⟨Z702,Z4094,Z702,Z702⟩,Z1506,(R (R Z2456 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,(R u108 (R u100 Z1846 100) 108),Z2766⟩,⟨⟨Z400,Z3963,Z400,Z400⟩,(R u85 Z1068 85),(R u100 Z2044 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z545,Z4036,Z545,Z545⟩,Z1226,Z2329,Z3328⟩,⟨⟨Z756,Z4124,Z756,Z756⟩,(R u63 Z1562 63),(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z945,(R u101 Z1891 101),(R u63 Z2814 63)⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,(R Z1128 u94 94),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R (R Z1309 u25 25) u28 28),Z2368,Z3432⟩,⟨⟨Z785,Z4142,Z785,Z785⟩,Z1606,Z2642,Z3710⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z983,(R u101 Z1938 101),Z2869⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z648,Z4073,Z648,Z648⟩,Z1385,Z2391,Z3509⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),(R Z2668 u36 36),Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
