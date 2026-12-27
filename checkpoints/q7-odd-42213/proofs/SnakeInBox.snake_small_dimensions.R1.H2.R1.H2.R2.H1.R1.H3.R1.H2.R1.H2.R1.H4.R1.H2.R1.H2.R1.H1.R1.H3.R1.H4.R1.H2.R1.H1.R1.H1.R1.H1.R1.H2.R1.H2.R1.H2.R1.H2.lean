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
private def s2692073 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123157516910646) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 14295916691) (lf 141303956119745)) (node (node (lf 42333143965709) (lf 15772450916) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446929) (lf 123709890928797) (lf 3293511)) (node (lf 47832447000599) (lf 16980025517) (lf 66527500754985) (lf 13087408144)) (node (lf 53328528793617) (lf 1908935) (lf 141303419363565) (lf 11275624488))) (node (node (node (lf 1409359877) (lf 15772155968) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 188022327394326) (lf 3547567)) (node (node (lf 82209907429036952849055752) (lf 138554572243056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607889) (lf 6376087639) (lf 3277149)) (node (lf 118209782210711) (lf 106115691405495) (lf 16175145189) (lf 105563317338136)) (node (lf 106113677910161) (lf 1794255) (lf 1859795) (lf 15033720928))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 15101239449) (lf 3440925)) (node (lf 46730922074131) (lf 1396149973036613654) (lf 1585320401323032608) (lf 3342703)) (node (lf 10268876937) (lf 141300197744817) (lf 1941613) (lf 98966515908636)) (node (lf 1466531) (lf 8707854109071898083468) (lf 16712130743) (lf 105564391079976))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 53332555817045) (lf 3522869)) (node (lf 117108525703317) (lf 1532059) (lf 1612349146718330918) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 125907840311429) (lf 110620845065368920025317422) (lf 10940039198)) (node (lf 1368103) (lf 62128917192721) (lf 17249050861) (lf 13087703092)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772074038) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783057) (lf 139103053717661) (lf 3260747)) (node (lf 84022336846697872777953286) (lf 1135012671697289372) (lf 66528037642281) (lf 126453501706256)) (node (lf 35736342732817) (lf 1712265) (lf 9445818464107210014896) (lf 12215148598))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 9076798001593970114710) (lf 3457297)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 123710025195679) (lf 3440993)) (node (lf 1253401) (lf 106115691307167) (lf 15638241449) (lf 117657945423896)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 1024121) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 1417357) (lf 2040033) (lf 3408169)) (node (lf 46731190542357) (lf 1396149973036613654) (lf 130307497681061) (lf 3482023)) (node (lf 120407194837147) (lf 581699) (lf 139104396091621) (lf 13087506460)) (node (lf 29139809902597) (lf 5436465167) (lf 2039929) (lf 117659019165736))) (node (node (node (lf 11342520455) (lf 131955757547606) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 68725987057749) (lf 3522871)) (node (lf 117108525670533) (lf 12953542813) (lf 9076870068535266394310) (lf 3408255)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 131407143362735) (lf 105563719991326)) (node (lf 100617059377319) (lf 14027448465) (lf 25636487230) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 14832804037) (lf 3252619)) (node (node (lf 87420906365063) (lf 138553901154406) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 1826911) (lf 3375445)) (node (lf 100615985504407) (lf 35738356211759) (lf 128108608659625) (lf 138548129792016)) (node (lf 53328528744465) (lf 745549) (lf 9445818463007429755056) (lf 1597475))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14430150809) (lf 3326229)) (node (lf 1543675923) (lf 1482805) (lf 1008928926708973774) (lf 3539297)) (node (lf 18143619751945) (lf 864796144299262110) (lf 16712016041) (lf 15771828248)) (node (lf 8265006124671624773784) (lf 6241755149) (lf 1024101) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 125358553464916) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 1794139) (lf 3244331)) (node (lf 46731190509573) (lf 135801968320663) (lf 1044961022799544484) (lf 3424633)) (node (lf 1286173) (lf 1859779) (lf 139104127590605) (lf 125354795368476)) (node (lf 99517145063557) (lf 14966972615) (lf 16980599003) (lf 11275165736))) (node (node (node (lf 11342520453) (lf 126458870415456) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 68725987057693) (lf 3440961)) (node (lf 7822122132367603810436) (lf 16980074653) (lf 9076870068535266164902) (lf 83572547584016)) (node (lf 8191210140077751713934) (lf 13893165191) (lf 62129856913489) (lf 117658348077086)) (node (lf 127005875314855) (lf 14027432081) (lf 141304224751857) (lf 131953475846196)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 1761367) (lf 3350935)) (node (node (lf 113811198828687) (lf 16644923512) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833297) (lf 6510338135) (lf 3424599)) (node (lf 118208171532435) (lf 4362592287) (lf 16712016103) (lf 10939990040)) (node (lf 106113677910173) (lf 1679555) (lf 2023603) (lf 14228414548))) (node (node (node (lf 7231862348606289805445) (lf 15435874371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 1761433) (lf 3424537)) (node (lf 7748434236364146507923) (lf 12148056213) (lf 1585320401457348688) (lf 3309933)) (node (lf 1261025489527685128) (lf 175926223028256) (lf 1941739) (lf 86871887822876)) (node (lf 303139) (lf 15906480325) (lf 827445) (lf 16912449571))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 14967070931) (lf 3391797)) (node (lf 99516339626131) (lf 1107986125593821334) (lf 61029942616135) (lf 3539321)) (node (lf 10537312397) (lf 15369674949) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 11342651529) (lf 136354475212896) (lf 11342651529) (lf 11342651529)) (lf 62126769446957) (lf 139103053766869) (lf 3547567)) (node (lf 30238650343447) (lf 12953428125) (lf 66527500755045) (lf 10939924496)) (node (lf 53328528793629) (lf 127008023044231) (lf 62129454063665) (lf 131951999451166)) (node (lf 127005338427527) (lf 16174948497) (lf 141304224686273) (lf 12214362166))))) (node (node (node (node (node (lf 155655) (lf 125356540198966) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 14698602707) (lf 1157563659344150720)) (node (node (lf 86321394720901) (lf 131956697071716) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 139103322218701) (lf 3342663)) (node (lf 47832446984211) (lf 16980025501) (lf 66528037642341) (lf 116557896908816)) (node (lf 53330676293663) (lf 1630345) (lf 141303419347121) (lf 12080021539))) (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 52232909938719) (lf 3318163)) (node (lf 118209782145159) (lf 106115691405471) (lf 132506789388457) (lf 10201096216)) (node (lf 123705863954577) (lf 1925327) (lf 1859763) (lf 15301640227))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 1417381) (lf 2040021) (lf 3522845)) (node (lf 46731190509587) (lf 170428463505446) (lf 15504023779) (lf 3375473)) (node (lf 720660063086346376) (lf 1153027620231053472) (lf 68727060930661) (lf 100066027552796)) (node (lf 1859747) (lf 1695823) (lf 16577781975) (lf 11274838056))) (node (node (node (lf 9740061023700435124228) (lf 126458199326806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 68725987057755) (lf 3359031)) (node (lf 99516071190661) (lf 2056379) (lf 1612345848116068390) (lf 3506557)) (node (lf 86441664369572614550765582) (lf 125908377182341) (lf 132507192058063) (lf 92369580261406)) (node (lf 56628540153895) (lf 12396644407632502292496) (lf 17249050845) (lf 116560312827956)))) (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 1744981) (lf 3187075)) (node (node (lf 918828892453732493) (lf 15772467302) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607919) (lf 139103053652125) (lf 3293515)) (node (lf 87421443301523) (lf 1564735) (lf 132506789404901) (lf 15771762704)) (node (lf 53328528777233) (lf 1908873) (lf 8892402629997261095088) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 15101255893) (lf 3522833)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 123710025097375) (lf 3473761)) (node (lf 18143619768341) (lf 105015911309471) (lf 16712081641) (lf 123155503644696)) (node (lf 123708011454621) (lf 5436448837) (lf 991333) (lf 876579))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 1941677) (lf 1843353) (lf 3424553)) (node (lf 29138736029701) (lf 1396149973036613654) (lf 130307497435301) (lf 3539313)) (node (lf 120407060603027) (lf 1614019) (lf 132507057823949) (lf 116558702215196)) (node (lf 99517413531813) (lf 7449731143) (lf 25233924200) (lf 123156577386536))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715618958) (lf 53332555767837) (lf 3350935)) (node (lf 117110136348821) (lf 16980123835) (lf 9076870068535266394278) (lf 3441023)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 1080995317913600174) (lf 10603749406)) (node (lf 96218610196615) (lf 123709085573265) (lf 25636356158) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 14832803989) (lf 3260675)) (node (node (lf 96217938927759) (lf 16107044971) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 53332690034775) (lf 3391829)) (node (lf 100615582834823) (lf 35738356211743) (lf 136905372803303) (lf 85772107743256)) (node (lf 53330676293657) (lf 745551) (lf 2056439) (lf 1335363))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 1843415) (lf 3211543)) (node (lf 10134659219) (lf 169328347742228) (lf 1008928926708973726) (lf 3359079)) (node (lf 10330320810210796666888) (lf 1581121) (lf 1925227) (lf 131951596797976)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 1024085) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 6376104027) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 1062975421309026468) (lf 3449251)) (node (lf 51129237020685) (lf 1613893) (lf 139104127590573) (lf 126454307012636)) (node (lf 125906229469349) (lf 16040714439) (lf 16980598971) (lf 15771959336))) (node (node (node (lf 92919001391241) (lf 15033262176) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 105181121517887267174711324) (lf 3473729)) (node (lf 1237015) (lf 12953493677) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 1318945) (lf 15503909063) (lf 62129856913457) (lf 123155906297886)) (node (lf 127004935774343) (lf 123709085556881) (lf 141304224751841) (lf 136351522422836)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 52232641372183) (lf 3416479)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 53332690001951) (lf 3490135)) (node (lf 118209782145171) (lf 4228341815) (lf 136904835915945) (lf 92369177608216)) (node (lf 88521357598865) (lf 1794253) (lf 2056419) (lf 14362001443))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 16711868569) (lf 3473689)) (node (lf 1220629) (lf 99517749035156) (lf 12986944728738600452128) (lf 3244399)) (node (lf 1261025489527668744) (lf 1441187619047604256) (lf 1958123) (lf 10469269532)) (node (lf 319523) (lf 15906611405) (lf 696373) (lf 16912769148))) (node (node (node (lf 22541666164743) (lf 136353669906516) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 14967070875) (lf 3424565)) (node (lf 117108525670547) (lf 1107989974220062870) (lf 61029942616103) (lf 3187075)) (node (lf 14832345229) (lf 14295801989) (lf 1957999) (lf 136349911810076)) (node (lf 6641602578041397330052) (lf 1712209) (lf 208915598770268) (lf 100067638165556))) (node (node (node (lf 6198790635083801870468) (lf 138553498501216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416572945) (lf 121510733455517) (lf 3178821)) (node (lf 47830836387863) (lf 16980123821) (lf 57731273498665) (lf 98965710602256)) (node (lf 35736342749209) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 136350046027806)) (node (lf 127005875298439) (lf 132506252353681) (lf 141304224555201) (lf 13087719478))))) (node (node (node (node (node (lf 286727) (lf 126456051843126) (lf 286727) (lf 286727)) (lf 1384489) (lf 14430134419) (lf 1157563658807279808)) (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 139103053717709) (lf 3162443)) (node (lf 47832447049751) (lf 16979959965) (lf 62129454227497) (lf 117657408552976)) (node (lf 35736342732825) (lf 1712325) (lf 132507057660081) (lf 12080930868))) (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3178761)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 6376054863) (lf 3375457)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 16712016101) (lf 13087473688)) (node (lf 123708011454623) (lf 1794243) (lf 1728691) (lf 15302156388))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 1745049) (lf 3522847)) (node (lf 15944596496389) (lf 170428463505430) (lf 8634112179769926238370) (lf 3441009)) (node (lf 87421711769747) (lf 1597507) (lf 62129722662957) (lf 105563585773596)) (node (lf 1351717) (lf 5436465223) (lf 16577781943) (lf 13087604776))) (node (node (node (lf 9731907719) (lf 14362173526) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 53332555816989) (lf 3424567)) (node (lf 117110136316053) (lf 12819325083) (lf 128108608413863) (lf 3359103)) (node (lf 122608365592731) (lf 8412670172895966150788) (lf 132507192058031) (lf 98966650126366)) (node (lf 56627600613383) (lf 12396716465226540220432) (lf 1153060609606910172) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 136351656640566) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1531274456545656852) (lf 3195139)) (node (node (lf 918828892453707908) (lf 131956831289446) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 8265136760400524181660) (lf 3342667)) (node (lf 100615582834835) (lf 35738356244535) (lf 136904835916005) (lf 131951059927056)) (node (lf 53330676293661) (lf 1044949476048404616) (lf 9445818464107209818288) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 1761493) (lf 3178773)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 122610245099679) (lf 3490145)) (node (lf 13745439023113) (lf 105015642808479) (lf 136905372803241) (lf 125354526933016)) (node (lf 106113677861009) (lf 6241787981) (lf 991317) (lf 1925155))) (node (node (node (lf 10134610055) (lf 117661971955796) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 16711950489) (lf 3457321)) (node (lf 46730922074117) (lf 105015642742935) (lf 1062977070778040516) (lf 3252619)) (node (lf 981886983818403986) (lf 1630403) (lf 132507057823917) (lf 117658213859356)) (node (lf 95119098552453) (lf 14966989007) (lf 17249018089) (lf 125355600674856))) (node (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 68725987057741) (lf 3375425)) (node (lf 117110136283269) (lf 12550840477) (lf 8781695141208057757862) (lf 3506559)) (node (lf 8191210140627843104910) (lf 12027736546106338197510) (lf 1076488969238724782) (lf 13087522846)) (node (lf 127005338443943) (lf 132505178595473) (lf 210014103650366) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 116561118134336) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 14295802005) (lf 3293443)) (node (node (lf 113810124972175) (lf 16108052592) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 6510338139) (lf 3359063)) (node (lf 118209782161559) (lf 4362592311) (lf 16175145191) (lf 86871619387416)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 2023651) (lf 1597603))) (node (node (node (lf 13221666949) (lf 15301640259) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 16711950551) (lf 3375385)) (node (lf 10403111059) (lf 12148170917) (lf 1008928926440472734) (lf 3424615)) (node (lf 1261025489527685140) (lf 1441187619047604256) (lf 893035) (lf 136349643374616)) (node (lf 8265006124671490523280) (lf 14027432077) (lf 1024053) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 14227955796) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 6241869851) (lf 3326251)) (node (lf 83418980840616371454885892) (lf 1107989974220161190) (lf 1062977070777794724) (lf 3473785)) (node (lf 10478164982626875768844) (lf 11953940561512599404548) (lf 8855504637150434525356) (lf 10469859356)) (node (lf 125905424130181) (lf 16040845519) (lf 16846119099) (lf 131952670539816))) (node (node (node (lf 10268844169) (lf 15772418144) (lf 10268844169) (lf 10268844169)) (lf 35737416605737) (lf 139103322218715) (lf 3506497)) (node (lf 30238247673875) (lf 12953493661) (lf 1908841) (lf 86871082516496)) (node (lf 18144022470681) (lf 15503777927) (lf 62129856716849) (lf 125354929586206)) (node (lf 100617059360903) (lf 16175079633) (lf 141304224751809) (lf 138550545711156)))) (node (node (node (node (lf 873787397950718084) (lf 126456722931776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 188022797295686) (lf 3449251)) (node (node (lf 44533509398543) (lf 16913358972) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607913) (lf 6510338127) (lf 3539287)) (node (lf 100615985488007) (lf 4228341791) (lf 15638257833) (lf 98966247473176)) (node (lf 106113677910169) (lf 1925325) (lf 2056403) (lf 14362632278))) (node (node (node (lf 2617319431) (lf 1925187) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 1843413) (lf 3490073)) (node (lf 15944596496403) (lf 1499191) (lf 1585320401457348640) (lf 3285391)) (node (lf 10268893333) (lf 1441187619047604256) (lf 1925347) (lf 10940022812)) (node (lf 1351843) (lf 14832738445) (lf 16712130791) (lf 98967321215016))) (node (node (node (lf 13745036271621) (lf 138552693194836) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 9224371956933029675162) (lf 3473717)) (node (lf 117110136283283) (lf 9076653868811560468630) (lf 61029808136231) (lf 3219847)) (node (lf 8117288054694580748428) (lf 15369543813) (lf 7584211047) (lf 138548935098396)) (node (lf 8412490009117514285188) (lf 62128917192783) (lf 17249050875) (lf 105565196386356))) (node (node (node (lf 15944059559941) (lf 126459138850916) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446953) (lf 139103053766813) (lf 3227973)) (node (lf 30238247673863) (lf 16980123805) (lf 66528037642343) (lf 100065222246416)) (node (lf 53328528793625) (lf 14027382981) (lf 13577312605488242360368) (lf 138549069316126)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 141303956250849) (lf 116560447045686))))) (node (node (node (node (node (lf 286739) (lf 12214689846) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 14698569875) (lf 1157561459784024256)) (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 121510330736797) (lf 3244363)) (node (lf 47832446984199) (lf 864793395117523100) (lf 66527500738601) (lf 123154966773776)) (node (lf 53328528777241) (lf 1613961) (lf 9445818464107210014928) (lf 12214255651))) (node (node (node (lf 1409392645) (lf 138551351017536) (lf 1409392645) (lf 1409392645)) (lf 1433773) (lf 14967038151) (lf 3326223)) (node (lf 7674638247921714299016) (lf 8855301943827497320592) (lf 6376054815) (lf 3408225)) (node (lf 7896026202252887867526) (lf 106115691372703) (lf 136904835899561) (lf 116558433779736)) (node (lf 106113677893777) (lf 1925339) (lf 1126035161941164210) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 16711852185) (lf 3309863)) (node (lf 29139004497941) (lf 170427993604118) (lf 1876069) (lf 3457393)) (node (lf 102815008792731) (lf 565315) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 29140078370853) (lf 7449747535) (lf 16577650871) (lf 116559507521576))) (node (node (node (lf 92919001325703) (lf 15772336214) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 53332555767885) (lf 3506487)) (node (lf 99516339626117) (lf 12953542837) (lf 127008828350631) (lf 3383707)) (node (lf 7010483411371519295630) (lf 1630279) (lf 132507191861423) (lf 100066161770526)) (node (lf 88859811120685952352403462) (lf 16174948559) (lf 25636487262) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 138550679928886) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 14295916693) (lf 3227907)) (node (node (lf 9961593105863934074886) (lf 136354877866086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 9298167940976811278492) (lf 3178833)) (node (lf 87421443301511) (lf 4362592315) (lf 15638257893) (lf 136349106503696)) (node (lf 35736342700049) (lf 647245) (lf 9445818464106941382832) (lf 548899))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 16711868629) (lf 3277077)) (node (lf 1204243) (lf 12282388627) (lf 122609976598687) (lf 3514795)) (node (lf 18143619768329) (lf 864796144299327662) (lf 16175145129) (lf 126454038577176)) (node (lf 8264866511433774596240) (lf 7315529805) (lf 991285) (lf 1925283))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 2039961) (lf 3522857)) (node (lf 46732801155093) (lf 135802505322647) (lf 1062977070778040484) (lf 3375481)) (node (lf 981886983952621714) (lf 1728707) (lf 139104396091565) (lf 123155772080156)) (node (lf 125905692598437) (lf 16040730831) (lf 140754200477928) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 53332555702301) (lf 3408193)) (node (lf 6641530511650192507012) (lf 16980074677) (lf 9076843046387410583718) (lf 3539327)) (node (lf 8191210140627843072142) (lf 15503843527) (lf 1974385) (lf 116558836432926)) (node (lf 100616656707719) (lf 16174948557) (lf 210014103650366) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 117660629778496) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 990909030104334484) (lf 3326211)) (node (node (lf 113810124955783) (lf 16643981419) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607917) (lf 53332690001999) (lf 3408215)) (node (lf 100615985488019) (lf 4362592303) (lf 132506789404841) (lf 10200834072)) (node (lf 88521357631633) (lf 1695949) (lf 2023635) (lf 14227767331))) (node (node (node (lf 13221798021) (lf 15302418532) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 2040023) (lf 3408153)) (node (lf 14161207443) (lf 12148170901) (lf 1843297) (lf 3539303)) (node (lf 1261021641035644936) (lf 175926223028272) (lf 909419) (lf 138548666662936)) (node (lf 1335331) (lf 14832738501) (lf 827477) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 15772319828) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 14832853147) (lf 3375413)) (node (lf 99516071190675) (lf 1107989974220161174) (lf 1892455) (lf 3506553)) (node (lf 14832345243) (lf 15369609413) (lf 9298240007368015970476) (lf 15771861020)) (node (lf 125906229502117) (lf 16040714383) (lf 1135045110511911098) (lf 136350717116456))) (node (node (node (lf 11342585993) (lf 131956428636256) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 123709890977949) (lf 3522881)) (node (lf 47830433718291) (lf 16980123829) (lf 62129454243941) (lf 9663963152)) (node (lf 35736342749213) (lf 127007486173319) (lf 62129722499121) (lf 15771877406)) (node (lf 127005875364007) (lf 15101206673) (lf 141304224686305) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 12885778496) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 188022797295638) (lf 3514795)) (node (node (lf 82209907429036952849072136) (lf 136355548954736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030800529) (lf 6510338079) (lf 3178845)) (node (lf 118208171532423) (lf 4228309023) (lf 136905372803301) (lf 100065759117336)) (node (lf 123705863954585) (lf 1695939) (lf 2056371) (lf 15033172003))) (node (node (node (lf 4764803079) (lf 1925315) (lf 4764803079) (lf 4764803079)) (lf 1450157) (lf 16711950549) (lf 3522841)) (node (lf 29138736029715) (lf 34638307581975) (lf 1585320401457250336) (lf 3309935)) (node (lf 10268893321) (lf 175926222913568) (lf 2056427) (lf 92369446043676)) (node (lf 1368227) (lf 15906480269) (lf 16712130775) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 1810525) (lf 3506485)) (node (lf 99516339658901) (lf 1564859) (lf 1612349146718330950) (lf 3391869)) (node (lf 1302559) (lf 125908377247941) (lf 7584211023) (lf 10603487262)) (node (lf 8412526040113556504708) (lf 62128917192781) (lf 141304224653533) (lf 12080144436))) (node (node (node (lf 24740957921293) (lf 15301697636) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 139103322218709) (lf 3227975)) (node (lf 47830433718279) (lf 12148121757) (lf 62129454243881) (lf 105562780467216)) (node (lf 35736342749201) (lf 1630405) (lf 13577312604388730732592) (lf 11274616867)) (node (lf 8486322024707362447522) (lf 14698586323) (lf 141303956250817) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229640284fd1015 0xb4e169859905b5 0xb6e31c86d30d51 0xe32453c2a905ad) (w 0x1a5421148a98a3a 0x22ae09c86350c46 0x1a52456c49b0845 0x1b9c33148af8dce)) (q (w 0x4d416286351163 0x1b8436f48b3819e 0x16642d184ea8dbf 0x22de0808134916b) (w 0x53a45cc55d0bd1 0x18d20a7c15d05c2 0x22ee20f815d915e 0x1a6430e86eb0bd5))) (q (q (w 0x22fe08282c4917b 0x107a460c6e70dc9 0x41425388c3917a 0x22b607d88ac918b) (w 0x231e31186e50bd9 0x1fc43fa85490fd1 0x21742a488509193 0x17cc40c48cb90b2)) (q (w 0x164c2f248cd8bea 0xc8c1948238919f 0x234e22187e291a3 0x110c40a48d58fe6) (w 0x111442d48d7904a 0x110c39348d9889e 0x236446ec73511b7 0xd640e984d491bf)))) (q (q (q (w 0x113c225887891c3 0x1cd4224872a91c7 0x11143f148e391c6 0xcd4463866c91cb) (w 0x196c3698640866b 0x19ba320c2b302aa 0x1b9c352465b8dc2 0x12fc474c6e511cf)) (q (w 0x188c37285ea91d7 0x17ba477c66d11db 0x23c635a861d0dd6 0x1332479c6e10d25) (w 0x23de1ac88f58a92 0x1a5247cc4451029 0x23ee20e88e791ce 0x13ba463c8c70d49))) (q (q (w 0x1abc35648fd86e6 0x1bb2480c67511ff 0x23ac2f549038c3e 0x74c4408238920b) (w 0x1ff2483c1bd0396 0xc542f54909888a 0x2436373866c9217 0x1b94311866d0679)) (q (w 0x422488c5e9121f 0x22c433641098c66 0x244e19e82c30c67 0x24563a080e50e95) (w 0x1fca147c28f0471 0xc5419e4917889e 0x246e37386c29233 0xe5432986a30d15))))) (q (q (q (q (w 0x186432a491d844a 0xd9c20e4655844a 0x248624c84be923f 0x245406f80e10fc5) (w 0x24562ae85ec81c3 0x1b4430e86711231 0x249637086589247 0x249e35689031215)) (q (w 0x211e3db88470039 0x24a621c844f10d5 0x24ae39985030e59 0x13c2496c2af0039) (w 0xb4a497c1f10b8a 0x2434372493183d2 0x24d648785ea9267 0x86a49bc29d043d))) (q (q (w 0x1b4249cc1bd037e 0x24ee33886d18da6 0x161a359c6e70d65 0x169416c46e78a92) (w 0x194c112493d8b2e 0x246e48d86e48ca7 0x24fe28e81f30439 0x17141ba892d05b1)) (q (w 0x52c22e492d83e2 0xa4c2c8414b880e 0x243c45c49418a9e 0x188c34a841e9287) (w 0x12fc4a3c6a5128b 0x1d843b6801c9293 0x1db62e382d88ec3 0x8724a4c4991291)))) (q (q (q (w 0xce24a5c52f053a 0xc5419c494d8c66 0x25462c58604929f 0x244a160c6330581) (w 0xc541614633862a 0xc544a682c29227 0x19643708648929b 0x254e1dc85568c93)) (q (w 0xf4422dc45b0961 0x13424aac16f02ce 0x17542d3495786b2 0x256e0c6894c92b3) (w 0x1a544aec4990839 0x25860c1871492bf 0x10724b1c1c50415 0xb0c333861f0d36))) (q (q (w 0x1a624b2c3150932 0x25a637589678da6 0xc6419e496b883a 0x1a5420e496d8306) (w 0x1b4c332496f8c46 0x17ac16186658dd6 0x1344123855692e3 0x91c10f4973899a)) (q (w 0x8e24bac5570482 0x1b4c32549778602 0x105a362c6c512f3 0xbbc4bb497b88be) (w 0x25f6366868692ef 0x1cda4bfc2a90575 0x16dc39649818b66 0x26162a884cc9307)))))) (q (q (q (q (q (w 0x261e17883050471 0x24124c4c8e90bd5 0xcba482c319093e 0xb960b7816905ca) (w 0x2e230bc6190c2d 0x160c4a946198556 0x133c10f84d10482 0x90c11c424183a6)) (q (w 0xaa445382bb0656 0x262e15685a692a7 0x26024c6c4b70c09 0x1abc34d498f8bea) (w 0x26324c9c6671323 0x26362218727131e 0x25540b680b5024d 0x261c130825f03ee))) (q (q (w 0x6340c187130e2a 0x6fc25b84bd02e6 0x1ca424c873100ae 0x5b61b38964816b) (w 0xb5c4cac30b0bd5 0x26661568238932f 0x1c7c0fb8731130d 0x2d4235871302da)) (q (w 0x107434a86230d4a 0x263c390898d0932 0xdcc39481e1037e 0x2d61b384430e4e) (w 0x1c9c05a85f11301 0x242c38f40b58886 0x18742d386eb0552 0x12c434c84590ba2)))) (q (q (q (w 0x5b62488419083a 0x1ca222cc31512e1 0x17d4390816d084e 0x16ec2d9871d0e6e) (w 0x16f405a83d106ce 0x110c39384e7096e 0x5b62e885a6816b 0x173a213c5bb0e4d)) (q (w 0x263627286998b7a 0x240419c40b5816a 0x23ec25e498f897a 0x266e47384bc91f7) (w 0x108c4cec993058d 0x268624c899f8202 0x18fa4cfc99f0fed 0xbe4468463f8c42))) (q (q (w 0x12fa4d1c1990686 0x183c00449a587c2 0xecc2ac460f8c22 0x5aa2acc5890b1e) (w 0x18409c416b828e 0x126424f87708c23 0x100e2018958934f 0xb5a4d4c6550d81)) (q (w 0x26ae0df81f71332 0x19a2327c6210c9d 0x7b411c46698c42 0x18863108660935b) (w 0xe52112c6510449 0xb9c11c46518d0e 0xbfc17682388cc3 0x1a1e36486c685db))))) (q (q (q (q (w 0x16dc44346ab8d56 0x196437086368d8f 0x1b862db881a8cb3 0x1fa24d7c0c90eb1) (w 0x1f724d8c5b70b76 0xc7c45949b38b76 0x17c42e748b381f2 0x26de2fa85ce936b)) (q (w 0x13024dcc6710679 0x133a4ddc13b05b6 0x3e416449bd8aa6 0x64c0c3874481f3) (w 0x182c3048008937f 0x27062dd87f48c13 0x4044e1c99d0841 0x27160f08367101e))) (q (q (w 0xb8c45380b70b4d 0x75c00e823905be 0x16dc44384d103b2 0xd340fb82a906fe) (w 0x139402b81bf0b7a 0x2d44e2889d09ce 0x19324e2c37310da 0x271e31d864d8d92)) (q (w 0x10824e4c36712b9 0x179a4e5c8b702ba 0x270234dc69b1206 0x11ac25e4903938a) (w 0x27360c384bc938b 0xbb24e7c0f30845 0x4e24e8c1bf03ee 0x16cc48149d381fa)))) (q (q (q (w 0x2d40f0899e9207 0x17d41b988170932 0x26ca4cfc3671206 0x11ac4d9c74513a2) (w 0x61c4d949d59042 0x1a944cf89d5097a 0x12644ae86950c46 0xdcc1b388171042)) (q (w 0x267e48185f5016a 0x19c44d9c6d30c71 0x1d024ebc13513ab 0x1a9425e846b130e) (w 0x1f6c34a81f70c46 0x1fbc4b2849912ba 0x7840df83670fca 0x19b419f49d98326))) (q (q (w 0x257434a862313b7 0x1cfc3ac827d13bb 0x64c1b381f10606 0xc0c4b2874293bf) (w 0x27640f0836713be 0x240c2f8899f0b76 0x23ea4efc0b506e6 0x277c23588fb8932)) (q (w 0x2d44cf819306ce 0x15c44b184d093bf 0x13042db85e910c2 0x187430f864b0d5a) (w 0xdfc19e86710cea 0x229c3e4830b04fa 0x139c27281e103e2 0x267c2dd89d90326))))))) (q (q (q (q (q (q (w 0xdcc4ef88690b7a 0x2d423589030be2 0x192c48987fe8c97 0xdcc4ef899f03c2) (w 0x72325c6e50cc6 0x1ffc26881d9022e 0x1dc42db82c710c2 0x103425e8353093e)) (q (w 0x186c30e86930d52 0x3cc09a86370c72 0x6fc1a686630c96 0x139c272805703c2) (w 0x267c2dd89d90326 0x11ac481837313be 0xd5230dc0b50192 0x1a14305867b0b6e))) (q (q (w 0x127424a83df072a 0x103425e84c1004a 0x18d434886a50276 0x11ac064861b0c46) (w 0x20b405a899f0326 0xdcc4ef886910ca 0x1d32305c9030be2 0x27644ef860b0606)) (q (w 0xdcc481899f0b76 0x16ec3f2460b816a 0x187632d86928c37 0x13942de860b0b9d) (w 0x18e607d87668c17 0x95c2b0830f1351 0x1a52325c5e70bd6 0x110c426465b921a)))) (q (q (q (w 0xd9c4b2869186e6 0x26342fa881503c2 0x277434846938c16 0x1ff40f887c704fa) (w 0x17c442c83670d26 0x26342fa88150326 0x276a349c0b50c16 0x110c349469584fa)) (q (w 0x1b962ba84be8d27 0x206a481c5b91005 0x6fc4bb490d8b72 0x259635284bc92c7) (w 0x4e24cfc36309a1 0x12f24d4c33f13aa 0x187c35689d98932 0x214230fc33f0cea))) (q (q (w 0xd9c4d046ad8b62 0x7dc3fe81e10d22 0x268605a860b0886 0x188c0c3847112c9) (w 0xd9c4e8895f0e96 0x217424c8857016a 0x2d630586930886 0x1ab2348c60b0d21)) (q (w 0x2d40fe83830482 0x21744c689a10d22 0x15c0df844310ae 0x1a4c30584e709ca) (w 0x1a4c2da885c816b 0x2d630580b50fc6 0xb1a120c0cb0275 0x12fa272c6230cc6))))) (q (q (q (q (w 0x2a2273c42311ce 0x12643e4460b8532 0x100415785a68c47 0x1a460a280b88cc7) (w 0x110c05a469381b6 0x257e48084c0816b 0x1d7248bc5c9122d 0x16e4428496588d6)) (q (w 0x231618f88c4931b 0x1ff24d0c5bb1099 0x3cc21049d18b66 0x277e13d833e93bb) (w 0xb2e16589930841 0xc22330c2f30cc1 0x113c05a49938486 0x278605b8408816b))) (q (q (w 0x278e2f3891b0af5 0x133a160c2c10679 0xcfa4f2c4d10772 0xc642f549d793ae) (w 0x44416b49e7894e 0x20fc4f085a693d3 0x278629f83a70a7a 0x27ae00c80150249)) (q (w 0x27b61a182890cc1 0x2aa4f7c0c90e85 0x15742f349f18126 0x27d636986ea93e7) (w 0x27de113822b0661 0x16f428684c309dd 0x34005812493f3 0x27f608d884693f7)))) (q (q (q (w 0x27fe17b889d0cc1 0xba617482f90471 0xbe602a805705b1 0x13aa500c3d30ad5) (w 0x157426f4a038986 0xd0c19282e8940b 0x28262ae857a940f 0x2252478c8f109c1)) (q (w 0x27d435a4a0b8a56 0x28361b384f293eb 0x264e15d82df1325 0x198446882590685) (w 0x24c1354a0f85e6 0x283c46882891423 0xb52507c2f30cc2 0x22bc3674a1383ee))) (q (q (w 0x107a50bc41f142b 0x156c2744a1992d2 0x28762d6885c9437 0x15744294a1f8b52) (w 0x15742704a2190b2 0x28962d182ba9447 0x221dfc3bf0119 0x16cc42d46178c2e)) (q (w 0x142c2e184ee944f 0xa2c3304a298986 0x142428388829457 0x28be0fd82d8945b) (w 0x28c61a183250cc1 0x2aa519c09302dd 0xb7c1984a358122 0x28e60ec82ba946f)))))) (q (q (q (q (q (w 0xb6251dc26305a9 0x28f615488a704be 0x8e251fc55d0669 0x29062c985d3147a) (w 0x28da521c5c5114d 0xaea51bc8a7147a 0x26442124a458486 0xc6451f4a478dda)) (q (w 0x9ec3864a49894e 0x19e433b470d84fa 0x292e18582d48cef 0xcb4169826102dd) (w 0x129c50c89e6949b 0x28f44a98a36949f 0x294604a83d8946f 0x294e0d288d10685))) (q (q (w 0x2956009800b01e1 0x1ad252bc05305a9 0xbac11c46b58da6 0xd9c50d46d385f6) (w 0x296627f888e9437 0x191252dc32705a5 0x25f433e46458cf2 0x243a33ec355072a)) (q (w 0x28c2487c9e70632 0x166c269497d9456 0x129c2f54a2b8bca 0xc412281dc9463) (w 0x6fc0ff4a5d837a 0x175e29f85d683ff 0xdea2b6c53b0ad9 0xd44262437b869a)))) (q (q (q (w 0x10261a78408898b 0x7f21b2c34b06c9 0x6fc10141fd837e 0x8060df82008407) (w 0x15522b5c53b0ad5 0x14e42ab45558a72 0x7760de81dc8aaf 0x77a0edc1bd03b5)) (q (w 0x170445341df837a 0x29862e085ce94bf 0x151a500c53b1401 0x6ec0f345478a6a) (w 0xd561a3835483cf 0x15821b6c34906d9 0x1a449f45618a6e 0x27a62e089e8927f))) (q (q (w 0x25d24d5c5c51355 0xd3449649758a72 0x283e0d08a0e925b 0x224a9ca3d12a5) (w 0x183400446158c2a 0x2630980088c1b 0xe52309c6850729 0x1a2c1ca46858d12)) (q (w 0xe5634683948d13 0x18f2314c6c90c51 0x19e4321463d8d5e 0x18ae33c862a8c87) (w 0x1832309c6db0c25 0x1b3433f460d8dba 0x2635e80088cf3 0x1a0233fc6bd0d09))))) (q (q (q (q (w 0x1a8c30a46818d46 0x1a1635186888c2b 0x18c2313c66b0c4d 0x20fc00e46318cd6) (w 0xe7e1cf801c8cd7 0x721a7c34f0039 0x1e4400e434b8696 0xd161a2801c8d13)) (q (w 0x721a6c34d0039 0xe6400e435186a2 0xe961d2801c8733 0x72345c7c50039) (w 0x20ac00e468d906e 0x1abe409801c8d47 0x7235ec84b0039 0x20bc00e46c99086))) (q (q (w 0x1b6e3fd801c8d9b 0x7236ec83b0039 0x20cc00e47258e4a 0x1f163f0801c8f23) (w 0x72380c7010039 0x6c1d4401d8e92 0x1d263ca83a88037 0xea2008c0110751)) (q (w 0x1ebc3a44017802e 0x19ae3d7866a8753 0x1a22262c1c30989 0x1e4c1a24689836e) (w 0xd460e18350868b 0x1a32345c7810d15 0x1e64351468d8f4a 0x1abe3c686ae8d47)))) (q (q (q (w 0x1b2235ec7bb0d79 0x1e7436646c98f66 0x1b6e3c486da8d9b 0x1c9236ec7a90db9) (w 0x1e843c847258e32 0x1e463c287c48e93 0x7237cc6f90e01 0x26ac169401d8e7a)) (q (w 0x1e560c189048e03 0xaec522802f03b9 0x5c00d884683bb 0xd2a3d7c8990022) (w 0x13ba3e2c113021a 0x1fee0f887e18b8a 0x204e37786690589 0x16442e98293060d))) (q (q (w 0xc1e29185490bca 0xaea2aac24b0aa9 0xce2415c1d30556 0x16ac428482f9276) (w 0x15743f548338b5a 0x74415d48378fe2 0x202a41fc2a91077 0x2232421c8030a06)) (q (w 0x1792425c4f90a06 0x16ac44345558aaa 0x1fa24d5c5a9120b 0x15fa531c5ab0b5e) (w 0x1841f082110d8a 0xc941a146c584fe 0x299e199860694cb 0xa5614a82890471)))))))) (q (q (q (q (q (q (q (w 0x1382534c0f50c1d 0x17aa535c55d03c6 0xf7c1ca4a6d892a 0x3643514a6f87ba) (w 0x29ce2ba85ec94e3 0xcfa53ac0c50275 0x20cc42d4a7784fa 0x14d429b857a94f3)) (q (w 0x6ec0dc820a94f7 0x1b2e31f86ca94fb 0x29fe0368065108d 0x20cc540c5b71109) (w 0x226414a870e9507 0x2a0c53c4a858f6e 0x1a1435c85469507 0x1ae647484bc8a8f))) (q (q (w 0x2a1e230849514da 0xb5a544c0f50589 0x2a360908a8b864e 0x1b52547c5c70552) (w 0x125425e4a918c9a 0x842549c461092b 0x243174a9580b2 0x125623284948013)) (q (w 0x206a317c5ab1005 0x16ac41a4a978b56 0x2a6e2d588609533 0x12b625784ad0f5d) (w 0x1aba257c0bd0c29 0x2a7600880170036 0x16dc54fc42d10b5 0x20c03680ac9543)))) (q (q (q (w 0x28d60328a349547 0x1302552c0850145 0xc742f54aa787be 0x29a607e8a68863b) (w 0x211a4bdc0bb12f5 0x221251acaa3146a 0x47c4234aa38b62 0x48c4fe41198232)) (q (w 0x94412985ec823f 0x94e309868e84a3 0xcb4508461387ca 0x14ec131897693fb) (w 0x46c35e4a11837e 0x2406a4aa98246 0x17c066813a8013 0xbdc17a875c9557))) (q (q (w 0x2abe31f86d8955b 0xe461c9839107c9 0x1a8406080bd08e5 0xe4e328867f0c1e) (w 0x212442085f91021 0x14de29b85e687cb 0x172a558c30f0bd5 0xfe42c54aaf955e)) (q (w 0x2ad61b984e89567 0x127425f83c70bcd 0x2ae601b834a956f 0x20ca4e9c05b13a5) (w 0x5c3464abb885a 0x172a55ec0110036 0x229a55fc64d0daa 0x3b435e4ac18b8e))))) (q (q (q (q (w 0x2b1655781349587 0xbdc4ffc7bb13fd 0x2ae60de8ab8958f 0xcfc49dc93b0b95) (w 0x2b2e09082dc9593 0x1c4254ec8211539 0x4e2566c6f30912 0x9d43294acf85b6)) (q (w 0x7dc2754ad184de 0x5c3664ad38aca 0x2b56433801b0022 0x28d254dcabb1535) (w 0x19dc19c4a35832e 0x23be47783389577 0xce256bcab11239 0x4ea56cc9b30ce2))) (q (q (w 0x2a8444249d593aa 0xb1254dca9b10d6 0xcf4550c66d1162 0x2b762ad85e695b7) (w 0x1eba56fc42d10d5 0x17aa570c3e707de 0x127c3be46b98d72 0x2b962b284f095c7)) (q (w 0xcf2573c5b3110d 0x5c55c49d593aa 0x2bae18a82c495d3 0x2bbe31a8aed9162) (w 0x12f2578c6690585 0x271c09c4af39202 0x198257ac20f138f 0x68450789ed04ce)))) (q (q (q (w 0xa5c145823893db 0x283e2db8ae6852f 0x72573c2db097d 0x23b257bc0eb01da) (w 0x2bee3528af98616 0x200a57ec5b70ee9 0x3741a64aff8b6e 0x2c0e2db885c9603)) (q (w 0x7f257bc0dd15ed 0x2c1627784e904c6 0x26e2583c5b11139 0x14f426249b99366) (w 0x2b6e18a8ada898b 0x2c2618c849f0669 0x29ac35b86691225 0x10dc54d4a6b83c6))) (q (q (w 0x2c362d888a09617 0x11ac587c3030e85 0x23a647485e69623 0x2c562ae8b13897a) (w 0x2c5e14680930151 0x2132509c32d1425 0x19c258cc4430b6e 0x218258dc4e10d6a)) (q (w 0x2a6e5858a9b1632 0x2a2585c3cf0ad5 0xcfa58cc0ab0056 0x7a416a4b1d84ee) (w 0x2c8647f86d6963f 0x2a4055802b0119 0x2c8e0c689c48057 0x278a592c0f305a5)))))) (q (q (q (q (q (w 0xf441bd49e38aba 0x2c9e2a485e486f7 0xbac369829714c9 0x28be2e28a2e9653) (w 0x1f524a3c9470979 0xb4a595c7cd0a06 0x7d41694b2d80ae 0x2ca62fc8b28965f)) (q (w 0x2cc618c849f1229 0xd52599ca2509a1 0x105a1aac6090cf6 0x16bc3de467b87fe) (w 0x16f428985ce966b 0x13a405a84ea966f 0x2ce626184ce816b 0x173a318c6310729))) (q (q (w 0x130c2664b3b8a3e 0x28a59fc50d167b 0x28ea5a0c09304b2 0x4743454a3b84ce) (w 0x295c52f4b43822e 0x2cea52bc2a90b82 0x14c1004b458be2 0x143426180b4968f)) (q (w 0x40420f4b498b7a 0x16f428685ce9697 0x15244678b44969b 0x1360268124919f) (w 0x8025a7c0310145 0x25a44f94b5184b2 0x2d4e0738a3892d3 0x118e2318493128d)))) (q (q (q (w 0x169a5aac1010841 0x16cc4144b578986 0x2d6e063813496b3 0x10325aec1930269) (w 0x22f25afc0c908d6 0x2d225b0c499062a 0x129c5234b638ab6 0xd245aa4a4793ce)) (q (w 0x2c8e24c8b2296cb 0x2d9e24d8179128d 0x16b44144b69820a 0x2db62d4884896d7) (w 0x1c8a5b7c5af0fbd 0x10b4222882d16aa 0xd2436788af16e3 0x16ac1ac883496e7))) (q (q (w 0x6344a74b75882e 0x2dc61a48b70929f 0x28565aa8a150b95 0x2dde2d6843d1051) (w 0x5ba5bcc36f09d1 0x441a24b7b8132 0x12ac5bd43458036 0x1b3c4578b5496f7)) (q (w 0x2dfe261895696fb 0x1bb419e8a73097d 0x22bc4c886770d4a 0x29ce4ae84990d3a) (w 0x10840aec15d0269 0x64c18986b89703 0x5760ae84248627 0x2e0e33788f316bd))))) (q (q (q (q (w 0x4041a481871395 0x2a8655083389397 0x10925c2c1830979 0x152426744258202) (w 0x2e2628c85ce970f 0x25725c5c3590999 0xa7c2c74b8d8692 0x2e460808138971f)) (q (w 0x27ca5c9c4991215 0x74c3e14b958932 0x16b42168828972f 0x2e6e0c889a49733) (w 0x172a5cec5ad1089 0x10b44164b9f8d9e 0x2e8e0bd83389743 0xd125d2c29d0b21))) (q (q (w 0x97c1a14345802e 0x20f41a24ba78432 0x2ea626184d0868b 0x2baa5d5c315066d) (w 0x13dc5024bad8202 0x2ec61258556975f 0x2dde5bb84491089 0x17b25d9c3150bd1)) (q (w 0x110c5ac4bb591d6 0x1c8c5b08b6496b3 0x2ddc41887f9089e 0x1f7a5dbc437105a) (w 0x110c41485bb05ee 0x2edc4088b591092 0x1fe25cecb9d16b3 0x16a44224b7196e2)))) (q (q (q (w 0x13d42e54bb796b2 0x20a44578b709773 0x13d44704b71973a 0x2cf61ac8b3c9777) (w 0x2eec3e185011072 0x13d442488350a92 0x1b3c2e585a90b56 0x20a45ac884516e2)) (q (w 0x2d644228b6f173a 0xe341b7883896e3 0x1641ed84f509fa 0x1b3c09c84c10b96) (w 0x1a74457863f0d4a 0x2e644168b650202 0x12141a28747030e 0x212422f84790912))) (q (q (w 0x16b44148359176e 0x20c43fc8b711082 0xd165ac884516ee 0x13d42848b9709a1) (w 0x2dd42d08b730b96 0x20a41ac85af0fbe 0x1fe45b888410b5a 0xd161a28b59108a)) (q (w 0x3ac3a389cb1741 0x20a43ef83450176 0x20c43fc85ad0b5e 0x2a645ac884516ee) (w 0x16221a2cb59108a 0x111439147f98ace 0x63419c4345868a 0x2a6624d84bc9397))))))) (q (q (q (q (q (q (w 0x2d64422834516d5 0x2d660f9821a868b 0x21125b2c1f10435 0x11145b54b71889e) (w 0x7c416c4b7196e2 0x2dd607282ba96e7 0x27725bbc5131369 0x35c15d49dd915e)) (q (w 0xd245024b9783a6 0x91612281da940b 0x21043e1854911c1 0x2e6627a84fd0a02) (w 0xfd42fb85210dcd 0x126450288311082 0x1acc20e84df0ab6 0x2e642e586cf115e))) (q (q (w 0x16b442488351052 0x20b41a485a90b56 0x25da373c5af0fbe 0x1e4c2d488491426) (w 0x16bc3ef82a9107a 0xd1437388390b8a 0x1dac07d8a468dcf 0x1c8c1a4882d0dce)) (q (w 0x25fa373c42d16e2 0x1b9c5b5476b83a6 0x1b9c17b88108dcf 0x86a373cb6d16de) (w 0x20b628e879380e2 0x5c008801b0d45 0x38c3514a0590ae 0x9742b54a4781ae)))) (q (q (q (w 0xa3e141828e96d7 0x261c2b282870b11 0x7b4143821c96db 0x2e662e282d496df) (w 0x76a4c5c5c51315 0x13341218b9d806e 0x1d125dbc4cf1743 0x130c3fd4bbb8606)) (q (w 0x29461f48a50977b 0x2efe0ca81830de9 0x1c924b0c19312c1 0x1cc400880170036) (w 0x100406e86189783 0xcc01682168c33 0x2f1603a81429787 0xdb25dec5111779))) (q (q (w 0x126420f4bc7878a 0xb1c33389911793 0x2f363cd81011797 0x107a5e7c5b30f71) (w 0x2f4608286671322 0x16cc3cb48bf917e 0x19a437788b897a7 0x19b446089e697ab)) (q (w 0x1dfc3b587a297af 0x2a6a5ecc50109f2 0x48c08d86891472 0x1cea5edc2a90f36) (w 0x22bc3528b230606 0x1e5a5eec499083e 0xc2c52f4bdf8b6e 0x8e41808bce97c3))))) (q (q (q (q (w 0x297c51e875f0656 0x1eb40db80f301f6 0x2f745e74be38b82 0x2adc31880d4979f) (w 0x18fc35286ed026a 0x11c434e88af1322 0x44a3841f08da 0x12643d5878f000e)) (q (w 0xac43dc819308c6 0x2f8c5ee4001979e 0x1bba003c4430f2e 0xc2c47740d59576) (w 0x1c00080f314be 0x25da000c1930932 0x1eb40db82d503d2 0xcea003c5c10552))) (q (q (w 0x1a047c08f013a 0x23a04ec499132a 0xf2422a83950c4e 0x1425f84bd075a) (w 0x5843d5878f0442 0x19dc32288ff02c6 0x127c0c186ef0dda 0x23e5e1883e800b)) (q (w 0x58602485310439 0x17cc3cf80050139 0x1e6c2e085310b9e 0x23c0b086890236) (w 0x38c51c400581e6 0x44c0868689011f 0x280c3d3409d8552 0x25e453e84f509fe)))) (q (q (q (w 0x1c5c0bd833d0ce2 0x2d143d8827d013a 0x454d41618b82 0x58e21f8bde8003) (w 0x4110c44f0e2d 0x63d181630f3e 0x1d7c002877f02c2 0xcb412f825b0f16)) (q (w 0xaa41928a3d1476 0x6dc4bb830b0b82 0x9f44eb40058f5a 0xbdc39d878b030a) (w 0x1dfc07980bb0606 0x17045a287b1000e 0x1452f809d0e2e 0x2f6c524875e82c3))) (q (q (w 0x9f43d38185022e 0x1e2c0fb873b0d12 0xbdc4b183031472 0xb5452b87ad02c2) (w 0x1ec4003877f0552 0x27438b85c1168a 0x1e2c000800514be 0x39c344400185ee)) (q (w 0x6143af873b023a 0x4d2002c0b302f6 0x8fc10b400795b2 0x1ee42218bd282c3) (w 0xc9458f40018002 0x97e221879682c7 0xf26030827b13a9 0x143c3d88a230f4d)))))) (q (q (q (q (q (w 0x1acc27a81bb0a42 0x3b441d44558d9e 0x189e2d487b488c7 0x74c318c5ab0f45) (w 0x1e3e2d687968c8b 0x1eae00085ad0f69 0x1ed42e584550c61 0x1e3a22ac4f50002)) (q (w 0x43da883b81ca 0x288e3b5863093ab 0x1e3a524c4630f1d 0x2aee00087b501ba) (w 0x1a2423187ab0f2d 0xaa416c81ef1576 0x744016821a8f57 0x12415c821a9577))) (q (q (w 0x11541668abb0d12 0x29243444ad98166 0x2cc56c82d500a6 0x43da82a90f56) (w 0x124322821a8f57 0x2cc1688abb0d12 0x43da87ab08aa 0x1eae2d487b885a3)) (q (w 0x1ed43d681b712ee 0x96c10c4a498002 0x29240f482d315b3 0x293a168c2d108aa) (w 0x19141684a4981f6 0x1ed451180010f6a 0x29243af42d18002 0x288e17b87aa8c8b)))) (q (q (q (w 0x18c258fc0010f6a 0x43da8bc3813a 0x156c4fe86f6979f 0x29f4270826d04f6) (w 0x1b64367864f0d66 0x1c5c52485cb0ebe 0xb4c58f878b179e 0x1e6c168877f0376)) (q (w 0x17143d38bd90b8e 0x29725e7c0010f6a 0x29c2c5838d0996 0xd9c3d886f707f2) (w 0x138c13e827b00b2 0x193c3598a7d041a 0x6ec2e586d90d9e 0x1e2a265c77f0372))) (q (q (w 0xb4422a84cb1446 0x96400087b517b2 0xaa415d826304c2 0xce2511c5c50f4e) (w 0xc0c33b873b02ee 0x16a42e587b90db2 0xc94196878b0ebe 0x2f645118bcf0616)) (q (w 0x43da85c50f4e 0x280e0fb8a028e77 0x288e12d82650995 0xb5413082590995) (w 0x1e2c50187a71446 0xaec3dc87a305ee 0xaa451d85a90b56 0x1ed422a82d10e76))))) (q (q (q (q (w 0x280c3d144cb8002 0x132c28085070f4e 0x1ed4154873b1476 0xb443bf84550002) (w 0x28ec50186308997 0x43da82a90b8a 0x16ac3da473b88aa 0x3b43c74a238002)) (q (w 0x132c05981f50d12 0x297651e80010f6a 0xc943c58005000d 0x1c5c52e82d50616) (w 0x3cc51187a3013a 0x132c05d82a9147a 0x9ac4fe804c800b 0x184136855b0dee))) (q (q (w 0x1acc09b8a7d09c2 0x1b64367863f0c9e 0x3cc16780b30b96 0x140426580bb0376) (w 0xb443bf873b0f4e 0x1ed400285c70252 0x19143c5404d8002 0x1341698325065a)) (q (w 0x1600285c70f36 0x132c002883b0e2d 0x1a22002c0010f6a 0x16b43cb80ed01ba) (w 0x1ed4265800503ea 0x19e435d40058002 0x1e8c2a487aa809b 0x23dc3cb409d8b56)))) (q (q (q (w 0x9ae2d485ad0f72 0xd5c202816d0035 0x152426784cd1572 0x130c22a826a82db) (w 0x14043d385070f46 0xb443bf85090f62 0x1e2a167c0010f6a 0x10160b981ad0672)) (q (w 0x10e43af8a310f35 0x1bdc13d878b064e 0xc2c4ea8143080a 0x1b3c4608677114e) (w 0x193c106805914fa 0x43da85cb0db2 0x1dfc16781b90376 0x15243d1440585a2))) (q (q (w 0x162c22585ab0c06 0x9ec37b83f90b1e 0x15743d88b1f0f16 0x17143d384e10ab6) (w 0x1b3c3598455080a 0x1b643278a7d04da 0x6ec00087b50b96 0x2f0c168877f059e)) (q (w 0x1eaa202c0010f6a 0x12642f344cb8bee 0x1b3c460879f0c8b 0x1bdc1fc858b0ab6) (w 0x6e40dd820d00c2 0x29f413e87b104da 0x172c3c586d90c9e 0x10143da82cf0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x422a82d10efe 0x1ec41fc85910996 0x9b422a878b04fa 0x1c5c03086f714fa) (w 0x1b64327820d080a 0xb3c0dc81bb0b96 0x43da82d10efe 0x2743d844cb963e)) (q (w 0x1a2658f878b04fa 0x1b643278a7d0996 0xb3c00087b50b96 0x29f2265c2d10efe) (w 0x172c36c864f0d12 0x1dfc16780010f6a 0x5b4301468985a2 0x158c514843303f6))) (q (q (w 0x5b62e383730986 0x156c0b684e10f4d 0x1ec41fc85910b16 0x1eb40dd878b04fa) (w 0x1eb40db866104da 0x1dfc22a80010552 0x18c4167800505a2 0x1bdc265879b0d12)) (q (w 0x834202871700c2 0x1b3c32786b314fa 0x6e40dd85cb0db2 0xb443bf80010f6a) (w 0x18409d4001859e 0x142413e8a7c800b 0x6de0dd891282db 0x2e7a0dcc5a50575)))) (q (q (q (w 0xb3e0dd89131162 0x130c0e989570f1d 0x13f428187a70f46 0xb3e3bf82cf09ea) (w 0xb462d6843d0f2d 0xb4616884490f69 0x2f32202c99d083d 0x43c381bb086e)) (q (w 0x6ee11082d10f3e 0x8863d184c304d5 0x13d428085070f4e 0x14243d8426b8b96) (w 0x1e5a135c5cb04d6 0x2743bf87a311c2 0x9ac27a84f90b5a 0x16ac110409d8b96))) (q (q (w 0x6ec3da85cb09ea 0x6dc17b878a8443 0x1e1c11086d90cd2 0x1b3c04e42218002) (w 0xbdc3c581b71162 0x43c382210f4e 0x5b204ec1bb0f6a 0x2743d8826b1522)) (q (w 0xbdc3c581bb0f6a 0x1e1c17b878b059e 0x1ed404e87b10002 0x130c55a40018376) (w 0x5b60e58218813b 0x11620dbc25d1401 0x7b457242218932 0x1ee40dd862684d7))))) (q (q (q (q (w 0xd6420b40018002 0xb3e0be8a988377 0x1ed2168c37509dd 0xab416a44558b5e) (w 0x132e2338aa688b3 0x97c00085bb0f05 0x6b60d6834284bf 0xce2313c28513e1)) (q (w 0xeb423946318632 0x1e0c12f84548d13 0x64c25e40018002 0x1714501425f8932) (w 0x1aee1ed84be88ab 0x126416980f3083d 0x16441e7856c8def 0x27d44f9456d8b12))) (q (q (w 0x1c8e5b887228e2f 0x138a39dc0e5148d 0x16f405a475f89f2 0x1dfe2e28a12816b) (w 0x2dba3c1c5f1119d 0x145c13547878a2e 0x14d629a854684d7 0x2e9a2a3c1831611)) (q (w 0x63c1e4478b8506 0x1e3e28b8b6c8793 0x12ce25983a10969 0x12d6276859509e1) (w 0x21f2276c2ab172d 0x1c3a278c5010a0e 0x211a3cbc7d700ee 0xe523cdc7d700d2)))) (q (q (q (w 0x12ba3cfc46108ce 0x2ba2257c001018a 0x16c10647a38036 0x41aa47a783ca) (w 0x1f040f182c686ab 0x2cfc26a881d03a6 0x16dc1a9881b0a92 0x23cc34e8669081a)) (q (w 0x1c84080841f0d2e 0x11ac5dd46978fee 0x112440c84990d2e 0x205c2958a61089e) (w 0x1a5e2e488d7086e 0x1a5a3d5c52d1369 0x17c418187450192 0x113c3908443102a))) (q (q (w 0x1eb607b84208d2f 0x4d23d8c52d14c1 0x149c10c47b59176 0x20ee08081368f73) (w 0x129c45dca170b95 0x23864408abc919f 0x2c0247bc0f7083d 0xdfc20b499d81da)) (q (w 0x18b406949d5933a 0x22a069c0010c12 0xe62088039077a 0x228a045c49910d5) (w 0x16a444c44119356 0x1bcc23887108c5b 0x27d62d5889893e3 0x129c20f49fd9102)))))) (q (q (q (q (q (w 0x284e2d5886e9407 0x21e250bc5a910f5 0x62c39c4a238b52 0x6043794a298dea) (w 0x1be20c0ca2902f2 0x1c2c00b80110036 0x40c08380d29453 0x23ac4f94a478202)) (q (w 0x29760c78b1c91d7 0x29f618f81050591 0x5a2250c4a10bcd 0x3ec5014a918346) (w 0x3ec251841e9407 0x2a66341836c8947 0x12f2553c5a1082d 0x192a1d6c4bf075a))) (q (q (w 0x4304464b8002 0x1836000860c8c13 0x183a30bc0010c2d 0x430a460f8002) (w 0x194e00086528c2b 0x89232ac0010ca9 0x456b42258002 0x2476000891c956b)) (q (w 0xe4a55ec00115a1 0x400443938002 0x60008a688013 0x2162534c3191745) (w 0x1ec2568c85d0be2 0x13e440247b18be2 0x19fc3504ad79006 0x218a350c6890cff)))) (q (q (q (w 0x272572c86116fe 0x9dc48e409d8a1e 0x144427542778c26 0x23c2574c4c303e2) (w 0x1892478c55d09ee 0x1ed2031c0630c12 0x2c0606486258202 0x6c00880170e91)) (q (w 0x185c1ca4b0990ea 0xcfc1868abc963b 0xbc10c4b1f8672 0x14742754b6d843a) (w 0x26b25b7c5a30b32 0x183408449ad837e 0x5ec07d87b48213 0x125c24986508c1b))) (q (q (w 0xb5c0f4899896e3 0x2dca4ccc5c105a6 0x3b420b4b738b8a 0x2e5e0f884f296ff) (w 0x2ba25cfc5a91139 0x269c2f54ba38b8a 0x2f0e1c284cc974f 0x215a5e6c5ad1131)) (q (w 0x19e41b64bcf8b5a 0x16dc42b46798ca2 0x2f662d9885697a7 0xb0a5edc5af0fdd) (w 0x78c07c4bdd83c6 0x14f429c8b8a81f3 0x227417b87ee9717 0xf8a5efc5a90b5e))))) (q (q (q (q (w 0x126425283af04a6 0x282420f857d0942 0x94e41e85330aba 0x2e2a1d7c63f026d) (w 0x112443a43e38a4a 0xe741f1848c894b 0x2d1c16b43e3874e 0x16cc44e4be385aa)) (q (w 0x2b1e1198ac697cb 0xaa44538b4705a9 0x150c24c89e2968f 0x220423f83e28a87) (w 0x17942dd85b910ae 0x1fbc17e853f0a72 0x2f7c44c85f5158e 0x110c24643e3913a))) (q (q (w 0x12361d3839d0892 0x169a4f1c44317b1 0x14f429f83fd0b8e 0x278c31643fd8552) (w 0x13921f1c3e30c5b 0x185c54c4ac78202 0xb741b389ce9533 0x2f6a4e7c5c509e6)) (q (w 0x16ac4704be78552 0x2fae2dd87ee97d3 0x16b442b8b8b17d1 0xe761d383a3073a) (w 0x2fa629c853f0bc9 0x2fb62678b9d0999 0x161a081c103083d 0x2d443a85fd07f6)))) (q (q (q (w 0x2fbe29e85390a76 0xfec2c385f7173d 0x2fbc44c85390a76 0x8cc11682a3054a) (w 0x13344404bf187c6 0x14f429c837f0b56 0xa8c1528bef1132 0x2fbe11983e3045a)) (q (w 0x2fce082818315b5 0x5bc0b881970299 0x13c5f98777029b 0x219c258801300a6) (w 0x170c404832f03fa 0x14ec27484b50b8a 0x14f41d383a3046e 0xa8c5f8887504da))) (q (q (w 0xf8c4108233045a 0x64c0808ada82e3 0x12645b0842283fb 0x5c65f78170865f) (w 0x27f256dc5ab1101 0xa940b885130a16 0x5c61f18233045a 0x5c428d851113f9)) (q (w 0x220448384ce8a27 0x14f429c82370466 0x27f657886d8920f 0x16bc2d589070fdd) (w 0x22645f7c17115e3 0x21d429d8513016a 0x144456d45138a7a 0x22620b8c17117de))))))) (q (q (q (q (q (q (w 0x144c0b88bef8892 0x14ec2e28b9682e3 0x22e444a45138a7a 0x2eaa5cbc70b053e) (w 0x19dc1f1882104da 0x2e5c4454bf18db2 0x94a5cbc8c102e2 0x13f446088af04da)) (q (w 0xb52129c1711116 0x278416c4bf38552 0x2fba5fac5c10552 0x10dc4334bf795e2) (w 0x208413681fd17f3 0x21d4227873107c6 0x10dc5fa8bea97f7 0x2fdc5fd880910ae))) (q (q (w 0x1cc25fbcaf11132 0x110c5fb4bfb889e 0xc225fbcaf11132 0x22025fec2bb01be) (w 0x10bc5ec4bff8b72 0x17c45f24bd990ce 0x110c1fc88570b0e 0xa9415185390a76)) (q (w 0x2fdc11983e3045a 0x2fde18c877697cb 0x1b6433481e31225 0x30060798bc89227) (w 0x2f9444c8b8b15b5 0x2e2e5f28899179e 0xcf20a6c30b0299 0x15bc5054be58326)))) (q (q (q (w 0x2e2c119822d054a 0x300e5c5853107c6 0x2e2c27a8bf10b95 0x2b6a5f8cc031132) (w 0xff442b4c058a42 0xff62d785ad0fde 0x300c44c8bf11012 0x2084136833697e3)) (q (w 0x2e2c27a893b07c6 0xcda603cc031132 0xc2c2e586d90cee 0x2e2c27a826d05a6) (w 0xf8c4108c031132 0xc0c5a989aa9813 0x19ac19f81850eae 0x1b6408e81170cee))) (q (q (w 0x1cc452485cb0eee 0x22645c584f504da 0x219c1f188211806 0x2fda335cc0917e2) (w 0x20843358c070222 0x2c92335cc0907c6 0x19ac5ed4bf78616 0x1b3a335cc031132)) (q (w 0x26c15285cb172e 0x13d41168233054e 0x300c44c83e31716 0x19ac4048315172f) (w 0x2b6a603c3e31042 0x22645c58adb8a46 0x172a603cc071806 0x202460387d31226))))) (q (q (q (q (w 0x222c5c584f50cd6 0x2084601889902e2 0x2f9c404466b87c6 0x13d43e985cb1226) (w 0x22640b8888b1716 0x19ac1f188211806 0x300c44c8b8b15b6 0x94c59288088cd7)) (q (w 0x2e5c04d830b062a 0x1a1c3358895054e 0x8b42e586cf0daa 0x300c44c84f50466) (w 0x2fc443383e31042 0x84c26742539716 0x94c29e8539042a 0x1ddc0a689348cd7))) (q (q (w 0x1cc424c896d0326 0x10f422288750962 0x9b41d383a3046e 0xf8c410822d0546) (w 0x80402780530026 0x8cc129842d10ce 0x14042e586d90cee 0x13e0b8888b0fa6)) (q (w 0x13c12982150739 0x85410984d4809f 0x13e0278bce829b 0x25fc2d3840f17a5) (w 0x14fc10185c10552 0x84c0b8853d0466 0x854483804f1132 0x13c5f7421384a6)))) (q (q (q (w 0x9b40c98632842b 0x20240f083e31042 0x85443a821303de 0x13c44c8bfb04a6) (w 0x1fbc3358bfe8427 0x282c53042138426 0xf8c11682a50ade 0x84c027889903fe)) (q (w 0x8560b882530466 0x8542f88bd91139 0xaa42d384090832 0x14fc20585bb0fde) (w 0x8b4152853d074e 0x1704100801307c6 0x94c119821303fe 0x5c6027889902e2))) (q (q (w 0x22640b8844310ad 0x2864322404f809e 0x219c2ae84990202 0x2d444585cf0b7e) (w 0x13c2c488950a7a 0x113c39885390a76 0x29844044171894a 0x278c44e417182e2)) (q (w 0x17b20ffc1710bea 0x126408083151026 0x80447889068427 0x102452f80130616) (w 0x2fd42d389e103c2 0xe9c119853f0552 0x2d444585f1112a 0x14ec0b885f310ea)))))) (q (q (q (q (q (w 0x215c5f585c10a7a 0x126410988090886 0x2d4445855d0832 0x17c444a853d0a76) (w 0x7fc410844f0e62 0x2fe40b885f310ea 0x2542116cb07042b 0x22042668449070a)) (q (w 0x14f429c853b045a 0x8540ff8171009e 0xcbc26e897082e3 0x40418a82130932) (w 0x14e424685e483ff 0x2c1c2fa82fd0a7e 0x8542928880842b 0x14c40b8421582e2))) (q (q (w 0x282c0b8422d8fa6 0x8de579833e8467 0x117c24c8bfb0326 0x9f429c853f0bca) (w 0x8cc10a8821045a 0x150c44e425390ce 0x8cc13e84f504a6 0x222c11682151042)) (q (w 0x5c429288810a32 0x10dc0b885cd10ce 0x8564e9861482e3 0x27ca0b8c1710949) (w 0x2f545ee422d92d6 0x22e449983368467 0xa8e01981da84a7 0x5c444c8bdf1041)))) (q (q (q (w 0xcbe24c8424854b 0x100415781170d25 0x7941b5875e866f 0x21d41fd870a83cb) (w 0x162a1d1c193031e 0x13c29c853b180a 0xe9e0b88899112a 0x10401383b10725)) (q (w 0x27c050820f0276 0x114c24e827b00c2 0xfe426084bf0e16 0x18ac47f83a707b6) (w 0x1b6436b863f0c9e 0x1f4c41e85330b96 0x17dc43a82a50326 0x226444a862d113a))) (q (q (w 0xe72013c73102e2 0x5c444c802709ea 0x1060b88bcc804f 0x14ec01383f50b19) (w 0x27e44a804f0a72 0x23fc260845f17d1 0x27c43a85cb0dae 0x163427a83db0746)) (q (w 0x14e429d80270b12 0x1cc41528895009e 0x18b444e81711132 0x13e0b889f4804f) (w 0x148c04fc90717b5 0x13c0b888991102 0x2f6a013c027112a 0x1d5c0b888990606))))) (q (q (q (q (w 0x19dc19f8731030a 0x226428485cb0db2 0x9c3e9827d02e2 0xa940b88899173e) (w 0xa9632a8a6e809f 0x185a1cec42d10cd 0x144a1d1c0f701fe 0x27cc20e888b06ce)) (q (w 0x2ee457843a7804e 0x230445783a68763 0x226402783b10d9e 0x29bc25f43a782e2) (w 0xe9c1fe88668763 0x22621d3c1711132 0x1cc408081711176 0x13d4281809e87c7))) (q (q (w 0x5c444c8027009e 0x13e46089f2804f 0xff62e5809f8d9e 0x219c020842d10ad) (w 0xe9c404802707c6 0xe9e4578b4a804f 0x27321f1c5cb0d9e 0x10f442b440988e2)) (q (w 0x9a212c8750082 0xf416340278932 0x9c212403d8202 0x9e0208857073a) (w 0x10618b830f0ca5 0x50a1cec3270685 0x11145e7442583ba 0x9e0b88899004e)))) (q (q (q (w 0x172a0b8c3dd0f3d 0xabc3484453905e 0x12964578bc8891b 0x3fc09b45138d9e) (w 0x364346413780b6 0xdac210453381ce 0x179a210c3a30c2e 0x280229cc41d0796)) (q (w 0x2f1c20e453b84d2 0x14fe17b8bba8a7b 0x1df22a1c2750449 0x221a2dfc80f14b6) (w 0x51c0b345cd85ee 0x17a426e82c8828f 0x152429085908bd3 0x18b60138a408c57))) (q (q (w 0x265a319c1fb09dd 0x6fc11c46458b26 0xb5c16c8321064a 0xa4108466b804e) (w 0x71c15940298042 0x1d0c17e87f68d23 0x152429084d48d27 0x1c2e17e87408dab)) (q (w 0x1cc62fb85f91031 0xb52122c0310489 0x1af23abc1c1037e 0x166c266475f8226) (w 0x1f4e28584cc8eef 0x1f4a3f7c55303b5 0x23243f887d38986 0x8e2404c7e90fd6)))))))) (q (q (q (q (q (q (q (w 0x9c4684239804e 0x1c0601387009027 0x268a410c02712a5 0x9c2ac482f804e) (w 0x20f601389868ab3 0x25ca176c02705d9 0x9c3304857804e 0xba601382e88cc3)) (q (w 0x281a433c02712c5 0x9c4be4875804e 0x222e0138a529103 0x25da369c0270da5) (w 0x9c51b4895804e 0x4601380109133 0x5a14ac0270529 0x9c00d4017804e))) (q (q (w 0x227601389ec8037 0x2ca214bc027052d 0x9c14748d1804e 0x1e3e013878e851f) (w 0x26623d1c0270f45 0x9c4d648f1804e 0x241e0088790804f 0x15fa499c11d05a5)) (q (w 0xc44329495184fa 0x194e00d86bc8623 0x254e0e985231665 0x241a4b1c1e90cc1) (w 0xaea483c01b002e 0x8624b5c1c1037a 0x153426a496d8a46 0x19824b9c523039e)))) (q (q (q (w 0xa3a3c5c1d30f16 0xa3c1a1497785d6 0x1b4c1478a6492fb 0x14a4599498785d6) (w 0x14445d4499783a6 0x4400b86529333 0x47408b868c8ca7 0x1cac06787e69347)) (q (w 0x27360c786f2935b 0x2786291854909a9 0x278e39980cf0fe1 0x27b63f480cf0e59) (w 0x27d61f4836f1151 0xa7e14f852f0439 0xb62503c1d31331 0x28a4f5c1bf13d6))) (q (q (w 0xa4c11c4a0b8126 0xcac11c4293850e 0x25dc1ce432b865a 0x6c00b801c873b) (w 0x27bc38f401d8022 0x27be1d9838c92ef 0x1c4c06c80e70e49 0xabe1578790946f)) (q (w 0x85a3afc75f101d 0xc8411c4a418092 0x29961548b7294a7 0x14745b985a30ff5) (w 0xe8c1e2839495b7 0x33425f8a93075a 0x2bc61a484990256 0x2e62579cbbb104d))))) (q (q (q (q (w 0xbdc3dd4b0783e2 0x24ce0f78932964b 0x24c2594c2f70eb9 0x2cce18088950656) (w 0xe725a5c2930439 0x87a0d2c5fb034a 0x74c1738529051e 0xbac147888a873b)) (q (w 0xc945294b8b85f6 0x45c08e874894a7 0x2e7e1818750972f 0xcb44984bb9910e) (w 0x2ea60e98ba89777 0x17145de8a0115d1 0xe0c1568b4a95d3 0x14bc0f88adb16e6))) (q (q (w 0xcac0b582389697 0x7045b987a882d7 0x148c2a48776978f 0x1ccc3968777964e) (w 0x24b456d4bcd8e6e 0x6f44bf8784925b 0x47408b8846979f 0x2f5650084ea97a7)) (q (w 0x2f663ad80c90e69 0x21ea355c6ab0af9 0x1caa5edc75d1646 0x18525efc74f0192) (w 0x99c5004be781fe 0x2b6c5b98b6f05a6 0x2bc420e4adb83e2 0x2bc64c888ff083e)))) (q (q (q (w 0x22f620f830b1179 0xaa4522866b1131 0x58e0b186608cd7 0x5825b7c32d05d9) (w 0x290409241618396 0x7a416a8b6f04b6 0x29062e082a905da 0xbcc3308a531261)) (q (w 0x58e154816296df 0x239e20f88e71349 0x1e4a2c1c5830c09 0x2d2c50047938a62) (w 0x146c45a87fb04ce 0x170416c85a305a6 0x1e6c05982d29697 0x2aec10c821b04b6))) (q (q (w 0x74c3b582050a52 0x228c442889503d2 0x1dac5dc4b738f6e 0x290418187ba9773) (w 0x146c34c4a4183a6 0xbb25f5c5f317d3 0x2fbe51e82d9037e 0x1264235818d128d)) (q (w 0x2fc62db875110de 0x14cc24c88bd14ad 0x10640798a4110de 0x2fbc0a88bb901b2) (w 0x160a299c5c10552 0x7a410f814d112a 0x3c55d8071006a 0x1dac0e980b301e2)))))) (q (q (q (q (q (w 0xccc20580f317e2 0x1a9424c88ec806b 0x6fc44a8bdb10f6 0x297c51e82d90616) (w 0x113c5308533006a 0x170415485310892 0x16b42d985b716e6 0x5362e6881a806b)) (q (w 0x7a4299c895104d 0x3c40078abb02c6 0x1dac059813d1482 0x1064205814d0a4e) (w 0x2dbc299413d8b82 0x4f451e82d9037e 0x2dcc2e082a9006a 0xd62d685b30b6e))) (q (q (w 0x27cc2f38b630fd5 0x5360e789bc827b 0xb64169832b0b46 0x138407d81e10eca) (w 0x113c3f588370e3a 0x107c1b380f3177a 0x1bac4b386b5083a 0x17cc3f38499027a)) (q (w 0x1ec429387f114c2 0x1e143fa87e90b82 0x16cc2db80350fe6 0x1dc14f40358b5a) (w 0x14ce2b284ea853f 0xfae1f583f30f5d 0xfce14381eb0439 0x16322c1c4ab0f5d)))) (q (q (q (w 0x12644a345cd8ace 0x12645b0841e8d6b 0x1c3a4dec10111db 0x17dc5934a418156) (w 0x152429184ce9577 0x2d6628e8b5896c3 0x86c10f82591129 0x74c03c852916df)) (q (w 0x2f6e44287b71773 0x1e0c28315000d 0xc0c412875b17b2 0x228c5f7c73505ee) (w 0x203439a81010b66 0x16cc4518bdb0b5a 0x2f6e01a85ad0b6e 0x2dba085c10b0db5))) (q (q (w 0x2f6a5b7c1d31272 0xebc34e4bf1889e 0x2fd62d9880e875f 0x2f6a4dcc9b9116d) (w 0x2fc44c14bf98892 0x2d660348b5897f7 0x2254508825d0431 0x22a205aca25016a)) (q (w 0x2dac585839706ca 0x24fc1ba84b504ba 0x9aa0f9c06903e6 0x21ea454c7870706) (w 0xda42734b0b8b66 0x1af2273c49707ba 0x251a5b5c0e701b2 0x16dc4374bff82fa))))) (q (q (q (q (w 0x301618189769807 0x7ca603cc03137a 0x7ce29885bd0f56 0x12640c9862515fd) (w 0x1b82312cc071806 0x2fec507862505ee 0x18965f8803517f2 0x2fd2370c0770e21)) (q (w 0x11244c08b0b137a 0x11ac5568826941f 0x6443704bf988d2 0x1eec4138947073a) (w 0x2fd408085b30932 0x283c4c08b0b17f2 0x2f6c5f880350892 0x11ac4c746e18c4a))) (q (q (w 0xc540c4872b0932 0x20ac17b8a370e42 0x283e38f87250de2 0xbdc3a780071031) (w 0x40441580bb01b2 0xd2a5fcc8010e92 0x2fee4b589971056 0x26f436d80d90e85)) (q (w 0x20403e8354980f 0x190c4798155081a 0x251c35886a701fe 0xd1437e84991646) (w 0x2bc4de846b0326 0x102c603815101e2 0x11ac29f407d8176 0x55617b87f68103)))) (q (q (q (w 0x1ad41aac1870a7d 0x1f404081550202 0x11245078bf917f6 0x2dbc034807100ee) (w 0x14c431284c70dc2 0x1f65f88bdb006a 0x20603e85b30fe9 0x1fa2321c49b17fd)) (q (w 0x11243f946e18b6e 0x1b825edc5ad00fa 0x1bb409e4bf180fa 0x1fcc48b871c97ff) (w 0x302603e85ad122f 0x302e3a082fd0fb9 0x1f6c08088ed0fb9 0x117c0c38946981b))) (q (q (w 0x1fc23c1c7830e16 0x26443768783027a 0x2fc424c8c0d083e 0x2f6c3f38c090202) (w 0x1f6c2d687f30102 0x1e3203ec03500fa 0x19c1a84081964a 0x148c5b78b6100de)) (q (w 0x2d8209ec1d309da 0x2f0c2c847838986 0x2f0e2dd807c964b 0x13525edc55b0969) (w 0x2fc629481d506ba 0x1342478c32b11e1 0x43c0854c098b2a 0x43e24d8b848217))))))) (q (q (q (q (q (q (w 0x24062608901067d 0x80a607c2f90699 0x87c10d8c1184b2 0x45c08e86bc9827) (w 0x6441f084c0982b 0xa3c1a08458982f 0x116619682dc8683 0x306602c83670719)) (q (w 0x86260dc52714c1 0x87260ec1bd037e 0x307e0f887fb0706 0x2c72610c4491001) (w 0x13ca58ec36b06d2 0xd9c5ed4c238b46 0x654140833c97b7 0xa441428238984b))) (q (q (w 0xc361868310984f 0xbec175881312f9 0xa0451f419d833a 0x20f414987f88623) (w 0xbc6291854905e2 0x8e2306c4a70c19 0xb742d182ad0a66 0x2692299c5c50656)) (q (w 0xa04355897d832a 0x9ac41e4a3f87c2 0xd143d8884084d7 0x6f45b087b29853) (w 0x30b62988a609857 0x9b41084c2f9002 0x1cbc28c86989863 0x7841b389c29867)))) (q (q (q (w 0xb924e1c4eb09d2 0xb962b483d507ae 0x99c134895513f1 0x2012134c56b04c6) (w 0xf5e2e786990b82 0x1c724aac5251005 0x16ec2278c3585ee 0x30e62278720986f)) (q (w 0xb941344c37986e 0xb960c8861084d3 0x184607d817d0f69 0x125c4c5f51711) (w 0x269416d8c3b8322 0x78c2024c3d8322 0xbdc3f587db0202 0xbdc3de4c3f8932))) (q (q (w 0x149417b86e09883 0x1b862fa85bb0b9e 0x27e21d7c3af083d 0xa52621c36703c2) (w 0xc9c0d0834305d6 0x311e22487ca988b 0x30dc2e085bd187d 0x16ec62085bb0dc2)) (q (w 0x5d43da46e19786 0x1f9a0bac0fb094e 0x1f6a61fc44905ee 0x1b8461f4c4185ee) (w 0x126c30846e18b76 0x179c5b1881c8c23 0x107c4c886ed13e6 0x112440c4b638932))))) (q (q (q (q (w 0x16dc40d8b63187f 0x16ec3ee86971046 0x28f444a4c498dc2 0x3cc08087f71897) (w 0x1f743c68c371892 0xe4a624c6e10b76 0x132c549805b07ba 0x33409c8947097e)) (q (w 0x22bc352869d0c7e 0x206a626c499083e 0x3245794b6396c6 0x20740f18bca95e7) (w 0x4045e187c10b7a 0x1b8462485c10fee 0x1b863708c3f186e 0x26da5e5c5630969))) (q (q (w 0x30e461bc6e109ea 0x31260fb8532987f 0x1b843e0850516c5 0x2d8e08086971046) (w 0x2dba627c0770c4d 0x16dc40d8ba9070e 0x207437084f516c6 0x30dc61f85bb0fba)) (q (w 0x1dfe3bf889496c7 0x2bcc30887690552 0x1e342ec8b630fee 0x20742dd87dd187e) (w 0x178426a4611986e 0x2bce0e98b6f070e 0x13dc3e0881b0b9e 0x1a5c411861109fe)))) (q (q (q (w 0x1b8427a85bb0fba 0x23342e74611986e 0x184637084f50c22 0x1cba466c44f0e35) (w 0x2ea62de8b63889e 0x133c17d82f71739 0x1ccc2a48c37899a 0x13fc22785950e5a)) (q (w 0x2c9261fc4f5040a 0x2c962fa8549053a 0x62c1a1829b0de1 0x1c544098b1302e6) (w 0x2c94399855d16d2 0x53417e871308d6 0x1c6438f872d0932 0x113c2fa85c10b2a))) (q (q (w 0x13d45d48c3f119a 0x238c2db86110dc2 0x11243f34b258b92 0x12640c38b0096d3) (w 0x310417b8b690e16 0x1fa2580c5c10b76 0x2c045924ba985ee 0x90c0ed4b018c22)) (q (w 0x30e65808c38964b 0x16ec34bc6970fb9 0x1b8427f8c3f9046 0x184458085bd103a) (w 0x1b8427b8c3e9883 0x2c0430885bd103a 0x2ec1aa8132987f 0x74c5b782bb00b2)))))) (q (q (q (q (q (w 0x1a7431f85bb0fba 0x112440c8499083e 0x31043e08c3f1036 0x2c043fb8c390202) (w 0x13d430885990b82 0xbec5ce43558dc2 0x130c2a484cd099e 0x16ec3f946118a1e)) (q (w 0x2c0612c84b48dc3 0x1fbe26687ef09a1 0x2e761ae81d909a1 0x12e461cc5710bcd) (w 0x22bc4c886a50dda 0x3106012840c987f 0x1c52628c55b0b11 0x2e1c3d24c53918a))) (q (q (w 0x6f40e187810a0e 0x28b45954c5589ea 0x24e4147821c945b 0x24e603c89389657) (w 0x315e3f885090f79 0x8623c1c1d30f05 0x74c0a6828f004e 0x1c62013c4c305ce)) (q (w 0x14244464c599272 0x7544cc4c5b8f9e 0x16ec38e499986ba 0x317e37789f298bb) (w 0x13ba630c2f70dc1 0x3ec3bd4bd597aa 0x18ae1fa862a98c7 0x1eca630c35518c1)))) (q (q (q (w 0x3156284820518aa 0x3182632c3270ead 0x19641594c618b5a 0x6960d287648cb3) (w 0x319e44184fd10f9 0x20742a484c3176d 0x1424280881b1046 0x31a627a82050a0e)) (q (w 0x26125e5c36f1795 0xf9c2c3498586ae 0x16241be8b0098d7 0x133444a85650b0e) (w 0x1e34280881d0986 0x162a1bec54909ea 0x16b44124b01850e 0x2de21aac35518c2))) (q (q (w 0x9642c44b798ac6 0x31b62b3858698c3 0x29f2630c26318c1 0x164253ec4a717a2) (w 0x2fb42678385047a 0x15242ca8bb6870b 0xe142664bb78a3e 0x6143a743858a3e)) (q (w 0x2f6e0f08bda97a3 0x166c2e98ad30471 0x147c5db85ce98df 0x26c637085f11362) (w 0x1c0259cc50b1671 0x2d243974c718656 0x2fb2639c55b0aba 0xeba5f6c5e50b36))))) (q (q (q (q (w 0x24521d7c0ff00b6 0x2d22332cbdd0cca 0x19541d84bdd84d2 0x15745a488048763) (w 0xe8c0b846558ab6 0x4d455584bd097e 0x19c433a89b311fe 0x31d602d813882e3)) (q (w 0x1fb40c98171067d 0xd543f8827d0fbe 0xcfa0b8c9170932 0x9f40c98af10cea) (w 0x245c3efc49906aa 0x2da43f887ed02e2 0x5c62dd87bd1362 0x11624d8c6210d21))) (q (q (w 0x246c53d445983ee 0x21c1e0491b8a6e 0x15441ab848b07e2 0x29cc50d83348783) (w 0x5c4370448b8932 0x11662e284589437 0x272231c2a908c5 0xaa4047409d8b86)) (q (w 0x42e088810a811f 0x27d2539c5151795 0x70c61549f580ee 0x18ae2fb862a94f7) (w 0x2de2569c5c515a5 0x1c8c0694b798a2a 0x426391810881a7 0x2a62404c5d91011)))) (q (q (q (w 0x7044f54a998692 0x20864b5882093d7 0x19e21a3c3470cf9 0x147460f46798692) (w 0x2c761a48b1c8cfb 0x2262013c511004d 0x104c01c489992d6 0x19162cf86448073)) (q (w 0x192a1bec37d18d1 0x17ec5c5464b8a6e 0x190e07d86429717 0x2dda05ac51b0169) (w 0x14ac4da4b778b7a 0x2f2e1858be4936b 0x22544eb80f31479 0x30ae28c8a60983f))) (q (q (w 0x257425f83c51531 0x18fc4b388ff1556 0x126437786eb0dda 0x3dc521830b0bd6) (w 0x64c1d787b501e6 0xebe1aa849909ae 0x27e2634c44f1305 0x2d2451d8a0110ce)) (q (w 0xaa42e083af18d2 0x1dfc3b943af96ee 0xaa461585f30f42 0x238c1d783550c1a) (w 0xb621d7c171075e 0x1ed40798a3d10ce 0x126415485c10326 0x16dc43e477f86aa)))))))))) (q (q (q (q (q (w 0x13c3528b229857 0x26d42db88830ea2 0x12642e08c2b0606 0xc0c3894c7786aa) (w 0x1ccc02786a51646 0x17045a283550932 0x1dfc63b8b63089e 0x1d3c0c28c1e8eff)) (q (w 0x1e8443b827d0606 0x1dfc2e089b50892 0xebc3bf88e306aa 0xfe437e43af82e2) (w 0x30ec2f885490b0e 0x156c32a863f1016 0x11ac5918b130d62 0x255440183030e86))) (q (q (w 0xd5424c81930b6e 0x1bf4227871e8dfb 0x112460146fd9842 0x1dfe1aa810111da) (w 0x9a24aac5bd1689 0x29444fc8b0500a6 0x130c28c85bd06de 0x27e4029816894a3)) (q (w 0x52c1d283750122 0x2c242e8847d0292 0x1e841e0819714a2 0x6144dc40538892) (w 0x1c1c24880530e9e 0x21dc1e488c304fa 0x1dfc2618b9d12aa 0x106428c84490ee6)))) (q (q (q (w 0x23b430683150666 0x14e1aa86fd0202 0x1d3a0a5c8ed1805 0x22dc0c281698606) (w 0x78c16486670c7a 0x404476831510e2 0x1bf4029844906aa 0x5cc13e848a80a7)) (q (w 0x2d244aa82690e66 0x1c542db872d0986 0x1cac47680f3020a 0x16f428c8449089e) (w 0xd5418a83330832 0x78c11088e284d3 0x9a41aa844f0e5e 0x5c41d786fd00a6))) (q (q (w 0x1ed40798c4a80a7 0x11243e584990326 0x311a110c7810b82 0x8843df810111da) (w 0x5c402988cd06aa 0x17cc5308c2080a7 0xab45254221896e 0xa142b882390bda)) (q (w 0x1bb410e84bf0522 0x22bc4c880770d4a 0x3cc473841f0df6 0x12643c281f115b6) (w 0x1e4a134c7f100fa 0x24cc08b879103aa 0x89c19681e911e2 0x2862148c785107a))))) (q (w 0xebe24c8b3101f6 0x11ac3b282910e81 0x13dc58987e9075e 0x1fc413487eb106e) (w 0x64c03e87b10b82 0x16ec3f387db0932 0x9a61aa85310442 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(2,10330361346455935025169),(3,2398324443506343591956),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(19,76473081517817778801025186),(20,10920940892388331790341),(21,515044718053547161499015979150),(26,6752269496495165317172),(28,547233879010451197975512285317),(30,11437373169105750794247),(32,1819512527936544812),(38,3006791),(39,227056735281246),(41,76473745325844716591947796),(49,19948751844240868136501252),(62,761165517469425716),(64,99516742074432),(69,1117010363385913439),(71,1031424932129742981),(78,130857387729111),(79,207265525981278),(90,5132066193685581301933579888132193),(105,15717068780756244143063044),(106,210560839303200),(112,689132662241525788),(124,93695551328666361425813529),(129,1540282755446136851),(132,16321605477540953080250372),(133,716156463525953590),(135,12986944727638753157151),(140,9150553421901131186296),(143,9150553435095270719608),(155,10330568516986596392967),(158,9335137994713458876569),(163,57430876234641815261855886),(165,68917036251238786025316374),(166,9335097462319832473769),(167,544759509646406076895413289100),(170,1139510773430091830),(174,28412966809682178847457300),(176,815246651652620424),(177,9076667379610643931298),(180,1139533863174537244),(181,4503148070659668846165739286274198),(182,8560104498502420471974),(184,76473745379914302614069333),(186,391830211957825556),(192,711654512695975969),(206,77380587377125211902304409),(210,5132006761078974153860047088025630),(214,9445602264932789985425),(219,131957435982001),(220,116010624778388),(221,1031445275242807444),(237,810742502202318980),(238,8412530547011919970441),(239,1026919682631049348),(242,108203325431501441642864647),(243,10847144912193109417990),(249,626472924034096129093510684804),(254,3579060199205053530137),(255,3800466176181140906009),(256,1035923583082487942),(257,1035927981531652230),(265,4058720593213074628633),(266,8215069155850231684807248299835396),(272,1139547610493493302),(274,1783483730447679532),(278,508963389050642502),(281,508963386902896681),(283,3579091739246523187232),(284,102266259734690),(288,10330415389651463372805),(290,98967322140813),(296,210013029539887),(297,508963387104280624),(303,12986944727638753157145),(308,626472922152262452472007016473),(309,626472017708679802698121625757),(315,152464114477142015958780054190553332850734),(327,869296994543542434),(329,1085469776657326242),(330,869296994543485073),(331,1085473625552068770),(335,132502493905041),(337,810742502202318997),(338,2292174757820739162940200808988716),(343,6752319077325906935860),(352,19647332212727234408218646),(357,3210048754887929675798),(359,12986944727638752878617),(360,9076843046387410321543),(361,104465886920854),(365,2892057),(370,10330613552982870114321),(372,106114550349981),(374,99517480583325),(376,633901773564567407697119690909),(380,1107994922022486151),(387,42540427911503349861769561325069213852),(390,14905446628856175190060),(392,34155954856766561614823441),(393,29319919527907518419558425),(398,210013029621791),(405,860288145685758111),(407,12618009843414642122777),(410,4058707070319363227680),(411,959367336615452819),(416,636375536251859229494211821730),(418,1491011),(419,32040223973969267557703684),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(426,139094060081216),(434,1026937276964839556),(438,1468229558850871302),(445,1035950524204638342),(446,5192923329040936136274417992335401),(450,633900564638779330363789836456),(456,1513271053555212304),(457,168797668150216573936684183442075429158916),(458,15053020595190753755202),(460,923326993851793540),(462,8449478080004202184840),(463,932334193106534532),(465,15089828501747556081668),(466,986377388634980484),(467,1860038328989442073),(468,119860593524899),(470,1585320401457225760),(472,479136350120297425260912114396912823926816),(479,1067447680156934276),(480,1139536613564719249),(484,2398355975300804935697),(491,1153058409374597174),(497,4464580491881843449881),(498,1157493281471881280),(501,9150598490336890331256),(505,8892375574860163776647),(510,544997684298965086),(513,9076816018191838306482),(514,423386197419933718),(516,12987070831177568067609),(520,138555109965948),(528,1012738319093439244299231444996),(530,564555368375268550273353826452),(531,116558433525784),(553,544992733879058464),(554,8781695141208258961583),(556,8523220018653901873302),(557,1008928926440472731),(561,959367338091946117),(582,63475357754257671850197139),(586,1585320401255530525),(592,210014103625815),(593,1540281106178498585),(594,227055661408278),(598,9150589481488032718968),(599,14942159953224739758086),(601,123160269340830),(602,1071984270166769830),(610,15436906723),(613,12987016787981436035104),(626,227052842434582),(627,34155954870289456265691158),(630,1031423831812808851),(632,1035953266741813289),(649,207264452108310),(665,4888635188480499354405059534512278),(666,307042076661112988414421516332),(667,25636462686),(668,1720563080452825167),(669,131957435981967),(670,103375185313605697942462470),(671,139100368142364),(673,119687567144357779625852969),(675,495449289687171103),(682,77380587633869427754893516),(683,1135039063399170220),(684,633901471333153050184327233708),(688,13503521126143398363182),(693,131957436039342),(694,77380144848956866029813934),(705,74961702855362755492569208),(735,76169447826614099730939934),(742,77380144848943670346776751),(747,138555311210682),(756,115463853218432584549589014),(772,1751936540138848260),(773,72845455256526777146785932),(774,391848903789715476),(775,1787965337157812228),(776,76473450461726244261494952),(777,277330608654923736974124138512),(778,1823994134176776196),(779,1842008532686258180),(780,959366236768223379),(781,117659824472149),(782,2793793),(783,3579082729298489376800),(784,3547445),(785,963862685744357416),(786,68915450200554063285362740),(787,62870599741582824055120008),(788,3481873),(789,1139543212245655728),(790,76473819180408546650243222),(791,125356540370998),(792,175926222782495),(793,74357498236005667501957255),(796,6715326459403781218327),(798,3514649),(799,3547417),(800,27807249368155464948416524),(801,436899747228540953),(802,1720513058646966366),(804,2531625),(805,115456548303288441397321772),(806,3481897),(807,3547433),(808,14610298737421724516418),(809,1135026966690889852),(810,75264081699513687138377782),(812,154484940767252),(813,2810177),(816,106115020210338),(817,9224480046622218576019),(818,4169428083101185531945),(820,3547447),(821,9076622342513583374484),(827,3547457),(828,32040297760945562395926534),(829,990912328840544404),(830,1040455771018887337),(831,12876304794493026664514),(832,3318087),(834,14942340130748496445506),(835,3481969),(836,105181121517887267174752284),(837,756685010740740136),(838,1026900988382969956),(840,1387137825308483604),(841,1139510765578272796),(842,1855545173246025760),(843,9335174030108284944436),(844,140754200363239),(845,23019241566),(848,20605184100368234344513846969725632540),(849,954843394345042004),(853,13023910283276955811888),(854,125358553669716),(855,864771401797632064),(857,3383655),(858,436899747228549142),(860,436900847075967008),(861,1585381974309847072),(862,1134987379439861884),(866,279807093712985176152765308945),(867,138553766936661),(868,1080944183911415920),(869,3023129),(870,963850593599782998),(872,3449209),(873,139101174349986),(874,1139543212245418148),(877,819735405523927094),(878,1035908187637710950),(879,3416445),(880,136351522422869),(882,106389641590200916993515552),(883,991299),(891,12618428730962988507223),(892,657604719426961424),(896,1040435979809554582),(901,1139516820676837404),(902,1080943079768596521),(907,197369921331294),(913,548888),(914,684627416702812184),(920,1157564208629153856),(925,815235655193903188),(932,1008886589873487968),(939,135252682399907),(943,76167972019532010070442038),(944,711649014467035166),(949,1031424932129874068),(950,968374537145335958),(955,77380587593330983257538729),(961,9335137995816191828137),(963,1085494515534733448),(965,633895426261130429244686745760),(967,633901773564598946088650817693),(968,810728206269186100),(970,53331683188767),(971,1116968032187777040),(973,9150242661430939549736),(975,123314344747336099095494722),(977,981897982156251301),(979,89464348038143194538647559),(981,1139547611433148585),(982,1540278906014343187),(983,1117012568181407864),(984,1139547611097129129),(986,3468379716618840883220),(988,9187509969790390550692),(994,7268841412844082880644),(1001,1085497268072390852),(1007,5131729436212864393198654137245717),(1008,8560329705973257527462),(1015,626467786025566774630070681732),(1020,77380144848956864486310063),(1021,8560329705973257527465),(1028,76471790025011701868167220),(1033,869299742987010207),(1040,9076622342513382047892),(1045,1031423831812767891),(1046,1040424433796546693),(1047,9445602257235269116061),(1049,15302557817),(1053,10330568524683177787400),(1054,139099899183261),(1055,824258248953725061),(1057,8855464076159304409142),(1059,1116972980930379896),(1061,1080990362527146085),(1067,76171182117838041390874820),(1075,139100369043623),(1082,77378373722804218773110941),(1088,77380144655275140729553056),(1093,77379554359460933129224351),(1098,139100369043618),(1100,9076662876011016405140),(1102,9445602259984048185489),(1106,8855473083358559150134),(1107,1107989974220185750),(1108,1108018014987870377),(1109,28412966809682178847457288),(1110,12618009843414641926169),(1111,3383639),(1112,3383607),(1113,3136194219649335025689),(1114,1071984270166614182),(1115,10330568524683647590420),(1116,210014305050686),(1117,544992735825420310),(1118,105009669398550),(1119,423386197889835039),(1120,3383679),(1122,5838921759),(1123,194071185047614),(1124,8744567407048492089396),(1125,8744711522236567945300),(1127,544992735355199510),(1128,9335137974922383736992),(1129,136901277941812),(1130,98964100251700),(1131,105561170018368),(1132,10268639316),(1133,136899398893592),(1134,83570937462808),(1135,8053751832),(1136,1026940575633997924),(1137,8053850136),(1138,98966314844212),(1140,23690330206),(1141,4169428084752600662048),(1142,436896996973273110),(1143,51681409089568),(1144,75262384554053699334561942),(1145,3416405),(1146,9335137996365948010692),(1147,1540282755445891091),(1148,105563384610880),(1149,436899747228860448),(1150,9076843046387410722982),(1151,3514721),(1152,3579082725450198679584),(1153,125356539822133),(1154,138553766936697),(1155,981897982156111924),(1156,100065826471990),(1157,210013029670967),(1158,125357210992693),(1159,391848904930623519),(1160,495431697299800096),(1161,1697913688730034217),(1162,1720437186975481918),(1163,98964099989528),(1164,1441187618577842208),(1165,508965588745044016),(1166,262470492037476332793191841836),(1167,188029843783767),(1168,1585320400987488288),(1169,1697892797337960480),(1170,3416373),(1171,194070111068215),(1172,10268639318),(1173,8855464059666629992472),(1174,8523220013705227059332),(1175,8781695141206178586793),(1176,855784546259771542),(1177,855784545857036423),(1178,423374103261872160),(1179,8892375584755768656008),(1180,127554691555481),(1181,21542936680),(1182,116010759012502),(1183,127005405552775),(1184,77380587593332631719485609),(1185,4169428067158266871840),(1186,227055460081686),(1187,3579091739247999451158),(1188,436896997979717654),(1189,1085473624411127944),(1190,35737819201568),(1191,1441205211435032605),(1192,111225344855152482161532969),(1193,8892362075606959333524),(1195,1044961022799683748),(1196,9076816018191502762162),(1197,436884901674139677),(1198,188022998622278),(1199,1445708812874547232),(1200,711652310518341665),(1201,7121267470700840804514),(1202,9297861642867715055701),(1203,3449175),(1204,188573828309086),(1205,12148039828),(1206,8892362064611037724836),(1207,227055460081734),(1208,51681207705638),(1209,1085493417432424617),(1210,76171182140357687318487176),(1211,6715317487940734992405),(1212,3449129),(1213,959382182504931349),(1214,12987016787982039916561),(1215,100617461989524),(1216,138548666343448),(1217,125354526810136),(1218,1139538264443338957),(1219,77380587377132908953485472),(1220,23690199102),(1221,9224412492627606724791),(1222,125358553333813),(1223,3579091739246523301920),(1224,3514711),(1225,76169411045732989051043988),(1226,25637150814),(1227,1031432078955454612),(1228,127008962322565),(1229,1544788004811014176),(1230,7859209291242790887558),(1231,8560320698775009263749),(1232,117661971955765),(1233,8412539543764673265764),(1234,12987016787982039646225),(1235,117658348167263),(1236,2398292919958219440136),(1237,16913301625),(1238,8264952076524132671509),(1239,8855139778500810186773),(1240,1950087778729795604),(1241,3449113),(1242,139104933036273),(1243,1139547611433074881),(1245,29319845686869884097691656),(1246,436896996973273113),(1247,864776896871931929),(1248,138550545711189),(1249,609138438975003871652071530518),(1250,12986944728738130296861),(1251,1337586683192983560),(1252,188029843808343),(1253,1441205211435089949),(1254,5756032705080064180249),(1255,56829324605287432133439569433671221335),(1256,116560447381558),(1257,10330424401798990340103),(1258,66498779337645340180627590),(1259,2398292919958219440148),(1260,1585320401323089952),(1261,226503757791264),(1262,227059285286982),(1263,1441187617638187025),(1264,9335137994714465509540),(1265,8855247886883912065045),(1266,1044961022799618212),(1267,210012559908895),(1268,9187334333253817720985),(1269,9076761955201610662040),(1270,8412526029114077519893),(1271,8744801638765108428936),(1272,9297861653862831333392),(1273,210014305050718),(1274,1040445326530781329),(1275,105565935476894),(1276,1121523316177813670),(1277,963857191877664901),(1278,207262103035942),(1279,1135013221117575292),(1280,131957435981998),(1281,188022327074841),(1282,981901280825409620),(1283,1040457421158785193),(1284,13577312604388730921008),(1285,53199193144132843315757192),(1286,9076870067985174544455),(1287,23112548380543378520045050295085869826616614101016),(1288,139104261415079),(1289,125359358943328),(1290,4464580488032411901977),(1291,138553498476640),(1293,9334863241596990316629),(1294,138552693194873),(1295,16913170553),(1296,1080990368634101844),(1297,136354475253856),(1298,124806717800596),(1299,136353669947512),(1300,981897982155816976),(1301,77380587570812985120686244),(1302,1080989266169765993),(1303,1040432131183132807),(1304,210012559884319),(1305,67102393539577835217404049),(1306,614081130122138649675026276472),(1307,6678405983748827086872),(1308,1031423832416747653),(1309,1108016912255041711),(1310,1107986125795221654),(1311,34156213156237184156049425),(1312,614081130122143145027645145104),(1313,1040435979809628310),(1314,99517749108884),(1315,215421516141055859897210675204),(1316,47833118138393),(1318,8191178623676855869590),(1319,47833118138390),(1321,869299743725289634),(1322,954848893111279751),(1323,1121500773102297223),(1324,9150620954452514644009),(1325,869295344537821334),(1326,1441187617906565137),(1327,1121500773102297238),(1328,140754200363191),(1329,15302295673),(1330,1040432131384615062),(1331,1157561459784024129),(1332,175926222774297),(1333,4169432591648816554025),(1334,210013231210558),(1335,123314603042287727034376258),(1336,64079746868077093224218708),(1337,132506654990502),(1338,10330320812410021150725),(1339,1441214007527940128),(1340,136354744402004),(1341,1139536611148849264),(1342,47832447107103),(1343,1116972981668618360),(1344,136354743648341),(1345,16644866260),(1346,9150454357554480742416),(1347,436899197338763296),(1348,1396149973036507155),(1349,9076667379610442522774),(1350,9076766464300138512543),(1351,968380035039142047),(1352,68010268423848631332905102),(1353,1585320401255964704),(1354,10921089541962830520356),(1355,125357211459648),(1356,3763487110841554223108),(1357,1867862),(1358,981897982156210240),(1359,136353871233108),(1360,292768064330792982),(1361,136354743689336),(1362,53199119357155448965939336),(1363,1022438075987951764),(1364,9298127387684947132540),(1365,10330559509787811454981),(1366,106115019800604),(1367,18858582120),(1368,210013029670971),(1369,8892402629997260832913),(1370,63472786966907651102848931733105393708),(1371,1720568578212225056),(1372,108312969494662),(1373,9335178533710396661980),(1374,14905446628855839596585),(1375,19932323944),(1376,968378385771700374),(1377,76170185763930494244798588),(1378,4464580457792821968916),(1379,1860034478551121945),(1380,544992733878943776),(1381,74356870862035935812698271),(1382,8154420226473410658320),(1383,1589788262325731336),(1384,9482747966750479745108),(1385,8892375605650314944687),(1386,981902380337037398),(1387,8486529194685113376822),(1388,8560149533948669903012),(1389,1080990916444233878),(1390,25637544030),(1391,136353737015382),(1392,1117025213370474616),(1393,1134993975838253151),(1394,70125593703468927250366550),(1395,1265564827913945120),(1396,8855477612800871088297),(1397,170428664832022),(1398,227053513662486),(1399,154485746229270),(1400,1062184593820167800035664404501),(1401,9482765992151152500905),(1402,257506036793998641153001570312),(1403,959366236432547868),(1404,27717525598),(1405,23690993758),(1406,125354929463326),(1407,125356540076086),(1408,72846562344937562890952873),(1409,138552693194853),(1410,609136625549358428175966994566),(1411,1040435979809603753),(1412,1008926177124515936),(1413,138553498271829),(1414,138554572144741),(1415,1139510773430009884),(1416,76471273520672990686781494),(1417,495449291633688608),(1418,4169428084752600760352),(1419,72845455265533977341075596),(1420,7674638256168252850309),(1421,1445715960505622566),(1422,262474421489161483201370275844),(1423,122113314174702019078856736),(1424,3088737),(1425,12986944724889839869981),(1426,98967322140804),(1427,9445872513900143747292),(1428,869294244354818076),(1429,8560158547195238596744),(1430,896320791733518471),(1431,855784546259615879),(1432,14093821435703349223455),(1433,76471310414200725155602582),(1434,98967321780264),(1435,140754200436967),(1436,1085497268072390820),(1437,1153058410315260133),(1438,1062977070912282837),(1439,1121526065091354820),(1440,52896666541324006669254792),(1441,6752265023136403062824),(1442,1139547611433148645),(1443,74357424264358147300638888),(1444,1121527164602982497),(1445,75264155491024371621052566),(1446,140754200355045),(1447,53198824209243672341971077),(1448,1035925232349929606),(1449,1031423832416821381),(1450,1540278906014588953),(1451,9224480049372071608498),(1452,127004935749767),(1453,10330415389651731947542),(1454,10330613566177009647636),(1455,12544222866020157857817),(1456,9335137994716478775460),(1457,136904633532440),(1458,8560329682331811217544),(1459,3579082729296207519766),(1460,136901278040116),(1461,9297974251003831173244),(1462,1044931881915957381),(1463,9335097462316812542088),(1464,119687567288493311217205314),(1465,74960153139682436136763492),(1466,959366238378950809),(1467,139104932995303),(1468,1108018014988288207),(1469,68009715161149554038136982),(1470,1697904892972556313),(1471,8117526774614708363397),(1472,3210048738393241862164),(1473,11843246591219194896409),(1474,12986944728738600329247),(1475,9335137996365948010660),(1476,1139547611433066689),(1477,9335065917327406284959),(1478,188022998622275),(1479,77380144857964063808102545),(1480,10330568524683647590408),(1481,1720428389808480311),(1482,1720437186975506519),(1483,8264965591174996852832),(1484,1040435979809603750),(1485,12987016787982039588881),(1486,1044961022799421573),(1487,1139536062197825564),(1488,71335183677961894102368421),(1489,1071983720276615337),(1490,77380144848956864553558185),(1491,1720492716003696702),(1492,1139536063003131956),(1493,175926222970928),(1494,1396163717603188761),(1495,1612350795918647366),(1496,138554573168844),(1497,210014103412791),(1498,4058720597062372016160),(1499,76473745681695617137934504),(1500,9335083925128846000281),(1501,824254950418931862),(1502,1040457421293019305),(1503,711647912471830561),(1504,981897982155882520),(1505,92915712581717),(1506,720660063086346385),(1507,824251651481321574),(1508,188022998622230),(1509,11806776448033617215513),(1510,5192841611395714041080515931176984),(1511,100616253898804),(1512,8264843959344669401113),(1513,9150409306713055330424),(1514,74357793388417197140197542),(1515,176477455261727),(1516,9150287705672744869909),(1517,1044962114592628775),(1518,2776769486675410286796626042761581515022450785),(1519,8264843990133075779605),(1520,1121496924677128255),(1521,74357424264358147099312296),(1522,11806353092076257017881),(1523,122406949266701350246432772),(1524,140754200354985),(1525,1139547610426384553),(1526,5192923327529889708908190853595304),(1527,626472619957624493910409011222),(1528,129757741392005),(1529,1107989974220185766),(1530,138550679609398),(1531,100616454529047),(1532,344403809019079484344199968196105786286105),(1533,8449424030210194456708),(1534,623979815102177205570130706585),(1535,1059751937709976021800594423860),(1536,188026622582871),(1537,125359358738517),(1538,76471273520703226719420437),(1539,30243608389191732653286089527446962201),(1540,1112516666678870180),(1541,1139509666066628636),(1542,58035154767046295742218265),(1543,74356280534697629862477956),(1544,1035927981732978822),(1545,70126183859670450447646854),(1546,9297983259302731743356),(1547,12987016787981905371153),(1548,1044949475913162761),(1549,1153058409173934249),(1550,127555161366691),(1553,9076870067983295602854),(1554,11806425167262682431505),(1555,837766848812695697),(1556,1139547606264709187),(1557,126459138850901),(1558,140754199961769),(1559,9445854485203150176310),(1560,10921269685947455537160),(1561,1153058404005888024),(1562,1139516818797789208),(1563,76473265998789109008048296),(1564,1720437187109699665),(1565,10330613552982870097937),(1566,34155733495824480477544465),(1567,12654975399053516062812),(1568,12544200348018799616005),(1569,1121523316176773159),(1570,77380587377132908483698833),(1572,4888635188480499367919156951507094),(1574,1382800027552985452269648450711185615348744213),(1575,7674633757517434577041),(1576,9445818463007429492847),(1577,711652309847171096),(1578,1139500324043431977),(1579,8855247895680609230900),(1580,127554691555352),(1581,8855473075661977755750),(1582,98966247743512),(1583,237502095745118),(1584,9445818463007429484711),(1585,9150296695277598482455),(1586,1107991623487479967),(1587,8855473108647326589028),(1588,136904499175448),(1589,9445818464107210014927),(1590,77380144848956864553672879),(1591,5132071149981424160061995609325730),(1592,8523220015354494574742),(1593,75264081564405698317262872),(1594,10330361346455935041543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692073,get4 s2692073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa46375896712b9 0x9a41d7c5bb122d 0x16ec5b4426980a6 0xebc1aa810111da) (w 0xc0c3ac426984d2 0x2b6c079894708d6 0x23ea1d7cb771016 0x2c44245cb1309b2)) (q (w 0x17c43d883d700fa 0x122a1ebc4990562 0x1f4181875908d6 0x126415883af111a) (w 0x15c403e43af87ae 0x1a9437684bf0bda 0xc2c20f88af1322 0x7c456d82d501e6))) (q (q (w 0x122e24c82b10552 0x16dc58986551005 0x122c181874308d6 0xf5e1eb84990b7a) (w 0x13dc589846b0ea1 0xd424c8c2b0aba 0xac4530830315e6 0x2fea01ac3550326)) (q (w 0x2dbc0348071180e 0x13dc589880308d6 0xd4402807d0aba 0x126415883af07ae) (w 0x300a01ac3550326 0x88401a8c2f15e6 0x2bcc4c140358a62 0xd4227871f14c2)))) (q (q (q (w 0xd602982690a62 0x52e080814b06a9 0x2dbc034807117f1 0xaf429884490296) (w 0x52e080835511da 0x1e40348071141d 0x14c46348b6f00ee 0xaf40a588e3096e)) (q (w 0xd60298269006a 0x12a42c140538dc2 0x227c29088f48297 0x290c2ca888f0aba) (w 0x17ac1a9830b114e 0x3cc47988c1081a 0x251c35386a5110a 0x63459185b71626))) (q (q (w 0x14c181875b08d6 0x21e41aa80350932 0x2252110c035101a 0x1524290858704ba) (w 0xfd42db88850c56 0x17dc02980350f6e 0x157454c425d8442 0x116444a42698abe)) (q (w 0x19dc19f43af8552 0x15742f386ef07af 0x1ed407983af111e 0x97444f827d0f6e) (w 0x1f5c1aa860d0ef6 0x20342ec85b716e6 0xfd601a873500a6 0x5ae1958a3302d5))))) (q (q (q (q (w 0x614206c3030eb5 0x137c1eb86b689b3 0x13fc2ae827d0836 0x2f4a20dc27d13ae) (w 0x130c28783af173a 0x13641fa841b111e 0x2dcc3eb860d0ef6 0x14c1aa87b70bb2)) (q (w 0x1cd412e889f101a 0x97601a85b7110a 0x88612e844b0441 0x14c39a810117dd) (w 0x158212ec0350442 0xc0c02943af809a 0x1d6c4938b2280a7 0xd41aa849900a6))) (q (q (w 0x97409488e30442 0x23fc591840c806b 0x14e24c890b0dda 0x1cfa110c1850269) (w 0x1d643a38755189a 0x97618185d90192 0x1c4c24c846b128d 0x1c4a12ec30304ba)) (q (w 0x9741fac18d0326 0x26d418180f317be 0x2ec5e785c10cd6 0x5c41588355006a) (w 0x1d0c52388ec84bb 0x103606480cd068a 0x30cc38981e312b5 0x25dc5ef840d0e36)))) (q (q (q (w 0x17c415883550606 0x1efc3ef880a8837 0x7e44fc44d9900e 0x26f426c44df86ea) (w 0xa226cc3550836 0x34c3278b6309fe 0x5cc0c686ef17ba 0x106463983350bda)) (q (w 0x1ccc13e82b10666 0x2c407983150932 0x231438a88ed020e 0x136438d89830e3e) (w 0x2f7a058c3550836 0x97405880d38606 0x2c6227803502e2 0x1fca0b8c1930671))) (q (q (w 0x1cd45ec80cf0606 0x2af419d425d806a 0x42430a8319063a 0x251c33b88c10086) (w 0x11ac35886a511f6 0x3440618b23031a 0xd415e83030eb6 0xd5424c8845112e)) (q (w 0x14c40640c38252 0xd5412e8a1b0186 0x14e05887d710f2 0x2c609c80590719) (w 0x6541f0895f1849 0x42622480528187 0x109220dc3150cc9 0x972212c2a90222)))))) (q (q (q (q (q (w 0x12dc47141098212 0x14e084812900a6 0xc6419e865b083d 0x42607d817b094e) (w 0x27b212ec3f9189d 0x303226cc0350b6e 0xd541998c1b019e 0x2ffa2c1c03500a6)) (q (w 0x17c44f1849915e2 0xd406787ed0b06 0x8741568c268b07 0x160c62e460d85aa) (w 0x112401a89ad09b2 0x1ec460244d9889e 0x1ccc18189ae8b07 0x122c03b87088cab))) (q (q (w 0x258410e897d122a 0xcb412d86a50dda 0xb5445789910616 0x3cc0f48499083e) (w 0xc0c44c889517be 0x2ec4b585c10552 0x13641aa8333006a 0x160c32a8c0500a6)) (q (w 0x14c26c8531006a 0x2f7c2068c688917 0x166415d830303a6 0xd405d82b1136a) (w 0xaf402984d906aa 0x26f443b440d8916 0x9a42f645838e66 0x251c47d88c1020e)))) (q (q (q (w 0x2c8c0c6846b0d4a 0x2bc181871301a2 0xd544de8499062a 0x74c0f9872481a3) (w 0x1cbc05a81d101a2 0x2ec4b5840b137a 0x14c26c8355006a 0x13642c1803501a6)) (q (w 0x2d61aa848b081a 0x34643789bd0e59 0x2dbc1ae80690695 0x1892069c9971056) (w 0x2d406980d109ee 0x25ac158840d0b06 0xd5429880350176 0x113c245805309b2))) (q (q (w 0x34637080b58892 0x225414981e90439 0x34c54041f385de 0x13d43db80350176) (w 0x34405a80531786 0x1f3427c87ce806b 0x1404438405389e2 0x14043ea40b58f96)) (q (w 0x142443b40d189fa 0x31543c040d38f96 0x27f45ed85ec86ab 0x2304457849912ba) (w 0x247c277440d8d9e 0xd62d680348917 0x13662ca85a305ad 0x13c62618ba11671))))) (q (q (q (q (w 0x160e3f484f90fd5 0xc2c2f646258b5e 0x12d42d1855b05ba 0x107c1b380f309de) (w 0x171445788c112ba 0x1f1449646558932 0x1cb427c872e8cb7 0x1e43c388948ccb)) (q (w 0x1e9427c87a88d6f 0x1bf64258c668dc3 0x1c263d985030f49 0x1faa3a3c26715d1) (w 0xb523aac7f109fa 0x70c44a81e915b2 0xaa40e984d11812 0x1e1e221874a8eff))) (q (q (w 0x22123c9c443109d 0x1f7e3f987c58b72 0x20ae42885b90fc5 0x1f9a41bc5b910dd) (w 0xd4415484b887e 0x20ac22187de9057 0x20ae07b87b48fbf 0xfe07f803f02b9)) (q (w 0x107a29ec6810a79 0x25ba340c53d01fe 0x2f9419a866d04d2 0x1072446c4990326) (w 0x230e25f83dd1532 0x216c466c449109d 0x212e42587e291c7 0x239e08e81170f21)))) (q (q (q (w 0x130c2f885490709 0x1044d886ee870b 0x20ac19a86150bce 0x16c13e81930932) (w 0x12841d848f580be 0x249446086b10d22 0xc5c31b86350c7e 0x23d419a813b061e)) (q (w 0x216413e83b18932 0xe14221882910aa 0x2d242ad8193006a 0x9f40c983b0870b) (w 0x238e22188e28763 0xe163ef8035070a 0x174c4c583ff0f5d 0x1154274823906de))) (q (q (w 0x91c4c285c50f6e 0x130c1ac84cd12ae 0x156c1d848f58a1e 0x13342a4889f11ea) (w 0x225c261850f06b2 0x203401a885b108a 0x245621e88788763 0xe1401a885b0762)) (q (w 0x110c3e343858fbe 0x235401a83850fae 0xe1601a88dd006a 0x20541d8c5f50d31) (w 0x1aae35584be8fbf 0xd428c84430fbd 0x1ac449048dd870a 0x4d248bc13b0c7e))))))) (q (q (q (q (q (q (w 0x126c07d84bf05b6 0x227c30887c485b7 0x14ec05246118fe6 0x23a425f83db071a) (w 0x1fbc2ad802f0062 0x143c1ac88f512ae 0x294c380453b8986 0x133412381a113f6)) (q (w 0xd644ab853b0fde 0x130c61e870f0a1e 0x216c3db84190f8a 0x1cd43eb87f3006a) (w 0x14ee308856f0932 0x61c308c2fd0eb5 0x203439a853b0fdf 0xe1646e8385104a))) (q (q (w 0x14ee01a891510b5 0x14ea474c5411455 0x19121c2c8dd070a 0x2abc09d46458932) (w 0x23d62d787da91bb 0x298c40483590fc5 0xd4404c5ab0b5e 0x1f72493c4d71243)) (q (w 0x1264461492d8b5e 0x4d402f80f71187 0x22bc47f81370276 0x1b6436786d70c7e) (w 0x135c49385090b96 0x31243694137870a 0x2cd2493c51505f6 0x1a8a09bc385026e)))) (q (q (q (w 0x3c00a873d0912 0x16bc3a049558032 0x1b5c47f825e92b7 0x172c284880892bf) (w 0x25de22f89d892df 0xb624c5c5af0fc5 0x24b24cbc1c1037e 0x16bc3f849ad8326)) (q (w 0x4dc17e89ac935f 0x61c4ad49ad870a 0x4de09b8385135a 0x4dc4adc5af0e39) (w 0x16bc1c24137870a 0x26b621e87e6870b 0x4dc01a83850fc6 0xe164b78b34826f))) (q (q (w 0x25be2e2899718e1 0x26c6255809502dd 0x11d623a84831409 0x120e261850f12ad) (w 0x2540b783cd0155 0x26e62d787e6879b 0x3cc09a86550c69 0x146c3d8819315b6)) (q (w 0xd442d884f102a 0x2f1c5a549e383e2 0x77a4f6c1f109ae 0x27f610c8b6d048e) (w 0xd9c2ad869b0839 0x2fa44428bbd1746 0x12143d74a0f8932 0x14cc3034a1988f2))))) (q (q (q (q (w 0x7c407980fb0ef6 0x5341b38b810f6e 0x64c2618511177a 0x283c2218825110a) (w 0x14ce09b89e30b72 0x21e2507c25b0471 0x4dc4f185330886 0x18d2299c03511aa)) (q (w 0x286e09a89e3894a 0xd4519c4430ff9 0x216a299c533101a 0xd45f58a47887a) (w 0x294628887c49497 0x14ce09b8a4b0a65 0x2db2525c5f517d1 0x2f4c156828f0a3a))) (q (q (w 0x17141938a5b05aa 0x2caa52dc7b703e2 0xbf417581af00ee 0x296c3db81f1130e) (w 0xf843cb41af9496 0xd0444f8949043a 0x171410281af0bf2 0x292c43c87b703e2)) (q (w 0x1dec07d817d14a2 0x292c3f9887914b6 0xd4525885b087a 0x6bc525880c835f) (w 0x720d7c1370a66 0x1d3a00ec479090a 0x14ce22f848904be 0x1fa2528c6550d49)))) (q (q (q (w 0x31bc5938a5b8b56 0x12fc22f83db1282 0x64c24c8a5104be 0x17142d787850fce) (w 0x276a4a0c92d03e2 0x12fc2e585790caa 0x1024edca510932 0xce43408a8184f2)) (q (w 0x19dc4578a99867e 0x12fc4ed86d90d9e 0x64c26b849914a2 0x1fb43f387f113b7) (w 0x24b44a081f10b5e 0x135c2b789209283 0x130c0ea899e9243 0x1724490860694a3))) (q (q (w 0x250609b81af1282 0x2abe1a8834d0ff5 0x2abc19581cd16c9 0x2e8a56cc11d022e) (w 0x10f43f147478e8e 0x6bc01a85af15b7 0x2a0419f49419282 0x14445314a818672)) (q (w 0x25060d781371282 0x25124f5cc6513d5 0x3ec09a8635094e 0x5cc5c585af0eca) (w 0x25722fdc5fb130e 0x2e8c1b3855b0d36 0x1f9c24c8a63177a 0xaba2fdc5fb0b5e)))))) (q (q (q (q (q (w 0x294c1698b9900aa 0x130c5de814d14a2 0x27ac2fd42af83e2 0x4dc20c85c51282) (w 0x18545404137835e 0x6bc09b88f48bf7 0x156c506841c826f 0x4dc4ad41af8bda)) (q (w 0x4de01a813711be 0x22bc21e8bc90fcd 0x1f8c47ac1010d9e 0x36c3c84941806a) (w 0x12d42cb83750376 0x61c2ad87411386 0x1bb422f81350bce 0x264461f81e10c7e))) (q (q (w 0x126420f84050d3a 0x130c4cc843d0fce 0x25042e5880914c6 0x147401a87e30202) (w 0x270e26b81370b5e 0x2502506c10115d9 0xd44e183850b5e 0xe9a4a0c13709ae)) (q (w 0x1fbc09a49c38932 0x2ba64e186348fdf 0x2d72523c035148d 0x291c43c8aef95de) (w 0x2632579c101104a 0x17cc21f86990a1a 0x1e4e01a87928d33 0x2bcc34c810115de)))) (q (q (q (w 0x235c01a8941026e 0x1fba34cc0351282 0x404523887915d2 0x1fbe34c81371282) (w 0x61c22182fd0e95 0x278c0808035026a 0xd44a088e30202 0x235434c87ef026e)) (q (w 0x1cd209bc0351282 0x4dc34cc71d0b5e 0x250621f87268fdf 0x236a4e4c9c913f1) (w 0x4de09b87ef006a 0x7c40f6883d0e85 0xdfc55347ef837e 0x145c135883d15a6))) (q (q (w 0x21e2135c4890b8a 0x2b744e749e38b5e 0x23044ca859b0b3e 0x16bc3ad459f915e) (w 0x2a9c28e848a932b 0x12242f285550772 0x122e21e89e28773 0xea400b801b0695)) (q (w 0x20f21afc36306be 0x16c2fd436383ee 0x4c605f80cb0262 0x122c2aac5af10b5) (w 0x14441dc448b806a 0x17140f8859f0caa 0x20f21dcc8af0932 0x29243bd81970c4e))))) (q (q (q (q (w 0x12fc38783db0f2e 0xee40c986a5134a 0x1edc3ad8825113e 0x81424c85af101a) (w 0x14460f886548773 0x1fbc2a4828713f9 0x1e243a1878f107a 0x9ac3ad459f8a2e)) (q (w 0x167c135c5af0f6e 0x4dc06380bb0772 0x19dc54c43b98916 0x230429b88af0db2) (w 0x167e24c81930d9e 0x22bc37b832d1079 0x167c25f462786c6 0x64c24c86d711fe))) (q (q (w 0x1bde182896e8b3f 0x12643c7c94501e6 0x2a045f381388fdf 0x32c33686350262) (w 0x279c3bd4131817e 0x4c446087ef139f 0x209444f87d70326 0x16bc4068897108a)) (q (w 0xd8a3f7c0c7132a 0x64c2294363837e 0x25143c78c62932b 0x22d628a88b48f1f) (w 0x2e6412d85150b1d 0x1a9425f83db116a 0xd8c41e85650f1e 0x1edc3ad88250326)))) (q (q (q (w 0xee43f785af101a 0x122c24c8137018e 0x122e28b85108773 0xee601a83b90aa9) (w 0x32c07f812b0bf5 0x45c557412b817e 0x1e3e1a4841c8bf7 0x15541dc843d0c0d)) (q (w 0x17dc4f147ef806a 0x20322fbc3b90fde 0x2ec13587ef8b5e 0x155425b8607018e) (w 0xe44344426b806a 0x16c304868f0d3e 0x4e417284bd097e 0x176425286350d4a))) (q (q (w 0x181c2b78499006a 0x20940c98845096e 0x3cc37b8c628723 0x16bc3ad87d70722) (w 0x1fbc05f80cb018e 0x4dc1dc85f704d6 0xe462d7861084d7 0x9ae1358137018e)) (q (w 0x9ac1dcc03515b5 0x7c428e89da8bef 0x315c13e8ac88c13 0x1fb43f886090f7a) (w 0xc1c53146898326 0x12fc12f83db08be 0x64c24c848b0d4a 0x19142a785e4860f)))))))) (q (q (q (q (q (q (q (w 0x97c079845f12de 0x22bc46088ff083e 0xc1c1c286cf0dae 0x1f6c01a84d70d12) (w 0x12643f98a490eca 0x9ac3ee85f70fce 0x1f6c3f68608860f 0x179613587f30fe2)) (q (w 0x17941c286270d9d 0x1f6c3c2803509ae 0x1fcc3ee8a490eca 0xc1c13585f70fce) (w 0xcb445a8b988bcb 0x179441e83630aca 0x1d943ed8785060e 0xc1e13587dd1492))) (q (q (w 0x181a1b1c0ff18e9 0x2484183826b0772 0x1f9a183c26b0fe6 0x1e1424c84a7034a) (w 0x14741578a5a834b 0x14763c280350fc6 0x61c20f80ff1185 0x23fc1dc87e70932)) (q (w 0xe1436786d7115e 0xd405e80c50a3a 0x1fcc3ed813709ae 0x1c2c13587f1060e) (w 0x1aea28ec30704d6 0x27f424585910d4a 0x10f415781730fce 0x145c14e81a5130e)))) (q (q (q (w 0xd43c287e303e2 0x249c3b241a58bf2 0x1e1420f80f301f6 0x22bc1dc87e70932) (w 0x14740d283850d9e 0x9ac3f987db060e 0x14ea0d2c4d7006a 0x2bac33389911792)) (q (w 0x9ae08085af104a 0x26b4157c1011791 0x40416286671322 0x1f7418a80350fc6) (w 0x31c1c881a504d6 0xb443c8426b826e 0x26640f085970802 0x13d420284c30376))) (q (q (w 0x1b3a168c5cb14c6 0x30fc20f43079386 0xc1c2e582d108be 0x1fc41dc87e70932) (w 0xd43f181010176 0x15bc26b880885a3 0xe12168c03505a2 0x1fcc3f182d111ea)) (q (w 0x135c01a81a504d6 0x9ae22181a5826e 0x874306826d1795 0x4e44be80590e06) (w 0x64c33686350d4a 0x213c32a80f30932 0x2fac0f889ed15a2 0x1ff440a879914c2))))) (q (q (q (q (w 0x16f401a85d904d6 0xb460d28a4b0a36 0x6942e4803511c5 0xe1601a88cc860f) (w 0x1044bc81c70411 0x4ac30a888d0ce2 0x78425280ff025a 0x64c09885190caa)) (q (w 0x2fc065827d070a 0x1f1c42a88290ffa 0x1f7a095c03510b2 0x2ddc0d241318a32) (w 0xd413581310256 0x4ae1688137034a 0xc1c4768b891029 0x4ac08081a50b7a))) (q (q (w 0x234a095c03504d6 0x4ae09581a5006a 0xce4098c30f1579 0xf40314137867e) (w 0x18e201ec3450f7e 0x2b9c09c41a58202 0x110c095869884d7 0xb4609580350e4e)) (q (w 0xc1e168844113c5 0x24d21c2c44105a1 0xe46253831902ee 0xc1e18383850fcd) (w 0x22fa1c2c0910149 0x278c3f3431f863e 0x84432482b28773 0xb4422383068883)))) (q (q (q (w 0xc1c2aa87e2860f 0xc1c427844d006a 0x1ed2183c2d1006a 0x4040c3848b818e) (w 0x152428584f08a3b 0x165c2d282d48a17 0x59c22d816e8a77 0xb921e6c093079a)) (q (w 0x196409d445b8202 0x1ddc2e8835e8bcb 0x11e45e045f7964e 0x1b4c14b85cc8c13) (w 0xfb438345cd85d6 0x1836136827b0b1a 0x189e23c84851611 0x53414987f90471))) (q (q (w 0x148c2a4859b0ba6 0xa743fc86d2829b 0x18e62d587a48ba7 0x13ca322c5ab1105) (w 0x7e62b481f906ee 0xd3a1bbc1e90da5 0xa3401543a98752 0x61c39744f3844e)) (q (w 0x11bc26046498ea6 0x9be137833c8cb3 0x66e072819b0849 0x185a212c0c50745) (w 0xfc1ca861300ba 0x1254063813b1056 0xfe24c84bf075a 0x1a2638c81870e79)))))) (q (q (q (q (q (w 0x2ea2212c4251875 0x1a3e2d5881b0b5e 0x9541e583af06d9 0x17b4161895d09ba) (w 0x12645e48315020e 0x184c52e891c820f 0x1cb21d7cab704ab 0x1a660c983cb888a)) (q (w 0x22c445788c1020d 0x172c1038970820f 0xc5449a81070d9e 0x12541d741078932) (w 0x19dc47f84bf075a 0x230455886d90dae 0x7dc32a43af8932 0xebc2e584f500a6))) (q (q (w 0x275425a469f849e 0x15940fb85a1023a 0x13d40298ad308b2 0x1dd434f86cf0b96) (w 0x2254222872d1492 0x1d4441a87a510fe 0x41c40182a90606 0x1fa42b787cd0d32)) (q (w 0x1341b640538b5e 0x251c12b85610086 0x140458985eb11f6 0xf0c46086d10b96) (w 0x12f447086a50d52 0x14c22f8479090a 0x16ac3e686990932 0x2dfa026c68f0ade)))) (q (q (q (w 0xc5c137405386b6 0xd6e0268a1284df 0xf0e3e082f71669 0xbdc17d852117d9) (w 0xfb41af44598a92 0x39414684170b1a 0x26fc0c587210dfe 0xf6c2908586851b)) (q (w 0x225429f828d097e 0x11643c687dd0606 0x17442f3855b0b5e 0x12642a48b270b3a) (w 0x1b5c47f86cf1182 0x924015428d8b96 0x1734483402b8152 0x11e42a482f70f0a))) (q (q (w 0x13cc44a435f890a 0x5e437f8769012a 0x1f743a28a9d0316 0xf6c2d7835f0f1a) (w 0x121425e84b902e6 0xa3422f848908f2 0x12642e586d711fe 0x2c9c2cd8c36851b)) (q (w 0x13c43f5435f8a92 0xdf42d7854905ee 0xf0c14684f50a02 0x2bec25e428d86b6) (w 0x28ac15c841686fb 0x23fc35d858c88b3 0x172c56486d704da 0x11661ac84588973))))) (q (q (q (q (w 0x2c9c2ce85490f7a 0x239438e44f18b5e 0x179c2ad84b90326 0x14042e586cf1182) (w 0x12642a4850b0fd6 0x116427880350b5e 0x12e62a48b270b3a 0x172c27a8c510bcd)) (q (w 0x1aa413688c10da2 0x126425e82370d4a 0xfb61f684f289e3 0x1ce456688950132) (w 0x6543a08955003a 0x13c40b98183031a 0x122422f80350bb2 0xa3425c85af090a))) (q (q (w 0xee200ec35b0a92 0x74146c5c905ee 0x16bc22c87e68773 0xd6c2a48b270b3a) (w 0x13d46354459803a 0x6241f687068973 0x1b6433b833f02e6 0x1dcc04c84b90b96)) (q (w 0x22542b3860d0722 0x1214313874f1372 0xd6c2a484590912 0xee440c87cb0f42) (w 0x3141c9401d803a 0x26608089d3026a 0x1bc21adc187116d 0x298a1c8c7130316)))) (q (q (q (w 0x1284342439385ee 0xee619f8a810aea 0x12fc1d68ab70c8a 0x1b5c47f86d90cee) (w 0x126429b88af171a 0x28b42e586cf1182 0x1cfc1818b3487db 0x1ce40cd86f288b3)) (q (w 0x298c18187430e26 0x172c36788c11216 0x6340c181930932 0x28b434783ed032a) (w 0x14fc605419b803a 0x15440ed8a2a87db 0x24c0d0802b1632 0x6b4501871c8973))) (q (q (w 0xa2418f87db064a 0x6b425c8764835b 0x117c1ed86fb0512 0x23fc25e84bf134a) (w 0x1b3c36b8359115e 0x1e1462b86d30b96 0xbf424c85af0fe2 0xd0a0d6c2f705f6)) (q (w 0x1bec3b282890652 0x1e140c581790da6 0x5cc17b85af07da 0x62e00e819b035a) (w 0x20740fb850f0ca9 0x26444a87f713e6 0x16bc1f687dd092a 0xeb41ee84450e42))))))) (q (q (q (q (q (q (w 0x230447f84bd097e 0x1b6436786d70c7e 0x204424c85d90b96 0x266284881f0f1a) (w 0x61c0d6c8f90e41 0x26401a85af07da 0x741e1818b1046 0x8401e40998336)) (q (w 0x4e41ad8103134a 0x19a431f88af11fe 0x126436c86cf0dae 0x252201ec101057a) (w 0x107c4c886ed1872 0x1f54080803d0b96 0x164618403d8932 0x125455b86848207))) (q (q (w 0x1b5c46088ff075a 0x172c13a80410d9e 0x62e24c8ac908a6 0x316c2e28a3b08a9) (w 0x1d640c584f501a2 0x1fc418188950552 0x2104083880b0b5e 0x41e3ea87b31126)) (q (w 0x6343ac8303135d 0x2640cd801d020e 0x9f42848ac8820f 0xa92194cb350337) (w 0x2ac425f849504f2 0x19dc46088ff067e 0xa9636c86cf0dae 0x34462d81f713b5)))) (q (q (q (w 0x1efc15285cb09ea 0x225439f824f007a 0x111438d83290606 0x1f0c3c087d10932) (w 0x41c04c801d0336 0xb444f9872e807b 0x126422287130606 0x14242e586cf1182)) (q (w 0xf40c9818d08b2 0xa3401ec099020e 0x41e222872a8133 0x34c49d833f030a) (w 0x21dc04c881904fa 0x7601e87cb003a 0x743a783031371 0x9e4186401d807a))) (q (q (w 0x2b2201ec33f0672 0xf7c32c4099831a 0x9e633f847281a7 0xe545e484250c25) (w 0x12541d684bf156e 0x1ccc152c499030e 0xca602f83a2861b 0x29d2186c8930619)) (q (w 0x17c120439580be 0xf0e4608ab68483 0xfb636b88ff0d9e 0xa920c5c18d0315) (w 0x19c445788c11366 0xc3c18b82550cda 0x12fc309827b126a 0x9560c98499092a))))) (q (q (q (q (w 0x107c2b083a30d81 0x230413783950bce 0x1a9433b863f115e 0x64c24c82550d62) (w 0xa420c5c18b0a02 0x126425f8ab7078a 0x22bc460853884ab 0x95624c82550d4a)) (q (w 0x9d419f418b8316 0x172c280864b04eb 0x1aa433b88c10da2 0x6341d686b10d4a) (w 0x181a148c38f0932 0x17243478333009a 0xb42026c4b7003a 0x13c3e7838f85ee))) (q (q (w 0x188c2e586cf088a 0x1f042fc87d50832 0xe3a1e2c4b7003a 0x344212cc5b088a) (w 0x1f042fc83c501a3 0x40a1e2c4b7003a 0x1b542c5838d038a 0x156c1b383590a42)) (q (w 0xa9435084a1083a 0x12fc1ed84450e42 0x207c24c83ed097a 0x15bc2fc854907ca) (w 0x12dc00e80350bb2 0x193c31f83c5009a 0x1b3c46088af0db2 0x40e2e586d711fe)))) (q (q (q (w 0x107420f80430cf1 0x11941ee853707fa 0x1e3c25e84bf061a 0x230445786d90c7e) (w 0x172c36b88ff0d9e 0x26ba152c499088a 0xe32186c75905ea 0x120c28781c5152a)) (q (w 0x17c10743e586b2 0x1cbc08083a303ce 0x191c341844507ca 0x27cc2ba853d06da) (w 0x95c1b38043061a 0x29b4250841d083e 0x14dc1f686070d42 0x1e3c25e84bf07b6))) (q (q (w 0x193c2e480350bb2 0x1b3c46088af0db2 0xa942e586d711fe 0x7402683c50206) (w 0xeb2021c499096e 0x1b5c47f80430932 0x2cf440e40438b96 0x208a081c5f90a92)) (q (w 0x14242808103084a 0x741e2804309ea 0x1faa021c04d096e 0x126402741e78b5e) (w 0x83c1c7872e841f 0x83e2fc81870e66 0x742fc82fd0eb1 0x2ca416842a5896e)))))) (q (q (q (q (q (w 0xbf42ec804f0c92 0x12dc00e820f054a 0x10c2e586cf088a 0x56458b420f8932) (w 0xa962668aa7107a 0x1c844df83031259 0x10e0218445041e 0x12dc00e85f901a1)) (q (w 0x1404081882281a3 0x13d406887c10a12 0x13425b801d0086 0x124c23284bc8087) (w 0x4ec159871c81a3 0x2a9c02c80bb0572 0x1b54266838d038a 0x10741b383590a42))) (q (q (w 0x1b64310863f0a92 0x12f422f86cf115e 0x1b5c47f84bf07b6 0x742e486070b96) (w 0x1114199804d096e 0xa92081c4990086 0x15241ac852107f2 0x1bc438c896102e6)) (q (w 0x6343898489032a 0x172422286070326 0xccc02684b7003a 0x1362081c0430206) (w 0x7fc3df8b430656 0x7640eb84c30f9e 0x1ef41ac86d5099a 0x1c6c52485af0ec6)))) (q (q (q (w 0x40c1aa84f50086 0x83e0268549088a 0x1d4c44482910315 0x133426188390e5e) (w 0xfd428084f506b2 0x11140818043041e 0x62e02685490ade 0x3a4075830503b5)) (q (w 0xd6436a84cd154e 0x1342a4818b0912 0x1724303810309ea 0x10c19984b7003a) (w 0x12f42328a6e8087 0x1574250404d897e 0xf6342803c8207 0x241a0c5c5f91749))) (q (q (w 0x17dc23c84850b5e 0xa740c58589079e 0x83e2a485230bf2 0xf2148cb210b95) (w 0x4045ad42a581a6 0x32c05f8616861b 0x1c842d78c3486ab 0x144c2e5436d888a)) (q (w 0xf961b683c58202 0x172c36788c11725 0x16ac39643e587ca 0x14a41ac838c87db) (w 0x10962948b6e883b 0x11660e9835913c1 0x16bc38e85ab0e5a 0x11ce22287330086))))) (q (q (q (q (w 0x1bc403b842507d9 0xfb2242c55d147e 0x1cbc0f88b990e8e 0xaa4239856f090a) (w 0x1c7c02185af0e3a 0x12641b683e5088a 0x10c1078a6286db 0x8b41b3841c841f)) (q (w 0xf6c37d8a6300ee 0x13c35284bf134a 0x16bc3ee820f0fe2 0x111416881e70086) (w 0xebc1288098841f 0x1b3c457878f1182 0x2c0441e40998b96 0x1fc43c285d91192))) (q (q (w 0x1a84250855b0b56 0x1fc429780990e82 0x95425e84bf07b6 0xeb42ec80351182) (w 0x22bc3c786d711fe 0x16bc04f85cb0d9e 0x1b3c46080430a6e 0x8b61b6820f0b96)) (q (w 0x29b425083170ac1 0x1a0401f86bf0d42 0x22243f582550b3e 0x12fc25e83ad045a) (w 0x22bc46088ff0f1e 0x1b6436786d70c7e 0xd42ec820f0b96 0x126422282d106da)))) (q (q (q (w 0xfc1f28154807f 0x3ec599876882ab 0x83e2ec808101e6 0x16ac40d81d312d9) (w 0xbbc44a829303d2 0xfc2ec808105ee 0xbdc411422d8086 0xfc0aa822d04a3)) (q (w 0x8b602786a482ab 0x2a5a18bc2f7007d 0xc5c37f8077084a 0x10c0aa84bf07c2) (w 0x5560aa822d007e 0x14dc1f28099161d 0x5542e586cf1182 0xb4a116c36d007e))) (q (q (w 0x2654185893110ce 0xc5c4f9822c862f 0x1b3c46088bb01e6 0xdb402181550b96) (w 0x14a44ab4155807e 0x55624c8154845b 0xfc02180270c5d 0x5541f288050f12)) (q (w 0x158434086be875f 0x1a8453684a104ae 0x201c01a85d90132 0x2304457825502aa) (w 0xeb425e84bf0d9e 0x1fdc2e586d711fe 0xee41b683e5075e 0x230447f84bf075a))))))))) (q (q (q (q (q (q (q (q (w 0x1b6436786d70cee 0xebc3fb82550b96 0x26624c83e5100e 0x2072107c2f7041d) (w 0x22f45cc425785ee 0xdb4107825703e2 0xfc154804302aa 0xebe2d5887c841f)) (q (w 0x83c45d80f3062d 0x10c01f809906da 0x277436740998932 0xd1441c85cb14ca) (w 0xfc0aa80990692 0xf94349403f8086 0xdb401f81870326 0x1a2446887588133))) (q (q (w 0x9720aac2fd02e6 0x1bfc411883d02e6 0x5543c687450ed2 0x61c0c984450086) (w 0xdb401f819102fa 0x207204cc3fd0132 0x126404c864905fa 0xfc0c9844505a2)) (q (w 0x64c0c3853f06da 0x252a01fc36d007e 0x1b4c03c809998c2 0x242418f87750a92) (w 0x13d40218035033a 0x5562fc803f09f2 0x174c5e683ef0c11 0x19942a483590316)))) (q (q (q (w 0x135c2ec85f902aa 0x13d462c84f909fa 0x26ba0aac043007e 0x5540d6419d89fa) (w 0x126401f8035033a 0x1114168872e82ab 0x11e4483415582aa 0x62c2e983ef0bee)) (q (w 0x17643c285831192 0x17e427c84fd09ea 0x4a409580430b5e 0x16bc3aa418b807e) (w 0x4ac01f818b033b 0x4ac0f381550252 0x55649681550252 0x13320c5c44512b5))) (q (q (w 0x7fc3ed41ad954e 0x79c0c581550b5e 0x5560c581290256 0xf2a0c5c3590da9) (w 0xfc27c804308b2 0x116417b881a83cf 0xfc27c820f8086 0x79e0aa81e703fe)) (q (w 0x135c0f3845915ad 0x79e0aa803f0086 0x1ada12ec4450e5d 0x16ac10743179272) (w 0x4f41d7420f82aa 0xc5c1f6413d8e5e 0x1e0c01f84f50086 0x79c0aa8043027a))))) (q (q (q (q (w 0x16ac3c18802827b 0x83c09e89bd100a 0x4f60aa804303ce 0x24aa0f3c4fd04a1) (w 0x111438c8721004e 0x95a013c1e704ba 0x15c434d41e783ce 0x12fc2d58883083e)) (q (w 0x40424c89c30d4a 0x9e021803f004e 0x79c107c1d30905 0x944013884284a3) (w 0x4f40aa803f0086 0x11144de892a804f 0x13f43994257807e 0x25ec25e425d8e5e))) (q (q (w 0xe9c31a86a516ba 0x2ee412e84990202 0xd6411681c30b42 0x10c12b81d3007e) (w 0x10c12b81d30906 0x22941078842845b 0x55409e8027045a 0x206a013c03f0086)) (q (w 0xfa0aac81d09f2 0x1114168422d8c4a 0xfc0f3819c84af 0x16ac5cf41e7827a) (w 0x1114168892b030e 0x79c09e8027007e 0xc5c1288256862f 0x4f401f804303ce)))) (q (q (q (w 0x946222825c83cf 0x1114168820f1255 0x4f40f3819304a2 0x9e01f8043004e) (w 0x4f601f839302a9 0x29ec529837705a9 0x16542d1892d0ade 0xd644b9877f099a)) (q (w 0x13d4021813d0a92 0x2a9a09ec027007e 0x49406e8663070e 0x7c42e2893f043a) (w 0xa1c44a415594ca 0xbdc4fb8c6f02aa 0x17140f882a905aa 0x55408e85fa82ab))) (q (q (w 0x144435284bd08be 0x1d1439081870932 0xc0c04082f714ca 0x176422282d108c6) (w 0x4f401f84f50832 0xb42040c043004e 0x1e0c53d84cd0cb6 0x4f62a484c314a2)) (q (w 0x10c03c81f30459 0xfc370802709ea 0x24c40b28a4c82ab 0x37408b80b9112a) (w 0x58419540b98552 0x2e4346893300d2 0xc0c231829f036a 0x7a444a40b98b2e)))))) (q (q (q (q (q (w 0x2e44d182d882c3 0xaa4231877502c2 0x19945318a490b56 0x10c25b86e102aa) (w 0x2041998027007e 0xcac47384d88173 0x16bc38e8a490eca 0x2a9c05d82b282ab)) (q (w 0x25cc0aa84cc82c3 0x13d41ac844517e2 0x15240408027007e 0x10c2b780b914f6) (w 0xa4c0f482188103 0x2040e982ef112a 0x13d402180b914f6 0x2062b78027007e))) (q (q (w 0x22a444a40b984ae 0x20405c86390b8a 0x20409e8043004e 0xfc27a80430ade) (w 0x269c20f4081804e 0xd643bf819c8173 0xfc27a80430dfa 0x24aa09ec081004e)) (q (w 0x140c40d4155888a 0x4a409582f71046 0x20401f813d02aa 0x86412d889482ab) (w 0x24d42bc877882cb 0xcac4d389491492 0x3cc18581650396 0xaa453281931732)))) (q (q (q (w 0x55422282d11256 0xfc27a84190e12 0x9c09e81f10102 0x74c16840278086) (w 0x9c01fc483088a 0x284c013c043027a 0x9c4dc4043887a 0xcfc25781308103)) (q (w 0x19dc0c2813b08a6 0x4c62e586d90c7e 0x15241ac85210359 0x4c43a780eb1426) (w 0x1cac3e588731062 0x4c6013801d0e62 0x12bc30a80f70269 0x114c19f830f157a))) (q (q (w 0x1b6431f8677030a 0x17c0b4813d8b96 0x1f2c43988310262 0x9c00e87310e56) (w 0x21bc0e2818a8263 0x193c01381e50f4e 0x172c36786b30db2 0x1f2c395813102ab)) (q (w 0xe5409e4131804e 0x5540988533030a 0x1b6436b863f11fe 0x204222872b0b96) (w 0x743e580b50e62 0x9c418887310e2 0x2d62d587748103 0x41a040c43d0101))))) (q (q (q (q (w 0xa3440c4107804e 0x17245338131804e 0xb72040c081003a 0x10f4040413d823a) (w 0x55621e88708103 0x40418a85e916f9 0x1b3c46086d90cd2 0x2fe05f882a82cb)) (q (w 0x118c5cb89311129 0xfbc00841698f42 0xcb444a418b87ce 0x108a0b4c7a102d2) (w 0x41a0cec0ff06d6 0x5a44004107887a 0x1f9c52481650ee6 0x9c09885cb0b5e))) (q (q (w 0x27840e989b88263 0x4c427e887706b2 0x10c083843d004e 0x9c0aa80818102) (w 0x41e50686ce804f 0x4f2098c5ab0d19 0x41c2e5413d83f6 0x7c42e28bf2820f)) (q (w 0x172c13e892282ab 0xfc2f0801c82cb 0x130c2878359099a 0x7621e8043004e) (w 0x3fc02d836b1155 0xfe4e1880c804f 0x10e0c681950de5 0x28e202dc6170099)))) (q (q (q (w 0x10f442e416981da 0xb9c14b41ad90f6 0x7962ca8856836b 0x205a0f3c5b710c1) (w 0x21320f9c815003a 0x16bc3f2420f9492 0x946506866c845b 0x95e0c7817b0de9)) (q (w 0x1f9212ec05705b9 0x1a8a146c7e3006a 0x1e7414fc01d006a 0xc5e00c800f002a) (w 0xd418fc44910b5 0x212c00e87f28693 0x16bc1a4436b8fc6 0xbdc21e84b706d6))) (q (q (w 0x262c21a885a8693 0xdae1a482f7109a 0x10fc116842b10d5 0xd2417b836b0856) (w 0xd262d68846845b 0x186a1b5c5ad10d5 0x10cc116803505ee 0x2b5401a8a04845b)) (q (w 0xdde2d687f286db 0x17b21c9c5ad1315 0x4ea1d3c49d0abe 0x1ac431f80cd1882) (w 0x4d21d7c6a711e6 0x2b2010c1390042 0x13a2056c3f90532 0xa662de84c30a1a))))))) (q (q (q (q (q (q (w 0xee60ec8a25133d 0x55e0ab82e10611 0x9c613882730c25 0x1a8a139c5b90d19) (w 0xd43fe42e18b5a 0x16b40f943cb8ffe 0xfb62ff888087cb 0x13421fec5c911bd)) (q (w 0x2cc09244598a1a 0xcd6020833488e7 0x2d92242c18f13bd 0x7442744b98a36) (w 0x14b449b44f1806a 0x6fc0e184ee89e7 0x1f9400e828c8a07 0x3c617a80f08a17))) (q (q (w 0x2ff2288c29d1839 0x8d40de81c10452 0x14ce2d8868c8a27 0x8646098073054d) (w 0x6fc0de80150452 0x16e43c84073845e 0x265c08583308a6f 0x6436d85c10eae)) (q (w 0x8d41178015001e 0x144c01a873a8217 0x6f400a81c10576 0x14dc198c43b0f3a) (w 0x6400780150f6e 0x15242da87ba8a27 0x144c3d2851f099e 0xcc43c881c3037a)))) (q (q (q (w 0x6400780150f6e 0x1cc29382728a27 0x1e4408582bd09ae 0x3c00a87b70662) (w 0x1a2a039c5130032 0x42c18a80730466 0x6400780150d5e 0x1c643db85130f66)) (q (w 0x6fc28c8bd480e7 0x1ea42de822f0386 0x1c643db851300e6 0x42e2a48b3880e7) (w 0x1eea0dfc5ad0f31 0x2dd43c2422f8b52 0x6f40e086a30b5e 0x16b400a800f0032))) (q (q (w 0x134a039c71900e6 0x8ce0e181bd0a92 0x70c0de852112ad 0xcc62dd879884e7) (w 0x155c0e181bd13c9 0x2bdc15d4513899e 0x14de0de80150382 0x70c0de82290a25)) (q (w 0x144e2d488468387 0xa7c29cc42d0d99 0x5400c800f108e 0x640078847037e) (w 0x64423822f002a 0x70a0dfc015001e 0x15bc2ec85330a4a 0x6fc00a800f0032))))) (q (q (q (q (w 0x6421b86cc8387 0x1a8a117c015001e 0x6400780350886 0x1eec11781bf002a) (w 0xc220dfc1bf0386 0x70411482bb01d6 0x6f63c28235037a 0x706140818f067d)) (q (w 0x1a8a002c18f0009 0xd2435141c38b66 0x211c21682e08453 0x33430a422f886e) (w 0x98c2b540c18182 0x2a6a066c4ef09d2 0x16dc35142358832 0x317a184c68d05c3))) (q (q (w 0x149442b453d8cd2 0x154607b80628a7f 0x1af22b0c5b50d79 0x2bdc20b41c38386) (w 0x14ca2b2c45f08e2 0x17642d487af0a7e 0xd2c1cc839f074a 0x14fe2b78351037e)) (q (w 0xdb42b3c4430f5d 0x2b5429f86bd053e 0xe641cf83a5045e 0x90c269429f837e) (w 0x16cc45142438496 0x1dea269c03506db 0x9b4487453f9492 0x15d60f782168ae3)))) (q (q (q (w 0x1b322bcc5a90e6d 0xe122c1c06700de 0x2254302458780ca 0x16764e382108b1b) (w 0x167e2e085ff1675 0x422e6c28905d1 0xe322e9c48708f6 0x17a61fc837500ca)) (q (w 0x2ec222cc4c308b1 0x99c11c45f785ee 0x102c21b828c8bf7 0x14f4163428d8fea) (w 0xa3446a453d83c6 0x92c2fd428d8b92 0x17ee16f85910b1e 0x2a32304c5a90fe9))) (q (q (w 0x16cc46a460d8b82 0x173443a461b851a 0x142e28586088c47 0x162a304c54b0fa5) (w 0xa44260462584da 0x18be2a687d28c4f 0x17b624f83190bd9 0xa240d080930055)) (q (w 0xfe42978b8e8057 0xa4614889c48c73 0xd6420080db082d 0x190e234864281b7) (w 0x191624f89891709 0x1a8a323c3151329 0x1926059802d0092 0x192e089810d0d45)))))) (q (q (q (q (q (w 0x195616f823f141d 0x16a442e4659842e 0xfc61f885868cb7 0x65c14a8323028d) (w 0x1ca4063874c828f 0x17141ba86328647 0x198e2d688a28b0f 0x19960eb824b099d)) (q (w 0x1a06287867f8986 0x194c11c840712b1 0x1eec2ab8b7915a6 0xb7c38044078b8a) (w 0xaa42e285a7016e 0xb72341c23905c6 0x175c13385a7016e 0x1a0c11881f708aa))) (q (q (w 0x17143dd84070736 0x161c5ce86bd0552 0x8c6340850f0986 0x7dc22a826705b9) (w 0x2dc52144078b8a 0xb8c2d342df85be 0xaa426185c505be 0x7dc340823885bf)) (q (w 0x8e222ac2df0032 0x115427586651476 0x130c2e2801905be 0x130c2c342df8552) (w 0x1a8c01a86cc88ab 0x21b222ac2df08aa 0x29243be46658b52 0x130c5ce84548d03)))) (q (q (q (w 0x7ec17c87e088ab 0x70c15484c30b8a 0x130c5ce845505be 0x6fc13987b285f3) (w 0x13444cf834a84e7 0x7ec1a681d908ab 0xb7c26184eb09d2 0xd362e282f904e6)) (q (w 0x764341c29f0d91 0x101c500445588aa 0x11540fd87e100aa 0x9cc16f82a90986) (w 0x144a203c34d05f2 0x15242c0823114c2 0x161c5ce8359099a 0x130c17c834d080e))) (q (q (w 0xde4319423185be 0x158c2ab42f98b8a 0xd84267801105de 0xd36261834b1572) (w 0xd3426881d9045d 0x7dc33f82390806 0x171427784e90a06 0x8c417c82df0552)) (q (w 0x7de11883730986 0x2282118c1bf0f65 0x143c0fb42df8b52 0x5242548a9083ef) (w 0x4f62e2813c85f3 0x21621a6c17b0e71 0x16b43e343618b5a 0xde62d6881486e7))))) (q (q (q (q (w 0x100e06c80e70d05 0x101e39380350e51 0x13a63e380350f91 0x140e383817f0ee5) (w 0x1f94289c5b510d9 0x158e2d988a08aaf 0x21aa2c0c5b51145 0x18ba2c3c85b006a)) (q (w 0x18ac419462f86b2 0x18ce0c2891904da 0x94431983030e95 0x4a41688035003a) (w 0x18ce094838e84a3 0xd431982511029 0xe6c2584251803a 0xd8c307439b872e))) (q (q (w 0x148426744b1872a 0x40416546338a92 0x6fe0df8a7a8597 0x134a119c2330461) (w 0x11fc23a44d38b5a 0x20626b808088eb 0x26c223fc5110461 0x3b41dc41a38346)) (q (w 0x14462e08a8a8773 0x2b2a28ac5150bd1 0xc9433045e98b8e 0xbc60df82f08cff) (w 0x17ea0a6c1bf0299 0x25ac33541bf8caa 0x5ae0cb816a8bf7 0xb6a1afc5f906bd)))) (q (q (q (w 0x88c13842db82fa 0x634152422384ee 0x224427c888684e3 0x294c147816c84ef) (w 0x11fc0f881550642 0x1f6428488a082ab 0xa9627e889082db 0x33e39b80cf0fe9)) (q (w 0x203a152c2a51141 0x294c58343218b52 0x18261ab860888ff 0x141e44385070fb1) (w 0x1f1a335c0110d05 0x2142344c8530a02 0xb52345c861006a 0x143c47e468f94a6))) (q (q (w 0xfc22e1c5c30986 0x3545d943f1810e 0x200a349c185062a 0x7442946998b62) (w 0x2043ae469f806a 0x743e340818e96 0x14443be46a18fb2 0x49c56c8b068a23)) (q (w 0x2172093c00d13f6 0x13fc53546a99382 0xcac17f8a548d6f 0xb643be82011042) (w 0x3cc07d88a7147a 0x7dc15487370f76 0x2ec44c80ce8d77 0x3ec28840cf8b82)))))))) (q (q (q (q (q (q (w 0x13fc504451181e6 0x16b4216885c8d7f 0x52423b845c8d83 0xb9c147821888bb) (w 0x644388428f83a6 0x26ac0e987f485cf 0x55413b44778b5e 0x27a43be415589ea)) (q (w 0x1aa2364c30b0632 0x17043dd844302c6 0x18fc35883c282c7 0x21405646a98c6a) (w 0x65c0b188f10c0a 0x1f642d687111146 0x1e7c1d1805f00ba 0x226c235875d04aa))) (q (q (w 0x203c02c87bb1092 0x3ec3be80f3116e 0xa3202ec4b7026a 0x16ec26986b917c2) (w 0x22dc407849900ba 0x198a02ec13501e6 0x75410f40ad8892 0x956227873683ab)) (q (w 0x19d460a8a690ef9 0x2ec57880cf1472 0x270415486bb0f6a 0x1cdc2cf88270326) (w 0x13ec4508887089e 0x1f64205889b09fe 0x1704056887b0932 0x7dc4e044fb8cc6)))) (q (q (q (w 0x203c27d8891110e 0x26f412a44fb8b6e 0x198c056887b0d77 0x116c44e87108da3) (w 0x29f4369c6350efa 0x78c2278737158e 0x209c2ff8b4d1122 0x16dc44389c10da2)) (q (w 0x1f6433187bb1142 0x1b4627d80ad10f6 0x1cdc080869b083d 0x2d242ad8499089e) (w 0x1a6e056887b0cc6 0x141427f88871122 0x13ee3ec84fb0da2 0x21ec2ff89bd104d))) (q (q (w 0x1b1a282c663015a 0x14f234dc8910d36 0x228429ec1010932 0x1a6c3ec80ad10f6) (w 0x139436988268da3 0x1b4428289bd14fa 0x2704056887b0f76 0x1a6c3ec810103c6)) (q (w 0x1d740c686b88a0b 0x2594056887b01be 0x141412a469b81be 0x11ac55645058cc6) (w 0x1b46056887b128e 0x1b44369c1871559 0x198c14682a90a22 0x16ec056887b0932))))) (q (q (q (q (w 0x1446282880f104e 0x297a368c32713d1 0x12f407986a515f2 0x1b443be817916ce) (w 0xaa417a875d08d6 0x21ec24c8663051a 0x144439b85bb015a 0x5e64138505101e)) (q (w 0x203c2e08b3b0d8d 0x4ea288c6630a0a 0x3cc31f80cf00ba 0x198c25e89470d62) (w 0x64c1998505101e 0x2b443d81790e6e 0x3cc51e82ec80bb 0x174235875d0f76))) (q (q (w 0x203c2e0828d089e 0x198c28884990a0a 0x2af202ec0ad10f6 0xd8c19f830f0182) (w 0x1a7433a863f02e2 0x1743da841f15e2 0x126422787370326 0x2b443d88491136)) (q (w 0x16ec0bc86630fb2 0xa340fb86c680bb 0x3063318505101e 0xf7454986850669) (w 0x15140c986ab07be 0x113c2bd88870e6e 0x13c35286c30a4a 0x226c06088910aba)))) (q (q (q (w 0x9f427d86631092 0x21ec24c87d91142 0x16ec056805d02f2 0x33e3028a608183) (w 0x141440781790666 0x17405680c10cc6 0x1641ce86c680bb 0x2ab2060c7bb0266)) (q (w 0x18fc36980c10192 0x203c080841f0d3a 0x2b443d849902c6 0x198c2dd828d00ba) (w 0x2fa2060c66304aa 0x304331805d0c0a 0x7fc4074133815a 0x2b443d8a6104aa))) (q (q (w 0x16ec03e84f50cc6 0x2244060882700ba 0x2b406086050266 0x26f403c87368267) (w 0x21ec02e80c1104e 0x50444c4163815a 0x3054340413f827e 0x1c441387370bf6)) (q (w 0xa3406085c1027e 0x198c2dd8163101e 0x11ac1be414180ba 0x364059875d114e) (w 0x1c403486bd0282 0x170409f87370326 0x3044138163101e 0x16ec02e828d0932)))))) (q (q (q (q (q (w 0x4fe056887b0cc6 0x1d720a0c4990d71 0x7bc0a0846b16d6 0x21ec45382d90616) (w 0xaa42e0805d015a 0x50633185bb051a 0x39c35e83f305d9 0x2cc4a3846b0eba)) (q (w 0x12643dd814101e6 0x64c146813f0266 0x2b443d80c1104e 0x198c2dd807d09ea) (w 0xf1c111407d80ba 0xc642f6831d0676 0x119c33b86ed0f2a 0x1a744c8877d08c2))) (q (q (w 0x3cc20f8c15128e 0x64c03e85fb107e 0x15bc06088271092 0x2b443d81330932) (w 0x16ec44d828d0b82 0x1d7a03ec05d0cc6 0xaf42fd883f021a 0x1f439b86c90d36)) (q (w 0x30441385c10552 0x16ec02e828d0932 0x176056887b0cc6 0x209c02e86bb101d) (w 0x2b443d86630182 0x1f61de80a880bb 0x11ec0f08a730ca5 0x4e40c3875d080a)))) (q (q (q (w 0x40424c89c30c6a 0x10f4407886d10f6 0x3740fb81bb085a 0x1b435e81db0802) (w 0x1824317848300b2 0x5b428383590a2a 0x2b63ec85011122 0x61c24c899b065d)) (q (w 0x203c22f847b0eba 0x1eec0fb899d0cf6 0x1df2059c36706b2 0x40407d880f18e2) (w 0x31c24c815d01e6 0x6ec23d875d030e 0x2cc3fa81db0066 0xdbc436865307fe))) (q (q (w 0x6b41c6842d06ce 0x18bc3048515015a 0x1eec205848306b2 0x1404448850709ea) (w 0x28743ec816d07f2 0x111442e40ad8e6e 0x2ce21c886d00ba 0x2ba422d40ad815a)) (q (w 0x17541ff8b568267 0x2de411c8653055a 0x130c3dd85c515a6 0x1c4209fc6090c5e) (w 0x111439b80ad0266 0x17442e813f101e 0x141c3ec85011122 0x21ea056c4f502da))))) (q (w 0x17442e80ad087a 0x2b4360886c815b 0x7dc09f8392815b 0x10f41e2887a8267) (w 0x17442e84450e6e 0x4cc40786c110da 0x11ec0dd4133815a 0x27f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012062339038109700),(2,10330469437794794242065),(3,2398324443506343591956),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,139102516093015),(16,1261025489527685125),(19,31133308234798268361678855),(20,10920940892388331790341),(21,62871669760833736603304081),(26,16979255381),(28,547233879010451197975512285317),(30,53171412006152339592386521244270780448),(31,124830741279992131615383577),(32,1819512527936544812),(33,702640713217089569),(38,8276094662233603991441753449431069),(39,227056735281246),(41,990909030104211589),(45,479136350120297425260026517543042636890116),(46,138546787311701),(49,19948751844240868136501252),(57,12886237208),(62,66800826302577616448790670),(64,47152682302493003382161436),(69,1117010363385913439),(71,1031424932129742981),(76,633898146602654626175203483784),(78,130857387729111),(79,207265525981278),(86,1134999473396588649),(88,693316547372087957579322564630),(89,16912687228),(90,125354929758238),(92,12618536803605519458326),(95,3468379728164182761491),(96,1135013217291657301),(97,4169401060404111065105),(102,74357793388417197140459718),(103,76171514195261814314893495),(104,12986944727088997072925),(105,12987016787980898795549),(106,210560839303200),(109,1031445275242373267),(112,689132662241525788),(120,64080189698022903584538756),(124,93695551328666361425813529),(129,1720437186975457367),(131,4464580488032076357657),(132,391848904930615321),(133,1139543212379906212),(135,12986944727638753157151),(140,9150553421901131186296),(143,9150553435095270719608),(147,315820422301885596458378107656252500787333),(149,9335092931777203462169),(152,1026900988382969977),(153,623994626140793147577445875833),(155,14906410421716554948640),(158,8523251546600273862791),(159,8449595191189451284628),(163,477898356109135971996419629198),(165,9150598493085333971064),(166,77380587638373577205080233),(167,544759509646406076895413289100),(170,5111731779115558200221346309283945),(171,1135028615018545307),(174,28412966809682178847457300),(176,93095663923044939752448036),(178,36574175475913289959284768),(180,1031441424804364421),(181,549700692145365843257385468049),(186,391830211957825556),(192,711654512695975969),(197,132505782591621),(205,544997681681211424),(206,12618036868861837647879),(209,8301967182756440096913),(210,819741999438700567),(214,138546787385428),(215,7748727293939270622022410609287230),(218,1085473625216524450),(219,131957435982001),(220,116010624778388),(221,1031445275242807444),(222,1135024216971960372),(223,9445818460806795747490),(224,1441214007527809041),(225,1135023664128901252),(234,8560320671284265549957),(237,810742502202318980),(238,8412530547011919970441),(239,1026919682631049348),(242,76171440408285519812329668),(243,125358687567957),(249,9335016377178527531072),(251,127008962437301),(252,9076838540037728886919),(254,3579060199205053530137),(255,3800466176181140906009),(256,1035923583082487942),(257,1035927981531652230),(263,7896161272852541333529),(265,4058720593213074628633),(266,8215069155850231684807248299835396),(272,10330469431197724491796),(274,1783483730447679532),(276,1117009265619419268),(278,16980385985),(279,118207298977924),(280,1966243),(281,139103590449315),(282,1867991),(283,3579091739246523187232),(284,102266259734690),(288,10330415394599735599109),(289,125909249589421),(290,98967322140813),(296,626470506182443339002996514841),(297,508963387104280624),(299,711647910324084761),(302,74356280566225577106915463),(303,12986944727638753157145),(308,4169464099250867585028),(309,29319919473846178935914504),(311,1441187618040913952),(312,479170744036687511012086748975743252226077),(313,15369674915),(314,1441187617906696224),(315,9298194966416557285481),(316,2515281262251981731506388558430236),(327,70126147015728496335175842),(328,36573843403010710727557149),(329,1085469776657326242),(330,869296994543485073),(331,1085473625552068770),(332,1121527164602982598),(335,80273342496881),(337,810742502202318997),(338,9298240003512342618217),(343,1540284404713578521),(352,19647332212727234408218646),(357,3210048754887929675801),(359,12986944727638752878617),(360,1139537711398584407),(361,104465886920854),(365,3579060207449779937300),(367,138554572218480),(368,954843394345042021),(370,10330613552982870114321),(371,9297807599672186118169),(372,106114550349981),(374,99517480583325),(376,77380587593330982384902301),(380,68010157743385838343037070),(387,1139537711398125655),(388,1026937273072009348),(390,84628017354219986402648089),(392,34155954856766561614823441),(393,29319919527907518419558425),(395,139102583545977),(399,123709286187092),(400,138550679904310),(401,7895909108658213396501),(404,123615875086324775648419849),(405,860288145685758111),(408,14228414517),(411,959367336615452819),(416,636375536251859229494211821730),(418,1491011),(419,32040223973969267557703684),(420,1116972980930379861),(421,887298196832829572),(422,5829873724570430832665),(423,950348591616016516),(424,124804368744580),(426,15089733919008555704326),(429,84628386433217747979804692),(431,76473450466229845700911272),(432,131955623403632),(433,10330568516987066195975),(434,1026937276964839556),(437,136353803845717),(438,138555109081173),(441,116559507824680),(443,136351522136116),(444,116561118437440),(445,1035950524204638342),(450,62870046294216368882516103),(455,1139537712270999639),(456,5756068777312087449624),(457,14228553849),(458,10330361346456203501573),(460,923326993851793540),(461,123160269340877),(462,8449478080004202184840),(463,932334193106534532),(465,15089828501747556081668),(466,986377388634980484),(467,1720437186572705854),(468,65894242622850078675615876),(470,1585320401457225760),(471,13023815693936053395461),(472,1139547610493542593),(476,1044961021927006341),(479,1067447680156934276),(480,1139536613564719249),(481,1860180166660710432),(482,4464580493531110891545),(484,2398355975300804935697),(485,1139528367697477686),(486,37222724788103240020365959704943403144),(491,238048629882912),(497,4464580491881843449881),(498,1139528366354800704),(501,9150598490336890331256),(502,75264524470949539673817248),(504,7563885733583007129735),(506,702645111263600673),(510,16710795288),(513,1080963426908545158),(515,1139528367697231896),(516,12987070831177568067609),(518,113949818828313847023517751),(520,138555109965948),(525,4169428083101386858537),(526,8449568166842102784136),(528,1012738319093439244299231444996),(530,1139536611954204808),(531,116558433525784),(544,31434026881047496273068040),(553,544992733879058464),(554,4868352778273971378819967776604294),(556,1121523316177797284),(557,84628386433217748785111057),(558,75566165760667020611018909),(561,959367338091946117),(569,7895918115861831000198),(570,1139534415615606868),(571,1135000025903890553),(575,69822587350213886613987490),(577,127008962683044),(578,1441187617638129681),(581,28412966733120985450618902),(582,63475357754257671850197139),(586,1585320401255530525),(592,210014103625815),(593,1540281106178498585),(594,227055661408278),(598,9150589481488032718968),(599,14942159953224739758086),(600,8052809885368284702762095335383058),(601,123160269340830),(602,1071984270166769830),(604,9187518980837935972488),(610,15436906723),(613,12987016787981436035104),(617,16643711061),(620,124807321936022),(623,1121523316177625223),(626,227052842434582),(627,34155954870289456265691158),(628,1139528367697362984),(630,1031423831812808851),(632,1139533859148005463),(633,9187564022331767816328),(641,8264852992934283845665),(645,117659824758836),(649,138552827101237),(654,29319919505384022590332953),(665,1026900988382969981),(666,307042076661112988414421516332),(667,117110136397852),(668,959346993972412502),(669,116011228913830),(670,34155954870289454655152153),(671,9150296695277598810137),(673,119687567144357779625852969),(675,495449289687171103),(680,1764733055693061634021262897496068),(682,136353669611573),(683,138552827871318),(684,633901471333153050184327233708),(688,1134987379439861813),(689,138554572144725),(690,527425932573040667241065750621),(691,981901830581223544),(693,131957436039342),(694,77380144848956866029813934),(696,797184967162724383),(698,6752301057431852613767),(700,138548666638360),(704,138555109081141),(705,7895967656007152246870),(707,1139547059529613432),(710,77682339356307186855035042),(718,257506036793989633953746829320),(719,1121528813735911607),(735,76169447826614099730939934),(737,127008962699430),(742,869292045734486161),(745,995412629462950021),(747,138555311210682),(754,1955517018993661739016),(756,7932955736241568268447),(763,1080994216388599989),(765,1107986125795016852),(773,72845455256526777146785932),(774,9187446928742395822239),(775,1787965337157812228),(776,1139547058119573532),(777,277330608654923736974124138512),(778,1823994134176776196),(779,1842008532686258180),(780,959366236768223379),(781,136901278236724),(782,2793793),(783,3579082729298489376800),(784,3547445),(785,77378373722796522057474193),(786,8892402629997261094961),(787,4464580493531446640672),(788,3481873),(789,1139543212245655728),(790,76473819180408546650243222),(792,175926222782495),(793,1139543212245663908),(796,1153054011731288209),(798,3514649),(799,3547417),(800,27807249368155464948416524),(801,4612122915425703157785),(802,436899745752399903),(803,4464580493529634496537),(804,954846144130785364),(805,7822243730107432730708),(806,3481897),(807,3547433),(808,14610298737421724516418),(809,1135026966690889852),(810,12819243170),(812,7047417435764546617480),(813,138552693170260),(816,106115020210338),(818,138552827387990),(820,3547447),(821,8855419053362740609158),(827,3547457),(828,32040297760945562395926534),(829,990912328840544404),(830,1040455771018887337),(831,869299743725363362),(832,9297870650066298478617),(833,131951194325124),(834,14942340130748496445506),(835,3481969),(836,8486457129394494054484),(837,1139536064413335652),(838,1026900988382969956),(839,74356059173768746019111074),(840,1387137825308483604),(841,495431696829882393),(842,1855545173246025760),(843,9335174030108284944436),(844,125356540403766),(847,1139537157682937943),(848,6198664521646495924264),(849,954843394345042004),(852,154487893909536),(853,279807698175895012607363776544),(854,125358553669716),(855,864771401797632064),(857,3383655),(858,436899747228549142),(859,508963387104223273),(860,436900847075967008),(862,1134987379439861884),(863,13577312604388663361577),(866,279807093712985176152765308945),(869,3023129),(870,963850593599782998),(874,1139543212245418148),(877,819735405523927094),(878,1035908187637710950),(879,3416445),(882,106389641590200916993515552),(883,991299),(892,657604719426961424),(902,1080943079768596521),(907,197369921331294),(913,548888),(914,684627416702812184),(932,1008886589873487968),(944,711649014467035166),(949,1031424932129874068),(950,968374537145335958),(955,77380587593330983257538729),(963,136899667329052),(965,633895426261130429244686745760),(969,1139547609955565655),(970,53331683188767),(971,1116968032187777040),(973,9150242661430939549736),(977,981897982156251301),(981,1139547611433148585),(982,1540278906014343187),(983,1117012568181407864),(984,1139547611097129129),(988,9187509969790390550692),(994,136354743648309),(1001,1085497268072390852),(1021,8560329705973257527465),(1033,869299742987010207),(1040,9076622342513382047892),(1045,3468379716618840866835),(1046,1040424433796546693),(1047,9445602257235269116061),(1049,15302557817),(1051,125359358738485),(1053,10330568524683177787400),(1054,139099899183261),(1055,824258248953725061),(1059,1116972980930379896),(1067,76171182117838041390874820),(1093,77379554359460933129224351),(1098,139100369043618),(1100,9076662876011016405140),(1107,1107989974220185750),(1110,12618009843414641926169),(1111,3383639),(1112,3383607),(1113,3136194219649335025689),(1115,10330568524683647590420),(1116,210014305050686),(1120,3383679),(1122,5838921759),(1123,194071185047614),(1125,8744711522236567945300),(1126,136903425523796),(1127,544992735355199510),(1131,105561170018368),(1132,10268639316),(1133,136899398893592),(1134,4464580457792821952520),(1135,8053751832),(1140,77380587539282838315892845),(1141,4169428084752600662048),(1143,51681409089568),(1145,3416405),(1147,1540282755445891091),(1151,3514721),(1152,3579082725450198679584),(1153,125356539822133),(1154,138553766936697),(1157,210013029670967),(1158,125357210992693),(1160,495431697299800096),(1161,1697913688730034217),(1162,136353737015392),(1163,29319661219429147002175496),(1164,1441187618577842208),(1165,508965588745044016),(1167,188029843783767),(1170,3416373),(1172,10268639318),(1175,8781695141206178586793),(1177,855784545857036423),(1182,116010759012502),(1183,127005405552775),(1184,1121520012474613784),(1185,4169428067158266871840),(1186,227055460081686),(1187,3579091739247999451158),(1190,35737819201568),(1191,1441205211435032605),(1192,111225344855152482161532969),(1193,8892362075606959333524),(1195,1044961022799683748),(1199,13909281931324230737945),(1200,711652310518341665),(1201,7121267470700840804514),(1203,3449175),(1204,188573828309086),(1205,12148039828),(1208,51681207705638),(1210,76171182140357687318487176),(1211,1585388571379556384),(1212,3449129),(1215,100617461989524),(1216,138548666343448),(1217,125354526810136),(1218,1139538264443338957),(1220,23690199102),(1222,125358553333813),(1223,3579091739246523301920),(1224,3514711),(1225,76169411045732989051043988),(1227,135252212474006),(1229,1544788004811014176),(1230,7859209291242790887558),(1232,117661971955765),(1235,117658348167263),(1236,2398292919958219440136),(1237,16913301625),(1241,3449113),(1242,139104933036273),(1243,1139547611433074881),(1245,29319845686869884097691656),(1246,436896996973273113),(1247,864776896871931929),(1249,1860039978256883737),(1252,103372345096056920938913879),(1253,1441205211435089949),(1254,5756032705080064180249),(1255,14094429451891157688385),(1256,116560447381558),(1258,66498779337645340180627590),(1259,2398292919958219440148),(1260,1585320401323089952),(1269,9076761960700511019160),(1270,1121523313090568342),(1271,8744801638765108428936),(1272,9297861653862831333392),(1273,210014305050718),(1274,1040445326530781329),(1275,105565935476894),(1277,963857191877664901),(1278,71637415128336662732808358),(1279,1135013221117575292),(1283,1040457421158785193),(1285,53199193144132843315757192),(1288,139104261415079),(1290,4464580488032411901977),(1291,138553498476640),(1292,9335169515514951745656),(1293,3579060181061098192916),(1295,16913170553),(1296,1080990368634101844),(1297,136354475253856),(1298,124806717800596),(1299,136353669947512),(1300,981897982155816976),(1303,1040432131183132807),(1304,210012559884319),(1305,136901412159542),(1306,614081130122138649675026276472),(1307,6678405983748827086872),(1308,1031423832416747653),(1309,1108016912255041711),(1310,1107986125795221654),(1311,34156213156237184156049425),(1312,614081130122143145027645145104),(1313,1040435979809628310),(1314,99517749108884),(1316,47833118138393),(1317,1139547610426122409),(1319,47833118138390),(1321,869299743725289634),(1322,954848893111279751),(1323,1121500773102297223),(1324,9150620954452514644009),(1327,1121500773102297238),(1328,140754200363191),(1332,175926222774297),(1335,123314603042287727034376258),(1336,64079746868077093224218708),(1339,1441214007527940128),(1340,136354744402004),(1343,1116972981668618360),(1344,14906410425567597305888),(1345,16644866260),(1346,9150454357554480742416),(1347,436899197338763296),(1348,1396149973036507155),(1351,968380035039142047),(1357,1867862),(1359,136353871233108),(1360,292768064330792982),(1361,136354743689336),(1362,53199119357155448965939336),(1363,1022438075987951764),(1364,9298127387684947132540),(1365,10330559509787811454981),(1366,106115019800604),(1369,8892402629997260832913),(1370,63472786966907651102848931733105393708),(1372,108312969494662),(1373,9335178533710396661980),(1374,14905446628855839596585),(1375,19932323944),(1376,968378385771700374),(1377,76170185763930494244798588),(1378,4464580457792821968916),(1379,1860034478551121945),(1383,1589788262325731336),(1384,9482747966750479745108),(1386,981902380337037398),(1391,136353737015382),(1392,1117025213370474616),(1393,1134993975838253151),(1394,70125593703468927250366550),(1398,227053513662486),(1402,257506036793998641153001570312),(1403,959366236432547868),(1406,125354929463326),(1407,125356540076086),(1409,138552693194853),(1410,609136625549358428175966994566),(1411,1040435979809603753),(1413,138553498271829),(1414,138554572144741),(1417,495449291633688608),(1418,4169428084752600760352),(1419,72845455265533977341075596),(1420,7674638256168252850309),(1421,1445715960505622566),(1422,262474421489161483201370275844),(1423,122113314174702019078856736),(1426,98967322140804),(1427,9445872513900143747292),(1430,896320791733518471),(1431,855784546259615879),(1432,14093821435703349223455),(1435,140754200436967),(1437,1153058410315260133),(1439,1121526065091354820),(1440,52896666541324006669254792),(1442,1139547611433148645),(1443,74357424264358147300638888),(1444,1121527164602982497),(1446,140754200355045),(1447,53198824209243672341971077),(1448,1035925232349929606),(1449,1031423832416821381),(1450,1540278906014588953),(1452,127004935749767),(1455,12544222866020157857817),(1456,9335137994716478775460),(1462,1044931881915957381),(1463,9335097462316812542088),(1464,119687567288493311217205314),(1467,139104932995303),(1469,68009715161149554038136982),(1470,1697904892972556313),(1473,11843246591219194896409),(1475,9335137996365948010660),(1478,188022998622275),(1480,10330568524683647590408),(1481,1720428389808480311),(1482,1720437186975506519),(1483,8264965591174996852832),(1484,1040435979809603750),(1485,12987016787982039588881),(1486,1044961022799421573),(1491,1720492716003696702),(1493,175926222970928),(1494,1396163717603188761),(1495,1612350795918647366),(1496,138554573168844),(1497,210014103412791),(1498,4058720597062372016160),(1499,76473745681695617137934504),(1501,824254950418931862),(1503,711647912471830561),(1504,981897982155882520),(1506,720660063086346385),(1508,188022998622230),(1512,8264843959344669401113),(1513,9150409306713055330424),(1514,74357793388417197140197542),(1515,176477455261727),(1516,9150287705672744869909),(1521,74357424264358147099312296),(1530,138550679609398),(1531,100616454529047),(1533,8449424030210194456708),(1536,188026622582871),(1537,125359358738517),(1540,1112516666678870180),(1543,74356280534697629862477956),(1544,1035927981732978822),(1546,9297983259302731743356),(1547,12987016787981905371153),(1548,1044949475913162761),(1553,9076870067983295602854),(1555,837766848812695697),(1556,1139547606264709187),(1558,140754199961769),(1565,10330613552982870097937),(1566,34155733495824480477544465),(1569,1121523316176773159),(1570,77380587377132908483698833),(1577,711652309847171096),(1590,77380144848956864553672879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5060dd89d50545 0x58e1ab89ef0999 0x1cdc43d83c510d9 0x1320b6c43d085a) (w 0x183c30b817196e2 0x2f5c31840098012 0x88e154876c82f3 0x16b423b895710b9)) (q (w 0xa362d9805c84ab 0xa8e09a83290275 0x191218eca3b17c5 0x23fc1e143298632) (w 0x29da197c66d0cea 0x11c448043358cee 0x172430d433b831a 0x7360e6882c86df))) (q (q (w 0xdda042c0850c15 0x10b4285437786de 0xdbc3f983770fc6 0x23dc0108b1c86df) (w 0x126c0be88ad01f6 0xdde20081ba8043 0xefa0eac07103a9 0x2b1c367424d849a)) (q (w 0xef62d6884c86fb 0x2321dfc5b31099 0x6d41a1408d876a 0x79c42641b58bfe) (w 0xa743c58558876b 0x19dc31843c585e6 0xdba1e3c1830db2 0xbdc1b743f38cc2)))) (q (q (q (w 0x26ac294828e880b 0x26aa230c01d0f76 0x3741a84467803a 0x14a412a81d517f6) (w 0x7414181eb08ce 0x75600e89ff08c2 0x203c3be8c150b7d 0x3cc4d58169119e)) (q (w 0x95640782a905a6 0x1b3c4578bc90359 0x2afc10641ad8b96 0x7140d6812d08c3) (w 0x1cdc12a81e10816 0xaa405d82bb0166 0x6845a7412d901e 0x203c192812c835b))) (q (q (w 0x4b64ff87d9015a 0x1c440d0843d0799 0x2cc39b87d900c2 0x11860f08460879b) (w 0x1641928c150799 0xf340d68710879b 0x714230805900c2 0x2b405987370fb2)) (q (w 0x2b0a0d6c25904c2 0x6b415d43cd81ba 0x6b615481f5079a 0x4b40d681750ef9) (w 0x2b44ff832504aa 0xbd43ae80b30e6e 0x1aaa096c419101e 0x110c45141758aba))))) (q (q (q (q (w 0x5a454d412d825a 0x6b643682a91552 0x21b40d6867f1581 0x4b63dd880f025a) (w 0x4b405680b302d9 0xc33c87ac82db 0x1d2c2348aac8007 0x956235885c835b)) (q (w 0x21420d6c1ad08e2 0x2262192c01d0b5a 0x173450544618b2e 0x64c550446785d2) (w 0x13ee2dd836e88ef 0xa32282c6e71089 0x142e42c8507806a 0x110c4f583ed10d2))) (q (q (w 0xfb622785c1086e 0x17bc3e5855b0789 0x264433486ed01f2 0x414253841f0d3a) (w 0x3e642f88710ee6 0x11c423482f50e95 0x2172082c17d0d72 0x107a1e2c86d00ba)) (q (w 0x1dc43758967034a 0x269c1e281050bd6 0x204c1858b3701f2 0x17fc17b82f3036a) (w 0x1ffc32187fc81f3 0x204c07c88010ece 0xbdc1e282f3036a 0x1c7c629872881f3)))) (q (q (q (w 0x10dc221852b01f2 0xbcc0da88130892 0x25ac22180f081f3 0x3c607c8019001e) (w 0x3e621b850710d1 0x3e4082c44310b1 0x113c1b783ed01e2 0x110c2dd885881e3)) (q (w 0x64445940f981e2 0x1c143b8884d0ffe 0xd428e874a834b 0x16d41e282fd0796) (w 0x294c40989a7034a 0x16cc0c88702834b 0x12642ab41b5976a 0xf1418582b1036a))) (q (q (w 0xbec12585890ab6 0x6fc1ed83f9034a 0x17fc221852b0686 0x16d41e241a5886e) (w 0x69414b82eb036b 0x110c19884370886 0x116a07cc0f101f2 0x69608084e50c6a)) (q (w 0x172446f85bb01e1 0x16cc1e240f181f2 0x2c2a0dfc40701f3 0x217c125c84f006a) (w 0x3c422484370886 0x16ec221898c81e3 0xa5c5db89b4852f 0x16cc3e343318562)))))) (q (q (q (q (q (w 0x110c21b81b487db 0x1f62198c33109cb 0x6643b8451187da 0x1ffc426874d1166) (w 0x77c279451582e6 0x1902292c00b00d2 0x1c14112846b00fe 0x4432884d10be)) (q (w 0xb0c163830d0636 0x195c32f88b10c7a 0x1d2a000c0c70566 0x7c0008515006a) (w 0xe2427981c503be 0x98c17e86390b1e 0x7842928203049e 0xac40b989fd0a9e))) (q (q (w 0x292c14e84490a56 0x17fc22184370796 0xe2404c40018f62 0x7e14e85910ada) (w 0x292c00f85490001 0x3c42da83c51852 0xcc421b84430a56 0x110c21340018bfe)) (q (w 0xa32000c44f0002 0x110c3948727080e 0x110c07c401f886e 0x6b44a3407f8832) (w 0x213c080849905ea 0x5cc00f807f0ffa 0x110c2958a610892 0x41b782f70bfe)))) (q (q (q (w 0x3e200fc44f01e2 0x10dc221884d05ee 0x6000836f003e 0x7e00084430a15) (w 0x7c03fc43710d1 0x18446e401f8002 0x3c6254845c8133 0x6b600e803510b1)) (q (w 0x7c44f886905be 0x227c21683608407 0xa3a101c203003e 0x16bc1b7428d92c6) (w 0x1b40418466851f 0x48c08d8682858f 0xb7e2d687268237 0x8b4186c5a90789))) (q (q (w 0x1d2a18dc43d0866 0x12416943318b5a 0xbd41b743618096 0x109e44a836e85eb) (w 0x21b41e281d502d9 0x2b4146815482db 0x26aa0aac7bb09ea 0x7563dd852f051a)) (q (w 0x754096829110b9 0x4b60aa82bd030e 0x19fc5a98aa91581 0x1d7454d87bb0552) (w 0x10645478ae3025a 0xdbc10185a902da 0x5560598736825b 0x75623484710e95))))) (q (q (q (q (w 0x4b4146c5a902a9 0xa462d6884e825b 0xbdc18d812d142d 0x1a7c431412d86de) (w 0x1176278885e8637 0xf2a233c32510c1 0x12a62218469886e 0x110c279c7fd17ea)) (q (w 0x145622787268a17 0x14960fb84e506dd 0x149416884371341 0x113c28581f706de) (w 0x6d41b742d18886 0x142e2d98814836b 0x217a292c44910f5 0x6dc33e4545806a))) (q (q (w 0x146c2de87fb09d6 0x45c1a841b783e2 0x73411e89f716b2 0x7362d18b0703e2) (w 0xa9c4fd836513e9 0x8c41a081cd0656 0x2c1c2b5839703e2 0x77a0e6c5a31476)) (q (w 0x77e118847f0b1a 0x6d2153c8c70979 0x77c4fb81cb1496 0x86449f8351022e) (w 0x7c451d81cd16da 0x112422785bd0886 0x2c1c21b89ed14c2 0x6d628d81b70b46)))) (q (q (q (w 0x87411e825b03bd 0xdd41c181270972 0x168c58381b5125e 0x112421b89ed036e) (w 0x146c1188a61089e 0x108a093c2d103e2 0xb4434c41b59336 0x2bfa0dbc127101e)) (q (w 0x12a40db41cb85a2 0xc2584127824e 0x11bc45789b30ca2 0x19b4338832f08ca) (w 0x12640c9833f046e 0x6de47b84b08007 0x14520e5c1cb1465 0xd43a641cd9306))) (q (q (w 0xd408241df8e96 0xb444418a9b161a 0xa5e1688296847b 0xd0622184e90a21) (w 0x2154181800303bd 0x205413e80351052 0x14645308605006a 0xed422781cd09ae)) (q (w 0x1ab2001c3410886 0xd061e281cd8b66 0xc28c8a610bea 0x10dc14b836f0886) (w 0x11240e5812705a2 0x16c44374003847a 0x72e3c9887a824f 0x213a093c85f024e))))))) (q (q (q (q (q (q (w 0x49c217823d9806 0xe001844905a2 0x39c5384127966e 0x110c1a042978e96) (w 0x49c2f882d1086e 0x16cc1fe40038006 0x2dbc2768582824f 0x146c27d803503ce)) (q (w 0xff42058127078a 0x10dc1fe840b037e 0xb464608bb2837f 0x25021a0c447109d) (w 0xd043954365889a 0x213a1a0c5b306ca 0x113421d83658a8a 0x10d420343b5888e))) (q (q (w 0xed439589410816 0x209a1a0c3410a4a 0xec439043b58b66 0x113c4c0844f0a32) (w 0x27221fec44f11b6 0x1bac4b3897103c2 0x1cb418a8b930932 0xd0400187290b62)) (q (w 0x108e21b844f07fa 0x1cdc28684c31309 0x10dc203442f8846 0xd642118737089b) (w 0x101c1ff814088ff 0x15ac066843709be 0xccc03985bd0742 0xff42f8850d0986)))) (q (q (q (w 0x11641a08b49037e 0x2cfc2a98b4d0bbe 0x336211873708fe 0x2f54582804b0719) (w 0x2f042b483d3079e 0x17c4217847f019a 0x130c2868b49169a 0xaf42de872d0e6e)) (q (w 0xc21181bf0682 0x108c58140cd889e 0x1132066c443019a 0x110c0668141889e) (w 0x6fe4c486e4819b 0xea215ec9bd0a15 0x64c35a40118022 0xea600b866a8683))) (q (q (w 0xea21a0c1010681 0x73429243a98036 0xf4e2af8bb4879f 0x259c1648c4316a9) (w 0x2ecc37786eb0cd2 0xc0668101062a 0x205401a881687fb 0xd9c0f082ca8847)) (q (w 0xff42ad829909d6 0x112440c885f062a 0x130c06680030b7a 0x8f214cc4370a1a) (w 0x17211ec299086a 0x16dc4308035039a 0x110c466823d0532 0xd942d980c0847b))))) (q (q (q (q (w 0x8f420c8443109e 0x30421b885e8183 0x2d3417b83ce8183 0x10fc1b7823d0c02) (w 0x11c435a40c18182 0x5c008423d830e 0x10dc4de884c8023 0x33400184430533)) (q (w 0x172400f88d70182 0xd45bb807e8597 0x10dc1e2407f8596 0x102c03f85b3079f) (w 0x16cc3a5407f8596 0x102422182bd05ea 0x30424c89c30d4a 0x1f2215ec003019a))) (q (q (w 0x10dc42642cb886e 0xaf42d983fd8886 0x10be2868a9a857b 0x156c48c82d10cd9) (w 0x2a6c1658b4904fa 0x10dc4db88170326 0xf3c01a85bd085e 0x30403f82bd0816)) (q (w 0x79a226c003019a 0x1c14226807716de 0xc03f83150186 0xdbc21789b7102e) (w 0x102c1e780350b7a 0x10be0608437057a 0xec2226c44310b9 0x11341a088d70a32)))) (q (q (q (w 0xc2e4842f07fa 0xec615e80c1019a 0x10be01a821311ad 0x64c0fe86a50dc9) (w 0x126421788d715da 0x77a217c101006a 0xff423584370606 0xdbc22183b10182)) (q (w 0xc2e48405085e 0xe03f80c1019a 0xc03fc443079d 0x16ec1fe4003857a) (w 0x4a4158812b0183 0xa066c003019a 0x2732001c0cd09ca 0x19dc53440cd830a))) (q (q (w 0x175a15ecb310dde 0x110c1f642e385c6 0x110c01a87c68763 0xb2e1d887d90596) (w 0xec624c81871625 0xf3e16585a90fad 0x308a1f6c56506dd 0x17141ba813d03f6)) (q (w 0x1a8421687c8827b 0xf3c20582cb0fae 0xb4616886ce83f7 0xdba075c0eb06dd) (w 0x297c1b740df81be 0xaae155836e879f 0xe4a183c2f7060d 0xdf42e542f785ee)))))) (q (q (q (q (q (w 0x16bc202439383c6 0x2ecc26e837c885f 0x1b3c46082f70846 0x214c20c85cb142a) (w 0xbbc14742f7806a 0x7fc22e862b0526 0x10bc211428f8832 0x13e442c8467051e)) (q (w 0x214c17b84fd0d12 0xa3e01a87990832 0x77a17bc129071e 0x1a840c281ed107a) (w 0x78428485730582 0x156c12884b510b2 0x2d545d9845d06ce 0x19a44c886ef055e))) (q (q (w 0x108c18a82c50cce 0x10642ec84f505ee 0xa3c01a81010f32 0xf944e1830684a3) (w 0x9442e586cf020e 0xdba083c419051e 0x11242aa42518606 0x26fc562428f84a2)) (q (w 0xb1617f836e8583 0xdba15dc2bb06dd 0xbcc1b742f7914e 0x396072836e85e7) (w 0xdba077c2b101dd 0x3641b740e781ce 0x35e06b836e81b3 0xdba06ec0dd06dd)))) (q (q (q (w 0x3b41b740e381c6 0x7460e8836e81db 0xdba154c2a906dd 0xadc1b742b5856a) (w 0xbbe177836e856f 0xdba0e9c1d306dd 0x7641b741d783ae 0x76e15881da83b3)) (q (w 0xdba15cc2b906dd 0x20841b742ff8602 0xbb6176836e8603 0xdba181c97f06dd) (w 0x264c1b74307948a 0xe3e51e836e86fb 0xdba1f2ca3906dd 0x20fc1b7442f944a))) (q (q (w 0x7760ee836e889b 0xdba22ccac106dd 0x28441b7447f951e 0x12e657b836e896b) (w 0xdba26bca5706dd 0x18641b744dd96a6 0x13963b5836e89bf 0xdba274c9d506dd)) (q (w 0x118c1b744eb933a 0x13b65a3836e88c7 0xdba047c08f06dd 0x17ec1b744f98c5a) (w 0x142e521836e89f7 0xdba1cec39d06dd 0x281c1b7450d946e 0x14664a9836e8a23))))) (q (q (q (q (w 0xdba28dc96b06dd 0xac40954545973a 0x1096212836e8257 0xdba1dcc3b906dd) (w 0x17dc1b745378a6e 0x15561588b248a9f 0xdba122c2b10489 0x11541b742b18cfe)) (q (w 0x100e201836e88ab 0xdba0b4c16906dd 0x88c1b741f783ee 0x6e60dc836e8447) (w 0xdba0b6c16d06dd 0x14c1b7446188c2 0xf361e6836e80a7 0x214a14bc29706dd))) (q (q (w 0x17321b7c85b0006 0x1b32118c2a10462 0xea22abc11d022e 0x1d322acc47b090e) (w 0xd43b8455f8d26 0xd443145658ede 0x984055456986de 0x6a617681a904b2)) (q (w 0x1342015c02b07e5 0xf845204261885e 0x51c387442f87b6 0x6643db83e1085e) (w 0x24cc32a8218885f 0x134629181d303de 0x19c445789b3036d 0x9d402041b78cda)))) (q (q (q (w 0x1a1432881b71396 0x11bc2328499031a 0x183c257882a88df 0xc3c020822506c6) (w 0x272c13a826f072a 0x634237832f0d52 0xeb455a42258932 0x23043588495065f)) (q (w 0x9d431a863f0d52 0x2f4415446f84de 0x6dc23784b0895f 0x6de2578845112e) (w 0x11be4608bd3139d 0x196a101c2031045 0x23143fe4107820e 0x21ec215886c8ad7))) (q (q (w 0x15ce2d7816c8adb 0xaea02ec03500b9 0x16d402e457b8b32 0x1c3c5428aa48b07) (w 0x1484266422b8456 0x2222a5c3570a96 0x74c26a40318062 0x6343a645898a52)) (q (w 0x24a422283bc8b1b 0x16f636a85808b33 0x189c2dfc5a90159 0x16fe2df88dc8bab) (w 0x61c39a80611375 0x1cd443c870f0fae 0x3ac09f45d78eb6 0x11145e0839107fe)))))))) (q (q (q (q (q (q (q (w 0x6442d48710827f 0xe462ea85af027e 0x1bcc51480eb0cf5 0xd6409f81870322) (w 0xf9c1c8845f0b5e 0x4fe1ed83f907de 0x6c329834f07d9 0xf9c1f7818b002e)) (q (w 0x1cfc03085be802f 0x2643ec401b8e26 0x6c2388155015a 0x19ec05d80eb13e2) (w 0x117c09f85af002e 0x11141ac82730722 0xf9c1f783f907b6 0x6ec05d88dc802f))) (q (q (w 0x168403084790322 0x1f2456a87050a02 0x7418d84cd0e52 0x11141ac80170a92) (w 0xfbc1fc842d0a42 0x16a4099401787ce 0xd6400b87d30a92 0xb9c39b40178a42)) (q (w 0x1ca40c887048037 0x162200dc01b003a 0xd642a480998b5e 0x4cc24c886c8267) (w 0x6c00b83db097e 0x111421683f90b52 0x203c26883cc827f 0x2ec16d877d116e)))) (q (q (q (w 0x1ac431f85af0a32 0x9cc4368737027e 0x6c00b83db06b2 0x111421683f90b52) (w 0x4200bc0170266 0x285a008c40107fe 0x4ce216801b88ba 0x4ca00bc43d002e)) (q (w 0x12416e4133887a 0x97209fc38d0096 0x75c26a418b80aa 0x2b41f1425d8a9a) (w 0x15e424c85490b52 0xb7622285490266 0xb9e21685490cc9 0x152421682dd0cc9))) (q (q (w 0x7fc0b6882685bb 0x1cdc2d785111122 0x152416e82e70b52 0x4cc216844506b2) (w 0x2661ac809905bb 0x1acc1068c1909c5 0x172c36c86cf0c9e 0x1f24431850103c6)) (q (w 0xb9e2808392841b 0x7ec17385a91121 0x83400e8579003a 0x1f4c26a81c50132) (w 0x1484222835905ba 0xc8204cc017085a 0x26421687ff003a 0x209c4af85ca8133))))) (q (q (q (q (w 0x16a439b886d015a 0x156c31240ad88be 0xb4c0f084e10416 0x1acc3b885570656) (w 0x1b6436783c70c9e 0x7643e485010b96 0x740f9831b038a 0x139405685490daa)) (q (w 0x102c04c81f7025a 0x10b42b7844504e6 0x9742098133002e 0x2b61ac85210b5e) (w 0x2e9a09fc18b027d 0x1d720c5c30b0656 0x226c3ec8827044a 0x16a4153873710da))) (q (q (w 0xf640a7855b0302 0x19402380890366 0xcac1c689a70966 0x4fc1b885050616) (w 0x10040088549069e 0x13342a585450b2e 0x2a9c0dd867b09ca 0x10f4221844504e6)) (q (w 0x9740568133002e 0x15bc09683590a42 0x10b404c85af0552 0x164596838c808f) (w 0xcac08e84d10b7e 0x148412e801704e6 0x4cc4df80bb06b2 0x3ac04c856f025a)))) (q (q (q (w 0x209c34085af008e 0x111439b886d079a 0x16bc2b7812d085a 0x1b5200bc0470132) (w 0x11c2d783590572 0x11c2d48016808f 0xcac29f88d6802f 0x237c139813f14a6)) (q (w 0xd64604825d0816 0x110c216801710d6 0x11e29089570b46 0x932044c0690739) (w 0x14405380ab034e 0x1c3c1508065071a 0x2243eb81e3034a 0x21e420588df04e6))) (q (q (w 0x1354216886b087a 0x120c447852106b2 0x5c221880d0016 0x1444de88d680a3) (w 0x102c46f8047101a 0x5c435843d10f2 0x211a023c42d0886 0x146272846301ba)) (q (w 0x23fc5e9810f0ef5 0x176c0ab86e309be 0x176442380dd154e 0x11ca04cc5a107da) (w 0xbdc18183b917a6 0x37415d40a78562 0xee442340ad8b46 0x110c00b8047015a)))))) (q (q (q (q (q (w 0xe2023c52112ae 0x1ad201cc0530ba6 0x1f5a029c5a107da 0x1ac4044863f08b6) (w 0x12644de84bf104a 0x9cc406810100a6 0x6441ed842d10d6 0x21e420588df0e1e)) (q (w 0xfe421e8443002e 0xd642908957008e 0x4e407982f680a7 0x18fc46085eb0616) (w 0x126425f86b10d4a 0x1f5c46f80610322 0x26446b40ad8aea 0xe402980ad014e))) (q (q (w 0xf9c1c485850e1e 0x150402383db07f2 0x30244ab84d50b42 0x21e422282730816) (w 0x110c00b886b087a 0xd64290825d085a 0x115c60084de8073 0xd6442380dd154e)) (q (w 0x22bc570803903b2 0x1c3c0c884bf0d4a 0x102c46f83db07f2 0x21ac21e88790932) (w 0x11e00b8443085a 0xaa427681f50d1d 0x84426d820880a7 0x11c02988d704f6)))) (q (q (q (w 0x193c460818b0bce 0x126425f86b10d4a 0xd64290825d04e6 0x21ac0fb888f038a) (w 0x21e40c883db085a 0xfe43878061087a 0x110c01c81d30fae 0x1654205801711be)) (q (w 0x1d6c23885d6808f 0x14e43c80bb01d6 0x18635386df0bb5 0x14c0dd845f0982) (w 0x64402384cd0a82 0xfbc1f3870f0022 0x237c22283db07f2 0x5c21e88790816))) (q (q (w 0x74c1ac85210886 0x18420440478072 0x11ec3ad80538932 0x1844ec409988be) (w 0x123c17a88d70326 0x102c46f845f0132 0x110c435843d10f2 0x21aa04cc5d9085a)) (q (w 0x237c0c9842d13b2 0x110c00b88790816 0x13342a08061087a 0x14fa030c3590a42) (w 0x1004423813f0656 0x1d6c07581bb0b2e 0x102c46f806108e2 0x264154843d10f2))))) (q (q (q (q (w 0x11c2a584cd0a82 0x764221842d10d6 0x148400b825d0072 0x14a030c27306b2) (w 0x209417a875b08e2 0xd64266854100c2 0x21e420588df0a42 0x10b400b886b087a)) (q (w 0xa2c2c540538886 0x7dc15884ed063a 0x2d442c540618552 0xd6409f831d05aa) (w 0x165426482a903ee 0xe40e9804700a6 0x15c42c840998a42 0x26419586030ef6))) (q (q (w 0x132403088d70326 0x9cc02380530b2a 0x10f443c840b11be 0x148412e842d10d6) (w 0xe40e985d906b2 0x237a023c0170886 0x21ac023880d137a 0x5c21e8879085a)) (q (w 0x22a029c40b0886 0x5c21e8879085a 0x18fc05840618886 0x12f40da86b106ce) (w 0x14840c384710117 0x1d6a04cc86b0202 0x2094030809905ea 0x11c40688df00a6)))) (q (q (q (w 0x10f443c842d06b2 0x14e2058443002e 0x6441ed80610975 0x1c3c172863f0d62) (w 0x74c3eb805307f2 0x11c40681010072 0x110c43c842d10d6 0x102c00b88df087a)) (q (w 0x6ec075875a8073 0x4401c845f08e2 0x21e402983ef07ce 0xe621e8443002e) (w 0x109a023c2b90375 0x28641f385e318da 0x1b5426685a1008e 0x9cc01c88a30a92))) (q (q (w 0x110c00b852106b2 0x1ac431082b28073 0x61c0638499097a 0x1b5424481c50eb6) (w 0x21e420588df06b2 0x110c00b886b087a 0x160422f8039085a 0x14e01c8443002e)) (q (w 0x1362030c5b50071 0x203423783390616 0x24940ff80330cde 0x5844478aa70cae) (w 0x228c2a4812b099a 0xd6446b819300c2 0x102c46f8521088a 0x5c435843d10f2))))))) (q (q (q (q (q (q (w 0x14c01c842d0886 0x17e43bb4033838a 0xd64019858106be 0xe422180170a42) (w 0xe41ac85bd00a6 0x245200bc0170886 0x111439a88250326 0xe629e888e8067)) (q (w 0x76c29e8483111d 0x1cd400b889f0fae 0x10b44358915088a 0xa6c0ac80a280a7) (w 0x3ac08e880d00a6 0x5240dd881302ce 0x1941d480110456 0x9cc005809107e2))) (q (q (w 0x1c3c0198173002e 0x1d6c0be877b0322 0x111439a8915030e 0x186163868280a7) (w 0x223c04cc53d1019 0x51c28787d7023a 0xdc451a838d083a 0x244032805307d2)) (q (w 0x227c1ac827300c2 0x1c3c0198173002e 0x1d6c0be877b0322 0x111439a8915030e) (w 0x28d2029c42d10d6 0x14c2ac83e90b9a 0x1c3c019801704e6 0x1d6c0be877b0322)))) (q (q (q (w 0x111439a8915030e 0x8c40ad80a880a7 0x36c2ac83e9012a 0x1c3c3bd875b00a6) (w 0x24540c8817d030e 0x1cd400b81730066 0xcdc04c4033888a 0x126c07d808a80a7)) (q (w 0x130c44780530ef6 0xe24435887910ae 0x120424384890716 0x1a0c06d842d08be) (w 0x26c03680650f2e 0x1cd400b889f06b2 0xb3a029c033088a 0x10b443580fb159e))) (q (q (w 0x117c01984450e6a 0x18602c848110f2 0x2ec48a83e105b5 0x21ac3878017113e) (w 0x111439a8053085a 0x90c01889568117 0x22c553814f0716 0x14c1ac806101b6)) (q (w 0xc63bd83a1072e 0x21e4030c3e1122d 0xf8424c8bb48117 0x5bc43c855b0616) (w 0x26644f843d07b2 0x26e44784ff02e9 0x116c4068327027a 0xf8425f86b10c7e))))) (q (q (q (q (w 0x124425583d510f2 0x1243cd827f0132 0x4c005809706e2 0x9fc04d4097913e) (w 0x1c401787d70906 0x5c44f83e10066 0xcdc5c8880c8133 0x1ac431f8099108e)) (q (w 0x227c24c83e1097e 0x1c3c02c8033002e 0x111439a842d10d6 0x5c04b843d10f2) (w 0x1c3c01984450e6a 0x10b4435803100a6 0x155417a40318712 0x255c017884700d2))) (q (q (w 0x36c1ac8aa70716 0xc600b80310ab2 0xc405d843d0115 0x14c387842d10d6) (w 0x111439a8017113e 0x2bd2018c0590066 0xb64406810103c6 0x12c3cd870d09fe)) (q (w 0x227c00980650092 0x14e39a882500b2 0x211a045c4890b01 0x36c55380e900a6) (w 0xd64216886b0116 0x16540198017088a 0x14e261888f0b46 0x36c243848910ad)))) (q (q (q (w 0x91c0ed82050f36 0xe2c4ab84cd005e 0x14e00b835900a6 0x5c1ac8bb10b11) (w 0x137c0a2877a8117 0x7142ce80f301f6 0x9f427f8bb109aa 0x130c447808b0fae)) (q (w 0x36c243848910ae 0x1cd400b889f06b2 0x209402c8033088a 0xe2c029842d10d6) (w 0x1dec195813e812f 0x211c08080fb101a 0x7140eb802f0b3a 0x2ec413e84ff09aa))) (q (q (w 0x130c045888f0fae 0x122442b81e50b46 0x227c1ac8273090e 0xcc2228735002e) (w 0x10b4435882500b2 0x25c1c4838b00a6 0x223c27f86c48117 0x15043cd84ef0e1e)) (q (w 0x165c032804b038a 0x11544ab84cd0a8a 0x25c0458aa70376 0x10f41c5838310f2) (w 0x1cd444f835904e6 0x5c02980eb088a 0x3ec24d826a8097 0x111439a842d10d6)))))) (q (q (q (q (q (w 0xf843bd80590066 0x69c3878017113e 0xc40cc81ab10f2 0x72415940318096) (w 0x1264026819d0c2e 0x22bc4928897108a 0x223c31f86b10c6a 0x18dc2da88a30256)) (q (w 0x1cd406380590276 0x12c03087968097 0xcc01680ef015e 0xc43ad80c700b2) (w 0x111439a8017113e 0x1a0c22f83768097 0x1e5c0348071182e 0x227c222873503f6))) (q (q (w 0x25dc0dd4053802e 0x15fa030c0330802 0x9fc23284970a6a 0x22e1f08c171736) (w 0x1840458a7f0e1d 0x12c029869109fe 0x1a1c4928845098e 0x18fc35880d30c76)) (q (w 0x16d4451812b111e 0x164019813b0c6e 0x227c018875b018e 0x12e2228735002e) (w 0xa0440681011351 0x1f5c3cb806900a2 0x111439a8017113e 0x305a028c0590066)))) (q (q (q (w 0x14029c0a102a6 0x19d44d9862911fe 0xf8413e86710ce6 0x34c00440058382) (w 0x23fc1ca813b06c6 0x29dc33886751366 0x1b40328847015e 0x209402880050e1e)) (q (w 0xcc44b88450816 0x1cd4018875b00b2 0x12c00b889f088a 0xa24049807c800b) (w 0x1dec0d083f30056 0x6ec1c4845f059e 0x9cc006840100f6 0x814002804b0062))) (q (q (w 0x3622287350076 0x1c3c1f0827f00a5 0x18a4006868300da 0x2401d83630c76) (w 0x225c422840b01a6 0x5c44f80590066 0x31405e80bb0096 0x111439a80310eb6)) (q (w 0x7dc5ca888e801b 0x230409c8101101a 0x3435886a50c7e 0x1640198017113e) (w 0x3602584450e6a 0x13042ed85770421 0xc0c23884ff038a 0x10140fb88a3111e))))) (q (q (q (q (w 0x4ec01f86348057 0x111439a8059001a 0x374015403f8066 0xaa40b48361108e) (w 0x1934358803f0562 0x18dc31d863f0dbe 0xcc139800d0276 0x1cd4018875b00b2)) (q (w 0x12c00b889f088a 0x374130400d800a 0x22403881d3108e 0x1400681fb0a52) (w 0x161ac82730096 0x2b7a006c6e913e5 0xac41694005800a 0x1600289148057))) (q (q (w 0x16a018c11b08b1 0x18d4352819d072a 0x12640278969095e 0x1f5c48a8897108a) (w 0x7dc44782f50eb6 0xaa40b4803110d6 0xcc002839d0562 0x5c44f84450e6a)) (q (w 0x2f4004403184e6 0x1a941ad839501a6 0xeec2a740098c6a 0x5c20080dd0376) (w 0x1d6c4e18008807f 0xdd40b1885704a2 0x133401f88470076 0x102c261850f0a8a)))) (q (q (q (w 0x225c39a884506b2 0x1114018880d0066 0x14139839d0fae 0x1f5c01c8017113e) (w 0x20340028273073a 0x227c22287350062 0x2648a8adf002e 0x74c34e83350fad)) (q (w 0xc620781b916aa 0x124c33a86b104e1 0x5743ad863d0c7e 0x6ec05d80eb026a) (w 0x211408084e70062 0x5c44f8033112e 0x10b44358009104a 0x111439a843d10f2))) (q (q (w 0x24f40238c088063 0xc440682a9181e 0xdd402b888f0702 0x9cc009800b00aa) (w 0x1152018c36706b2 0x13a455384010702 0xd64139803109d6 0x7e452c4031802e)) (q (w 0xea42a08951084e 0x58c26683db10ae 0x141ac8273071a 0xcc53b86730d0e) (w 0x244128017113e 0x47407980b88073 0x7840f1880d127a 0x13d4287820b111e))))))))) (q (q (q (q (q (q (q (q (w 0x19c445789790072 0x1f5c13e8a770cda 0x5a40e281d3108e 0x10041ff840f0372) (w 0xcc2cb85a50b42 0x244128017113e 0x10f443c842d10d6 0x34c0b840398062)) (q (w 0x26cc47f84b10546 0x275c338867501ee 0x14a43eb827d14ee 0x227c0198897108a) (w 0x21ac0048825002e 0x1cd421e8879085a 0x3ac3ad80bb088a 0xe3c406403b8376))) (q (q (w 0x275c60480f30202 0x228c05d82b9084e 0x209444f827d0676 0xfe075875b10f2) (w 0x162421283b312e9 0x1f5a023c01706b2 0xe341ed8047007e 0x9cc01c81bb0076)) (q (w 0x111439a801706b2 0x10f400480050066 0xc6018842d10d6 0xc422f80330c3d) (w 0x227c004882504fa 0x2b7c21e8879002e 0x10941dd89748013 0x243eb85290b12)))) (q (q (q (w 0x1400b83590062 0xa8c1b183548013 0x8625180208063 0xe645185b50011) (w 0x1f5c02f81c90bc9 0x107201dc7350196 0x1ac425f83db123e 0xcc31a863f115e)) (q (w 0x195a01fc915000a 0x4ec01182b3009e 0x223c01d80cb007e 0x2439a80390256) (w 0x111400b889f0066 0xee56f89150932 0x21ac48a80331435 0x3cc2228735085a))) (q (q (w 0x1bb42508278807f 0x251c3528991075a 0x12642ae8945083e 0xfc063804789ce) (w 0x225c422840b01e6 0x227c48a85d90066 0x24095888f002e 0x21ac22287350072)) (q (w 0x5ac387403f885a 0x20f45cd880d044e 0x2454139849903fe 0x4ac4478017113e) (w 0x1cd4004842d10d6 0x2094352803f088a 0xaf43bd403f8072 0x5c44f8915007e))))) (q (q (q (q (w 0x21ac01c812b111e 0x1cd40048825085a 0x3fc2a8403f888a 0x4d409d8a770382) (w 0x209401f875b018e 0xec0048033108a 0x10b443584450e6a 0x18d43368017113e)) (q (w 0x1341d18134807f 0x225c42280c70932 0x1cd401d80090066 0x2454216886b088a) (w 0x1a9431a8017113e 0xee01c803f0c22 0x5c44f8b951229 0xe4004812b111e))) (q (q (w 0x10b443584450e6a 0xee01d803f9182 0xf0413c84510751 0x176400b840b02a2) (w 0x4407781ba8097 0xf44009800b0096 0x2e22f844506f6 0x91435f860711d1)) (q (w 0x29413680f3085e 0x65c51a8047012a 0x1343ad80db0096 0x2c20e87d70062) (w 0xf6c1ee839b0966 0x2e6c25f845f0e1e 0x1a9436184bd075a 0xec248803f0c6a)))) (q (q (q (w 0x10b4435812b111e 0x245425b80390bb2 0x225c01980050012 0x102c44f88450e6a) (w 0x1600b844506b2 0x2e0c280d51171 0xdca008c2cb0fad 0x2e0c4a7401383f6)) (q (w 0x4600980108063 0x20ca009c5b90d15 0x1c5c5d74033803a 0x90430a81368077) (w 0x1edc5dd82ec807f 0x2f4c073844c8097 0x196416a404b8096 0x15e400e840680a3))) (q (q (w 0xb7c39a40538832 0x75412a875c80ab 0x1662d687fc80af 0xd638180350e09) (w 0x61406480f313ad 0x94421381df071e 0x21a4202842304fa 0x1e7442685c1168a)) (q (w 0x1e064800680b7 0x309c43480c30069 0x440e987b90526 0x1e740f081e3057e) (w 0x108c003846b05de 0x101c12881df080a 0x172400185691252 0x64c4a64007909a)))))) (q (q (q (q (q (w 0x218c35b886880c3 0x147c54d40658006 0x32c02f85e480db 0x24a4030872880f7) (w 0x78c224885f0b92 0x1b42f88a610ffe 0x1e8a036c00310c6 0x5345b084cd06ae)) (q (w 0x14b42f8859b0ba2 0x16543d5407d8a92 0x152429683b7099a 0x13341a980308113) (w 0x1ca442f85cf0b2a 0x22e42685c91252 0x1d34178847d15a9 0x1f459380890116))) (q (q (w 0x14b422485f10a92 0x1b400887b10ffe 0x110c42681e70886 0x1b4000881680db) (w 0x11ac1fe40018ade 0xd0a036c1871626 0x15f203ec2950342 0x9fc1f08c3b0d96)) (q (w 0x269c409807d0e0a 0x1ca43ce855d00da 0x21a427f85c91252 0x17d400188630002) (w 0xbec20282eb0646 0x442e4892910be 0x1b611682fd0e9a 0x110c1fe85bb00b5)))) (q (q (q (w 0x24a439480111536 0x1943ff405b8b92 0x44036881700b6 0x1c430405b8002) (w 0x30b43ff85b700c2 0x1ca4426844910be 0x110c02d85c91252 0x205a003c405102e)) (q (w 0x1ca420282510abe 0x21a42ae85c91252 0x18600188630002 0xf3c341811708e5) (w 0xc54005406589ae 0x2ac04680a28017 0xc4409287050092 0x2dc185865504ca))) (q (q (w 0x169c16a89a70362 0x17040f4838f0aae 0xad4262800b0ffe 0xc431879d03a6) (w 0x24a439488170326 0x2e3a6885f0b92 0x157418186930ffd 0x24a4394800310c6)) (q (w 0x744005406d8b92 0xcac02484728017 0x7a4032838f00a2 0x142024c2b70b82) (w 0x17040f48049005a 0x1b415b80610ffe 0x109c128874d0016 0x17cc40b85dd05fe))))) (q (q (q (q (w 0x24a43ce80070bea 0x16c00088690b92 0xef443540018182 0x12dc0998001000f) (w 0x42005c00110d6 0x16cc0594049843e 0x10ec2d6887880a3 0x1862d4885a80b7)) (q (w 0x1014032c5a90165 0x1f60e9801080db 0x22606b82ab0575 0x2212045c115071d) (w 0x16cc42d85b10072 0x1b422784051146 0x1b628a885a8073 0x42046c40b11b1))) (q (q (w 0x86c008406780ce 0x25e0018862812b 0x2660c281770e29 0x26604c834d0e25) (w 0x25843b9817b0e55 0xfd45e8872a8137 0xd84183832a8143 0x2bf428a40a38552)) (q (w 0x1dec3b08447011e 0x4440798129149e 0x29e494810d0226 0x2b63a481830ec1) (w 0x192057cbbf0a05 0x29c08a818308ba 0x23c05380b50896 0x444089810d015a)))) (q (q (q (w 0x6243a740658896 0xe3c17680430e0e 0x50c035802f0af6 0x4a4039817301c6) (w 0x1ae032844b0666 0x1184051848d0e91 0x4a403980df0286 0x2b62e084fa814f)) (q (w 0x1d3c0c48bc50e0d 0x5cc032806b014e 0x142053c44b0666 0x213c02d884f06ca) (w 0x112c3b980a701ca 0x16e2d680e080a3 0x1d6c21d85070e99 0x63406f80e100b6))) (q (q (w 0x50c03a804280b7 0x194028805b02e6 0x28c24686f88087 0x11840218bc5015e) (w 0x1440ca805b0286 0xccc094807302e6 0x10e03580650896 0x37c05980ad1445)) (q (w 0x5dc0c1874f04a2 0x10e22580650086 0x14c394842b05bd 0x5ec021815f0136) (w 0x16a4128877c80a3 0x474597405180a2 0x105c2bd832d1572 0x3ac29b82ed066e))))))) (q (q (q (q (q (q (w 0x16e2cb81510902 0x14402d82510619 0x14c394405b8b8e 0x1ae162832a80cb) (w 0x10f42d6828f0619 0x265c03582f680eb 0x16c03a80a38242 0x64c383405180a2)) (q (w 0x654395405b8de2 0xe3c1764075831e 0x28a057c997014f 0x10c028809b0b8e) (w 0x1940c9801a8147 0x6e02880430146 0x21e4028c5c1014d 0x14439a40a38f42))) (q (q (w 0xccc051819300e6 0xb52028c0430036 0xcac176802f1682 0xbe18382bb0106) (w 0x1cd428687250b82 0x28e0a882a900e6 0x2e5c2e080e7005d 0x28c0c987a110f2)) (q (w 0x16c028811d022e 0xccc154809b00ea 0xbe00d804302e6 0x14604983f71631) (w 0x964028844917a5 0x20c0ee80a480b7 0xfac02580e707ca 0x164c2e080f117a6)))) (q (q (q (w 0x24c02d82d50a76 0x1eda02dc2a9065a 0x16e02d82ed0892 0x11243bd817b0e69) (w 0x6c021817300b6 0x112439a405b805e 0x1d6017801b0086 0x1d40c784490e1d)) (q (w 0x16e017801b00b6 0x17041e7899700d5 0x6c0c782570e1e 0x1ac38a408380b6) (w 0x1cd437883cf02fe 0x10c199808300e6 0x2ba041c05b0036 0xe12049c05b0b82))) (q (q (w 0x5ac1b0814b010e 0x1edc04880850656 0x21c3d7408587f6 0x165c10080f1162e) (w 0xb4c0d1804b0b26 0x2141fd82f70a16 0x1aa042c7b700d6 0x14442340878f6e)) (q (w 0x165c1008b51091a 0xbdc28582d30096 0x12e0428403010e 0x1ac16983610351) (w 0x12c04882f907d6 0x5ec049877b0f6e 0xbc02d808300ea 0x1cd200dc1730036))))) (q (q (q (q (w 0x2a2017c75b030a 0x2441fb823f0492 0xcac0508173019a 0x10c00d8099002a) (w 0x10ac52a83068097 0x284154804b00ca 0x6c04c80150656 0x10fc52a404b8086)) (q (w 0x284025802f015a 0x10c00d8099023a 0x16b42d480808097 0x1940c287530e9a) (w 0xbdc1e785c7005e 0xaa408e8a2f0096 0x12e021801b0132 0x1463a6801d0661))) (q (q (w 0x1442e3812105ed 0x6c04c85a90eba 0xcc202dc1850086 0x12e41be406b8856) (w 0x16c035833100a2 0x28419982a9030a 0x12e02580430036 0xe3c2d4842702a9)) (q (w 0x1cc03285c70242 0x6c04c83330096 0x1124050404b8086 0x10c00d804b005e) (w 0x1ffc00e83ca8037 0x10e22187b6805f 0x12e184834b0262 0x2ae40258b870385)))) (q (q (q (w 0x1582028c68306a2 0xd44341851f170e 0x146a02dc04b1572 0x14402d834b082a) (w 0x8a402586830a3e 0x12e1a5804b04e6 0x14602582330469 0xb8402883170085)) (q (w 0x1af402582330d1a 0xe9400e85668087 0x1af40218399073e 0x14bc00840438a72) (w 0x16e3d5801080a3 0x502032c4b9052d 0xc6c2b4406b8886 0x1d60d3862280e7))) (q (q (w 0x11da040c2a90d1d 0x14b40084083862a 0x21e1418010810b 0x42048c29b0021) (w 0x149c0084093853a 0x26e29880108133 0x42050c5230021 0x145c00840a38a52)) (q (w 0x29e1438010814b 0x42054c2850021 0x1e4008407780ee 0x1be037801080f3) (w 0x42034c0690021 0x7a400840ad83a2 0x2c60f58010815f 0x4205ac1ed0021)))))) (q (q (q (q (q (w 0x73c00840b783e2 0x1c603880108173 0x4205ec1ef0021 0x85c00840c18432) (w 0x4610e8010818b 0x76a064c2050401 0x64c0db40cb840a 0x11e02e8046819b)) (q (w 0xd2206ac0430611 0x3542a484cd0a3e 0x1a8c341804b06a2 0xbda021c6bd0086) (w 0x16a4021404b8562 0x35e2da804281ab 0x1b3206dc5b30085 0x141c35140df845e))) (q (q (w 0x211c21d84470d9a 0x7c35740d581aa 0xc36e829f03fe 0x1d2206ac0d50e4a) (w 0x36c35180d5087e 0x10c59d853281ab 0x1a0c06a86db0b82 0xe9417185a681c3)) (q (w 0x3842ff81bd069e 0x35436d82a90b82 0xd4434180db0d46 0x35c42380430bb2) (w 0x10e02185a901be 0x1654256837f0851 0x46426a84cf06ae 0xc4a06ac4d506ba)))) (q (q (q (w 0x96c16940d7893e 0x168c0d740db815e 0x3cc16982d90616 0x22bc2e280b7128a) (w 0x304404a40b79182 0x1f418140df8092 0xb5432a80c081c3 0x17c0e4844081c7)) (q (w 0x9f4020825281cb 0x844097803e81cf 0x2494326863d0cde 0x71c348865d0cbe) (w 0x13fc072861501ce 0x2bc040403f84fa 0x9da040c2f307e6 0xdc06540e5802e))) (q (q (w 0x154c05c84ce806f 0x2f409182228173 0x3c00a80428197 0x29c024400f8032) (w 0x660c680d0802b 0x34616686550189 0x39e3be817d0e6d 0x12604880770091)) (q (w 0x29405380b50021 0x17c014883a8123 0x17e24e83d28053 0x16ec42d80050f89) (w 0x10dc2dd8a9e800b 0x8e415682d6814b 0x1332074c00f0656 0x2c9c2cd8b87006e))))) (q (q (q (q (w 0xde2f8851f0a92 0xb4c05c80af01d1 0x127c58a40b989b2 0x3ae007882e81d3) (w 0xba2077c00f07e5 0x3c44540f1801e 0x43e0078426821b 0xcaa089c00f09f1)) (q (w 0x3c6224115801e 0x1d600780748233 0x1952091c00f0561 0x3c0154125801e) (w 0x12e007804a8057 0x202068c00f01a1 0x3c0714081801e 0x38e283885a801f))) (q (q (w 0xee24c83690075 0x2dea095c1930915 0x21c078412d865a 0x8c21040eb81d6) (w 0x1a94159813b009a 0x25a402789250c6a 0x4ac07b80c7001a 0x4289400d8932)) (q (w 0x1ea011c005014a 0x12a4407404d8392 0x237a03dc0050a3a 0x126403d80f180ba) (w 0x61c46f407b8046 0x20544db885c81ef 0x4ae2e0809b0886 0x1c0c07d81190ac9)))) (q (q (q (w 0x17d424c8c3d1436 0x4ac03f844311ae 0x1402e80a50406 0x20a4006407f818e) (w 0x110c42c885310aa 0x1fc002805d0006 0x1ec07b805d11be 0x362da802300ba)) (q (w 0xfa03dc05d0f0d 0x126450d882b01fe 0x142da807a807f 0x3600680a50e9a) (w 0x3442f85b50395 0x12006c005014a 0x36006807b8892 0x12000c00110d9))) (q (q (w 0x4ac2b5407f8886 0x20542fa80eb0ede 0x174006807f10ba 0x31e05280050002) (w 0x1d43528b9b0069 0x14f424c83cb009e 0x145400180730bea 0x1fc42e884f102a)) (q (w 0x402e800d018e 0xd610180a5000a 0x1a52023c151008d 0x40a03ac193094a) (w 0xd541eb8a6f0dde 0x157435580ff007e 0x9f427f84990326 0xfc4b48b8c807f)))))))) (q (q (q (q (q (q (w 0x13fc13e84991236 0x2154023800c807f 0x217400180731052 0x294002800100ba) (w 0xc1408a40478326 0x26c2dc868b0172 0x3ec1e5876f0b82 0x3402380f30202)) (q (w 0x1fc427885d006a 0x294002800100ba 0xd44278075001b 0x14000805d00fe) (w 0xd4006803f014a 0x213c42e800300e6 0x14000805d00fe 0x2364203400d814a))) (q (q (w 0x294000805d10ba 0x3603f800d000a 0x294000805d0209 0x142248005001a) (w 0x1c40348042801b 0x362da800c806b 0x7c40a80171219 0x16ec002800d0ade)) (q (w 0x213c00b8836807f 0x2eb43338991055e 0x11e011803f001a 0x1ff400680171205) (w 0x214530807b008e 0x8a023c005001a 0x11e02380718b06 0x17c405284430789)))) (q (q (q (w 0x16d4002800d008e 0x110c2248364808f 0x117c01b40738a4a 0x10455e823b046e) (w 0x1442a85b510ba 0x340c985bb00fe 0xc3c01180470932 0x13430a88ef007e)) (q (w 0x214c01380bf1052 0x1fc00280030b76 0x11c24c803f0326 0x16d442e80130046) (w 0x3603f80a50b76 0x3403f88cd0009 0x1c446f80230a0e 0xc6c44840058b5e))) (q (q (w 0x21b41168816801b 0x8e278887a8027 0x209a013c02f101d 0x4542f4402f83e6) (w 0xfe07282a4806f 0xc5419e82510b19 0x141284041800a 0x2cc00e8598808f)) (q (w 0x21b2026c08d0862 0x27c4504071885a 0x3401f80170b96 0x12644de802703ee) (w 0x1c420c804d0e6e 0x172a03ac56d000a 0x1ee27e855d05a2 0x228403d84830019))))) (q (q (q (q (w 0x1f403a8419002e 0x114134400d800a 0xb445be8a890592 0xa43348101062a) (w 0x1b6431f827d0c9e 0x5c45085090b96 0x13439b8075001a 0x2b1405e8bf6801b)) (q (w 0x38405d83cd0672 0x172c36c86770036 0x3401381f7007e 0x13439b80750832) (w 0x29dc4504029800a 0x1b6433b8029002e 0x7dc00d803f0b96 0x1d420c800d004e))) (q (q (w 0x10640b6400d800a 0x14038800d104e 0x742168728801b 0x191a014c04d001a) (w 0xfe00e886909fa 0xfc022c40503e5 0x28c572843d10be 0x1f420584c7002e)) (q (w 0x3400e842d0052 0x30240074029800a 0xaa403e83590146 0x2fdc562403f800a) (w 0x2bc01f404d88a6 0x10b40148027021e 0x66a014c005001a 0x10201fc0050036)))) (q (q (q (w 0x21a420581f304fa 0x1b6433b8405003a 0x5c43485090b96 0x3400e842d0052) (w 0xfc0224041800a 0xa400b88690816 0x14006801d085a 0x5c0208026802f)) (q (w 0x2c42f4017885a 0x3400e842d002e 0x1012005c0050012 0x110c005400d800a) (w 0x5e2cc87288017 0xbd2005c5a90015 0x2c0044029800a 0x4941b04009800a))) (q (q (w 0x2e05e80c1012a 0x37a004c4430011 0x43a01fc04300de 0x1403380950162) (w 0x11605a810e8083 0x10c01f806f012a 0x10600280890082 0x2402a8439002d)) (q (w 0x1be0048a2680ab 0x14004803906f1 0x2092038c00905be 0x43a03ac7350072) (w 0x42c01f8067002a 0x1403e80890142 0x1a7a00ac009143e 0xc542e58913081a)))))) (q (q (q (q (w 0x1bbc33b8baa807f 0xfc4b8890b040e 0xf1418a84990a42 0x16400484190b52) (w 0x5602a80150012 0x241e280a30081 0x16a4002807d0832 0x1a7c287803e8083)) (q (w 0xf140d6841b0a12 0x126420c80090b52 0x15400a804100b2 0x38c02a80530012) (w 0x1c400ac0550012 0x56002801500ea 0x22c416184db0d25 0x191c19c874b0cda))) (q (q (w 0x217418a819304a2 0x42c42980050b52 0x1f400485a910ba 0x2402c85ad000a) (w 0x26f402c403f802a 0x170c25a809c8083 0x2174323850110a6 0x213400280090b52)) (q (w 0x540048041007e 0xfe00480590b5a 0x13f442980450b85 0x16a442e88590c8e) (w 0x592022c0050012 0x213442c80450a12 0x1642d681930012 0x2400a8041007e)))) (q (q (w 0x2054006865a807f 0xfe01f85ad0012 0x11c451404180de 0x216a020c03f0082) (w 0x352022c00906da 0x14e2a486330b42 0x216c03e85b31146 0x14841a0886b0012)) (w 0xc202ac005113e 0x130424e86130756 0x61c543846b097a 0x18c3150792))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136903559970902),(1,2040039),(2,53),(3,136353804877910),(4,1876181),(5,1044935729870856232),(6,2072769),(7,74357498019806494961467432),(8,1044931881714384936),(9,1013427572224737344),(10,1117018613883871256),(11,14362001432),(12,12986944727088997343261),(13,100609676443681),(14,139102516093015),(15,16711688304),(16,6937277362911205783907758458003481),(17,1008874494372872279),(19,963870384137904182),(20,1581213),(21,869295344537747508),(23,7896071222853985009728),(24,3925083619056008801693363888679545707216183316),(25,139103522725975),(26,9799016488),(27,7932924208294994952351),(28,12953264180),(29,4169428086951825301583),(30,53171412006152339592386521244270780448),(31,1117018613884067937),(32,1117018613884362849),(33,9798992004),(34,138555109974136),(35,2072733),(36,1044941227429077032),(37,1107991623487373364),(38,453136229264543663659063386132),(39,227056735281246),(40,16175145000),(41,5132063720829699118349136723959928),(42,337598160362150565416075602649823417008153),(43,1135023664799686749),(45,1139547611433148456),(46,8322211925),(47,4169401053807980822560),(48,136353669947476),(49,19948751844240868136501252),(50,671110017394835484),(51,84121834545192),(52,9195020328),(53,16980582424),(54,116556286296088),(57,136903559970912),(59,9731907624),(60,10268778536),(62,125905154768936),(64,1107991623486570536),(65,436884901674033174),(67,106114751782952),(68,90170222338100),(69,9076766458802043297844),(71,1031424930250530868),(72,1085494515534463016),(73,132504104607784),(75,136903559790678),(76,136904835899432),(77,16712015912),(80,132506789388328),(81,15638241320),(83,132503030849576),(84,97318524297256),(86,90718635196456),(87,100617059360808),(91,15238051037009635106856),(96,1044931881714614312),(97,4169401060404111065105),(98,792724804889280552),(100,1035923583015108649),(101,968374534258720808),(102,65967969625543085155113219779864010777),(103,76171514195261814314893495),(104,7047480485058945548328),(105,12987016787980898795549),(107,3579082717203190243353),(108,86321663205428),(109,824256050333138984),(110,117107988783156),(112,1031424929914322984),(115,9297870665461944557601),(116,4169428084752466051103),(118,117107988668468),(119,12953436212),(120,68177774698520),(124,138552828133461),(131,7821964470642155118617),(132,391848904930615321),(134,9445746381770133438623),(135,16979968052),(137,9335183005420361007156),(138,105015642783903),(141,1080982120351064196),(143,9150553435095270719608),(145,106115691372596),(147,16711131160),(150,68009715129624356646543510),(170,16912449560),(188,47833118146591),(214,1139542655241158743),(223,34156250018198482768502816),(230,15302557821),(234,954848891298914397),(235,125905692565556),(251,127008962437172),(254,3579060199205053530137),(255,3800466176181140906009),(263,7896161272852541333529),(265,4058720593213074628633),(266,8215069155850231684807248299835396),(272,10330469431197724491796),(274,2150175606465433765494005126373401),(283,3579091739246523187232),(286,4612122915421945012246),(293,123159530176599),(303,12986944727638753157145),(311,1441187618040913952),(314,1441187617906696224),(326,16912424984),(328,123159530381408),(332,75263454127393266681176089),(340,12282388532),(349,97867541938228),(352,475416127657131489626027114516),(354,11611119668),(361,104465886920854),(367,116558434082840),(377,12953428020),(383,16979959860),(384,9076622330418150146100),(399,123709286187092),(402,1139536058171293783),(404,53332488495135),(407,4259921468106212272031499244111837058151317536),(410,1950120765420806176),(418,1491011),(419,32040223973969267557703684),(437,136353803845717),(438,138555109081173),(439,116556286443604),(455,1107986125392363572),(467,1720437186572705854),(471,13023815693936053395461),(472,4058720595963329880089),(474,138551350698048),(479,117661972275286),(481,1860180166660710432),(482,138552828133500),(483,207264451928095),(487,1121500773102043188),(498,1031422181135917108),(514,16980123700),(520,138555109965948),(525,4169428083101386858537),(529,1139528367697559616),(563,1139536064412590180),(564,1139547609150963766),(567,1022613432602728661172758437953),(570,1139534415615606868),(575,968380035038961716),(578,1441187617638129681),(586,1585320401255530525),(613,12987016787981436035104),(617,16643711061),(619,1121500773101920308),(622,1031422181739896884),(633,136903426228278),(643,712789),(650,136903425425432),(658,138555176222816),(673,119687567144357779625852969),(675,495449289687171103),(689,138554572144725),(697,1135024766794563705),(707,1139547059529613432),(719,1121528813735911607),(756,7932955736241568268447),(774,9187446928742395822239),(782,2793793),(789,1139543212245655728),(798,3514649),(799,3547417),(804,954846144130785364),(805,7822243730107432730708),(813,138552693170260),(820,3547447),(827,3547457),(834,14942340130748496445506),(837,1139536064413335652),(842,1855545173246025760),(843,9335174030108284944436),(860,436900847075967008),(879,3416445),(913,548888),(970,53331683188767),(971,1116968032187777040),(1120,3383679),(1125,8744711522236567945300),(1126,136903425523796),(1135,8053751832),(1141,4169428084752600662048),(1145,3416405),(1151,3514721),(1154,138553766936697),(1160,495431697299800096),(1164,1441187618577842208),(1185,4169428067158266871840),(1187,3579091739247999451158),(1203,3449175),(1223,3579091739246523301920),(1241,3449113),(1246,436896996973273113),(1256,116560447381558),(1293,3579060181061098192916),(1295,16913170553),(1296,1080990368634101844),(1304,210012559884319),(1311,34156213156237184156049425),(1316,47833118138393),(1322,954848893111279751),(1328,140754200363191),(1339,1441214007527940128),(1340,136354744402004),(1344,14906410425567597305888),(1345,16644866260),(1347,436899197338763296),(1348,1396149973036507155),(1357,1867862),(1361,136354743689336),(1365,10330559509787811454981),(1369,8892402629997260832913),(1373,9335178533710396661980),(1384,9482747966750479745108),(1393,1134993975838253151),(1418,4169428084752600760352),(1421,1445715960505622566),(1423,122113314174702019078856736),(1437,1153058410315260133),(1442,1139547611433148645),(1455,12544222866020157857817),(1475,9335137996365948010660),(1484,1040435979809603750),(1485,12987016787982039588881),(1516,9150287705672744869909),(1547,12987016787981905371153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x18fc58f8a890429 0x1ac41d786770cd2 0x61c44b80550062 0x11ac06b877b062a) (w 0x112018c00910b6 0x20340188825001a 0x1045ec875b068a 0x2442d80150252)) (q (w 0x11c1b64031807e 0xf2022c00910b6 0x942658b5f0c3a 0x3d407e8063075e) (w 0x11ac0c982210276 0x1ac4265803c804b 0x9431e863f0cea 0xf7402f40258326))) (q (q (w 0x2f6423580c3004a 0xc5454380450eb6 0x216c09488250326 0x228a012c8970012) (w 0x13542a084050bb6 0x23cc36f8b5f06a6 0x11ac3878c170d4e 0x216c014875b0092)) (q (w 0x14051807d0012 0x203400a8345004a 0xd1a012c031007e 0xe9c5af8aab01a6) (w 0x230447989b311fe 0x19b433786710cea 0x61c18a8919150e 0x225c263882504fa)))) (q (q (q (w 0xc401280410eb6 0x2442d8015101a 0xfc451800d007e 0xfc004885b0b66) (w 0x540358154802b 0x1452012c015024e 0x2018c5070012 0xdbc40a843703fe)) (q (w 0xf600f85c90012 0xf402e84370001 0xf4234880e807b 0xf601280150012) (w 0x2440a80090531 0x274201fc01f0b66 0x5401e803f0012 0x7fc426403d804a))) (q (q (w 0x5401284370012 0x1062d98000807f 0x9421b803f137a 0x174000403f802a) (w 0xfc4de88628003 0x9400a8003086e 0x1162d98000807f 0xfc2794049886e)) (q (w 0xec201fc0150012 0xa4426874b00ae 0x24510800d086e 0x2440a80030ade) (w 0x9401e803f0092 0x1415d4015802a 0xf600280dc804b 0xaa201fc00501d9))))) (q (q (q (q (w 0x140eb4049800a 0x16600282fe80ab 0xc0202fc005079d 0x140774063800a) (w 0x1be002810e80d7 0xf92038c005071d 0x1426b4075800a 0x1fe00282c480f7)) (q (w 0x1a5a042c00509b9 0x14047408d800a 0x2560028112811f 0x7da04ec0050245) (w 0x14032409f800a 0x28e00280d880cb 0x11fa052c00505e5 0x1401540b1800a))) (q (q (w 0x1f6002807c8057 0x12a01cc0050071 0x14056404b800a 0x6e002801a815b) (w 0x222045c0050115 0x140704089800a 0x2d600280ca8167 0xa42002c0050101)) (q (w 0x21e2040c0150012 0x20600a8081086e 0x217c00480150495 0x10cc00ac081002a) (w 0x2422582de8103 0x16b4004884d020e 0xc7a05cc081002a 0x42c340bd8012)))) (q (q (q (w 0x30e2d980bf878a 0x2e405e80090102 0x25c4354015802a 0x1e0048006812f) (w 0x2043fe85070ffd 0x3a00ac0150012 0x1bc2ca8081815e 0x216442e80a1170e)) (q (w 0x5403e80490012 0x284040806e8173 0x1f4024889f1146 0x171c2d68437002a) (w 0x2fa040c0b9002a 0x2e404080bf8b5a 0x22402140818012 0x22600a807d011e))) (q (q (w 0x242d4843710b5 0x251c079805e8173 0x75424c86b90616 0x16a442d8449109e) (w 0x1940a880b9109a 0x2442c80a10016 0x5400d80b300fa 0x2e04085b30102)) (q (w 0x10a032c099019d 0x2cc02480850146 0x2bc06040a3802a 0x2054050809300d6) (w 0x5403e800910b2 0x16cc040400b8016 0x1c4037400b8016 0x16a4160885d01e6)))))) (q (q (q (q (q (w 0xccc05980bb09fa 0x27c42980a30b8e 0x5405a80890e4e 0x2060058009109e) (w 0x3c057806f0c09 0x216c007c09914c2 0x1f402480090102 0x171c199800b0ade)) (q (w 0xb40684081802a 0x1c416a811f005b 0x16b4451806f015e 0x171c059807d0092) (w 0x204049c5b3002a 0x15bc03e8049001e 0x542e383330016 0xb5432480d0801f))) (q (q (w 0x12400480af00e2 0x20600a80b300fa 0x216c040806f0cb5 0x10d400a85c70012) (w 0x3c21a8093001e 0x19c06d80c4801f 0x2404780890c96 0x19e00a80af00fa)) (q (w 0x13f4033804d0e4d 0x2bc04085c110b6 0x2c05980bb00de 0x5404f88530036) (w 0x194030404d8012 0x54199800b0ade 0x186004804d10ba 0x134032ca1f10b5)))) (q (q (q (w 0x172405e404d8012 0x2fa026c061009a 0x16cc026800f0012 0xb408d400f809a) (w 0x124057807105aa 0x1bc1da402d8b8e 0x171c0028815005a 0x54059807d0012)) (q (w 0x16007800b0ade 0x3c004800d0845 0x1924015400b800a 0x1ac04380af018a) (w 0x2cc03e8009102a 0x3e2007c00f002a 0x3c00480050016 0x171c045806e800b))) (q (q (w 0x1484559400b802a 0xdc12c82630e06 0x1dbc02c806f090a 0x172c36c83c70cee) (w 0x124427800b0e4e 0x2442980050a02 0x232c2198015013e 0x2442e8859098e)) (q (w 0x2c5a2885a8017 0x217400a85c710b2 0xcd436c400b8012 0x172c00280150036) (w 0x2c007c4ff10b6 0x5404f800910a6 0x192005c437000a 0x2c015c5d90012))))) (q (q (q (q (w 0xb62d6800b886e 0x11c3ad846b0651 0x148402940378016 0x15408a82d6809b) (w 0xdc3bd8121009a 0x21e400a85c70092 0x10cc016889f1146 0x9f400d8910806f)) (q (w 0x5404f888f0aba 0x13fc58d404d800a 0x78453b855d000a 0x124026830b0bd2) (w 0x21e42a3877b0036 0x223c2ae800504fa 0xdc0168015013e 0x16cc005402d8866))) (q (q (w 0x1fc52a400b805a 0xb603881150192 0x5e2005c4370015 0x5400580170036) (w 0x83c005836a802f 0x2924004800b002e 0x259c0104037802e 0x1bbc375846d0c7e)) (q (w 0x17f4518884f0d72 0x21642538b3b15a2 0x2442a8853109a 0x5c005801b013e) (w 0xc6400a80370b82 0x8601b800b008a 0x9f44a18109012d 0x5400d83190042)))) (q (q (q (w 0x172400280170016 0x2c0034017806e 0xb640168062800f 0x27c024800900be) (w 0x8600a85c1000a 0x244268041000d 0x64197402d8016 0x6646084990786)) (q (w 0x2aec037812d08e9 0x16404a4037802a 0x64427819f006e 0x19dc47f826f04ea) (w 0x172c36c86cf0dae 0xb400d80470e96 0x14280885910aa 0x1dbc088809f10a6))) (q (q (w 0x287c00a8009002e 0x1c8c004806d0e4e 0x1d2a00cc02d09a6 0x215412f8047044a) (w 0x172c36b88ff1052 0x27c00488530a02 0xcfa01bc005002a 0xdc427862b04da)) (q (w 0x1b6433b8859078a 0x27c42985010b96 0xb4004800b10b6 0x1400c80150036) (w 0x2e01684d30056 0x126404281d5128d 0x47408b884f0086 0x8456885fd01e6))))))) (q (q (q (q (q (q (w 0x2164227876f1676 0x5c00d80490012 0x5400585c1005a 0x214a005c02d0a0e) (w 0x5404f8009001e 0x1c269800b000a 0x6c50d88cc800f 0x2ec0798515005a)) (q (w 0x47408b804300ea 0x5c3b7844f0042 0x5400380490012 0x287a003c02d0a0e) (w 0x2440a885b001a 0x341b6400b800e 0x2c00385ad104a 0x2054058884c8017))) (q (q (w 0x3e00380150012 0x2054411808d0769 0x205c21b800a802f 0x2440a8507000e) (w 0x342b14019800e 0x642cf800910b2 0x3a2010c0150016 0x213c006817d00ae)) (q (w 0x2442985150ede 0x640108029013e 0x2c52015c0150016 0x39c571889100ae) (w 0x27c004800d0a4a 0x6401080290072 0xac2d980150016 0x10d41df80128043)))) (q (q (q (w 0x2c00380090042 0x1834061800e800f 0x642e48009000e 0x1e00a80490016) (w 0x3e00584490041 0x4e0058031000d 0x3cc427823d0e95 0x3c08b8043010a)) (q (w 0x27403d85c10096 0x5400683c50092 0x2420c80190016 0xf142d980070026) (w 0x240038419001a 0x180408640078032 0x964052800f000e 0x1242e082d50192))) (q (q (w 0x27403d8005013e 0x1600a800b0032 0x2a8a003c5ab10b5 0x2e00280098b52) (w 0x10a007c0051535 0x92009c03d007e 0x1ba00ac03f015a 0x4541698019815e)) (q (w 0x140e6402180b2 0x2214192828c804b 0x111439a4029800a 0x174003802b803a) (w 0x16c4007802902aa 0xba016c00f0052 0x206c41285b10b5a 0x3c20c802d03fe))))) (q (q (q (q (w 0x2440374031800a 0xc400e888f00f2 0x1453c4031801e 0x740188734806f) (w 0x3c02e8155006e 0xc40d6889e8063 0xa42d8800f02aa 0x26f40174029801e)) (q (w 0x2092017c05d0832 0xba018c1010106 0x3c01480310b52 0xcc00289048053) (w 0x17842c7402f800a 0x1bc05382670b16 0x1e541ed82d300a2 0x6441280210ef6))) (q (q (w 0x10041c384168043 0x4403480350026 0x117c028806f014e 0x8423786a5097a) (w 0x5441281930932 0x10642c380190092 0x227c451880d001e 0x3c0168029005e)) (q (w 0x4c55185a90027 0x562218013800a 0xdbc40a81ff11bd 0x4c00085c9002a) (w 0x16a010c00f0832 0xf1442c87fd0b82 0x10640008021002a 0x92009c013001e)))) (q (q (q (w 0x552009c013002a 0x8600780158056 0x150a014c0050821 0x93c4c78237061e) (w 0x64c24c806f044a 0x1264023875b019a 0xae00e8897108a 0x209a016c029001e)) (q (w 0xb4017c825003a 0x4e009800f0042 0x4c1e280070d15 0x14007841900ba) (w 0x4e22180078016 0x145453081ff0ff9 0xdbc42c8ad10a56 0x942e484190002))) (q (q (w 0x5c00780070026 0x228a003c0070026 0x3c20c800d0ae6 0x5e013880c8027) (w 0x140048013000d 0x3c2003c007003e 0x7e0078155003a 0x64c0fe81bf0425)) (q (w 0xc54003800f0932 0x3c017801f0043 0x14007805d14f2 0x22142338886804f) (w 0x1a14540402d800a 0xf7c33686a5092a 0x1264475804f0076 0x1e5c05540318036)))))) (q (q (q (q (w 0xf6c037825b04ca 0x2e6c25f81b10e1e 0x2dc5cc86a5022a 0x225c3ad8031111e) (w 0x11c00c8059108a 0x7c0948029003a 0xb402480070932 0x9c00b802f0036)) (q (w 0xa200bc00f0832 0xbc00b80150056 0x3c02e8a79001e 0x110c005c00b000a) (w 0x205401088de802b 0x106400585c90002 0x4200bc015001e 0x1dc03780af0152))) (q (q (w 0x5c3fe8a3f0e06 0x20541e284990136 0x13dc2b780031442 0x1724000836f10a2) (w 0x3c20c80070016 0x1a52001c005002a 0x106c3fe801b009e 0x440a836f0006)) (q (w 0x1c00784990832 0x600a800b0b92 0x600080150049 0x1400484430026) (w 0x341e240038886 0xc000800f0832 0x60028003039a 0x8c43c841900e5)))) (q (w 0x21bc2d88001001e 0x10f4000c0050002 0x2001c0051506 0x30892) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2692073 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,(R u121 Z2100 121),Z3309⟩,⟨⟨Z262,Z4143,Z262,Z262⟩,Z1202,Z2368,Z3649⟩,⟨Z522,(R u94 Z1544 94),Z2656,Z3905⟩,⟨Z786,(R u108 (R u100 Z1852 100) 108),Z2887,Z3982⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨Z379,Z4163,Z379,Z379⟩,Z1228,(R u63 Z2394 63),Z3746⟩,⟨Z557,Z1580,(R u100 Z2685 100),Z3925⟩,⟨Z811,(R u101 Z1895 101),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4095,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1106 85),(R u108 Z2262 108),Z3454⟩,⟨Z463,(R (R Z1362 u25 25) u28 28),(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨(R u108 Z606 108),Z1641,Z2753,Z3944⟩,⟨(R u85 (R u65 Z873 65) 85),Z1957,(R u121 Z3029 121),Z4019⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u85 Z1167 85),Z2330,Z3570⟩,⟨Z498,(R u94 (R u85 Z1481 85) 94),(R (R Z2616 u49 49) u59 59),Z3875⟩,⟨Z747,Z1757,Z2829,Z3962⟩,⟨Z936,Z2031,(R u94 Z3199 94),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),Z2112,Z3317⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1216,Z2374,Z3666⟩,⟨Z533,(R u94 Z1550 94),Z2665,Z3911⟩,⟨Z791,(R u108 (R u100 Z1862 100) 108),Z2907,Z3986⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),Z2222,Z3395⟩,⟨Z403,(R u121 Z1265 121),Z2412,Z3760⟩,⟨Z565,Z1587,(R u100 Z2689 100),Z3930⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2947 57) 58),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 (R u85 Z1110 85) 94),(R u108 (R u100 Z2266 100) 108),Z3509⟩,⟨Z472,(R (R Z1366 u28 28) u59 59),Z2574,Z3830⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),Z2790,Z3948⟩,⟨Z897,(R u37 Z1962 37),Z3052,Z4024⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4129,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1171 85),Z2341,Z3579⟩,⟨Z503,(R u94 Z1529 94),Z2641,Z3882⟩,⟨Z772,Z1782,Z2851,Z3966⟩,⟨Z967,(R u100 Z2044 100),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R u108 Z2154 108),Z3322⟩,⟨⟨Z331,Z4152,Z331,Z331⟩,Z1220,Z2382,Z3707⟩,⟨Z544,Z1558,Z2677,Z3916⟩,⟨Z795,(R u37 Z1875 37),Z2911,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4085,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u108 Z2253 108),Z3420⟩,⟨(R u1 Z408 1),Z1288,(R Z2429 u127 127),Z3764⟩,⟨Z576,(R Z1603 u127 127),(R u100 Z2693 100),Z3935⟩,⟨Z826,(R u37 Z1914 37),(R u58 (R u57 Z2951 57) 58),Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),Z2276,Z3521⟩,⟨Z477,Z1387,(R Z2591 u122 122),Z3860⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),Z2796,Z3953⟩,⟨Z923,(R u101 Z1995 101),(R u121 Z3137 121),Z4028⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4134,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1190,Z2345,Z3616⟩,⟨Z507,(R u94 Z1536 94),Z2645,Z3895⟩,⟨Z776,(R u100 Z1798 100),Z2865,Z3971⟩,⟨Z971,(R u100 Z2050 100),Z3301,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),Z2170,Z3328⟩,⟨⟨Z346,Z4157,Z346,Z346⟩,Z1224,(R u63 Z2388 63),Z3719⟩,⟨Z551,(R u63 Z1563 63),(R u100 Z2681 100),Z3921⟩,⟨Z806,(R u101 Z1890 101),(R u121 Z2938 121),Z3996⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u108 (R u100 Z2258 100) 108),Z3434⟩,⟨Z455,(R u94 Z1331 94),(R (R Z2456 u44 44) u64 64),Z3816⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 (R u85 Z2736 85) 101),Z3940⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u58 (R u57 Z2955 57) 58),Z4013⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R u85 Z1156 85),(R u101 Z2313 101),Z3564⟩,⟨Z491,(R Z1391 u92 92),Z2600,Z3864⟩,⟨(R u94 Z714 94),(R u100 Z1752 100),Z2804,Z3957⟩,⟨Z929,Z2009,Z3158,Z4032⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4138,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1197,Z2361,Z3620⟩,⟨Z518,(R u94 Z1540 94),Z2649,Z3899⟩,⟨Z781,Z1811,Z2878,Z3977⟩,⟨Z981,(R u100 Z2056 100),Z3305,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4057,(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u121 Z2102 121),(R Z3313 u127 127)⟩,⟨⟨Z284,Z4144,Z284,Z284⟩,Z1213,Z2369,Z3651⟩,⟨Z528,(R u94 Z1545 94),Z2658,Z3907⟩,⟨Z787,(R u108 (R u100 Z1853 100) 108),Z2900,Z3983⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4075,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨Z400,Z4165,Z400,Z400⟩,Z1229,Z2395,Z3756⟩,⟨Z558,Z1582,Z2686,Z3926⟩,⟨Z812,(R u101 Z1896 101),(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u94 (R u85 Z1107 85) 94),(R u108 (R u100 Z2263 100) 108),Z3458⟩,⟨Z466,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2516 121),Z3826⟩,⟨(R Z612 u92 92),(R Z1657 u92 92),Z2764,Z3945⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,(R u121 Z3039 121),Z4020⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4126,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1168 85),Z2332,Z3572⟩,⟨Z499,(R u94 (R u85 Z1482 85) 94),(R (R Z2618 u49 49) u59 59),Z3878⟩,⟨Z749,Z1758,Z2838,Z3963⟩,⟨Z945,(R Z2033 u36 36),(R u94 Z3200 94),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4061,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),Z2117,Z3318⟩,⟨⟨(R Z297 u69 69),Z4149,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1217,Z2375,Z3668⟩,⟨Z539,Z1553,Z2674,Z3913⟩,⟨Z792,(R u108 (R u100 Z1864 100) 108),Z2908,Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),(R u108 Z2250 108),Z3399⟩,⟨Z404,(R u121 Z1271 121),Z2417,Z3761⟩,⟨Z566,Z1591,(R u100 Z2690 100),Z3931⟩,⟨Z819,(R u37 Z1906 37),(R u58 (R u57 Z2948 57) 58),Z4005⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u85 Z1111 85) 94),(R u108 (R u100 Z2267 100) 108),Z3510⟩,⟨Z473,(R (R Z1367 u25 25) u59 59),Z2586,Z3832⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),Z2791,Z3950⟩,⟨Z920,(R u37 Z1970 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,Z1180,Z2342,Z3613⟩,⟨Z504,(R u94 Z1530 94),Z2642,Z3883⟩,⟨Z773,Z1785,(R Z2856 u127 127),Z3967⟩,⟨Z968,Z2046,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u108 Z2156 108),Z3323⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,Z1221,Z2383,Z3708⟩,⟨Z546,Z1559,Z2678,Z3918⟩,⟨Z796,(R u37 Z1879 37),(R u121 Z2935 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R u108 (R u100 Z2254 100) 108),Z3424⟩,⟨(R u65 Z434 65),(R (R (R Z1309 u25 25) u28 28) u30 30),(R Z2431 u127 127),Z3784⟩,⟨(R Z587 u44 44),Z1606,Z2700,Z3936⟩,⟨Z828,(R u101 Z1934 101),(R u58 (R u57 Z2952 57) 58),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u37 Z2278 37),Z3524⟩,⟨Z480,(R Z1388 u92 92),(R Z2592 u122 122),Z3861⟩,⟨Z689,Z1712,Z2797,Z3954⟩,⟨Z924,(R u101 Z1996 101),(R u121 Z3138 121),Z4029⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,Z1191,Z2354,Z3617⟩,⟨Z512,(R u94 Z1537 94),Z2646,Z3896⟩,⟨Z777,(R u100 Z1799 100),Z2866,Z3972⟩,⟨Z972,Z2052,Z3302,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),Z2188,Z3331⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1225,Z2389,Z3722⟩,⟨Z554,(R u63 Z1566 63),Z2682,Z3922⟩,⟨Z808,(R u101 Z1891 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,Z1076,(R u108 Z2259 108),Z3436⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),(R Z2457 u44 44),Z3821⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1630 u30 30) u64 64),(R u101 (R u85 Z2742 85) 101),Z3941⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),(R u58 (R u57 Z2956 57) 58),Z4014⟩⟩,⟨⟨⟨Z149,Z4121,Z149,Z149⟩,(R u85 Z1157 85),(R u101 Z2317 101),Z3566⟩,⟨Z492,(R Z1392 u92 92),Z2601,Z3866⟩,⟨(R u94 Z717 94),(R u100 Z1753 100),Z2806,Z3958⟩,⟨Z930,Z2011,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨Z188,Z4139,Z188,Z188⟩,Z1199,Z2362,Z3632⟩,⟨Z519,(R u94 Z1541 94),Z2651,Z3901⟩,⟨Z783,Z1817,(R Z2881 u64 64),Z3978⟩,⟨Z982,Z2057,Z3306,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4058,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u121 Z2106 121),(R Z3314 u127 127)⟩,⟨⟨Z287,Z4145,Z287,Z287⟩,Z1214,Z2372,Z3661⟩,⟨Z531,(R u94 Z1546 94),Z2660,Z3908⟩,⟨Z789,(R u108 (R u100 Z1855 100) 108),Z2901,Z3984⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2196 u41 41) u59 59),Z3351⟩,⟨Z401,Z1230,(R u63 Z2399 63),Z3758⟩,⟨Z560,Z1584,(R u100 Z2687 100),Z3927⟩,⟨Z813,(R u101 Z1898 101),(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u108 (R u100 Z2264 100) 108),Z3467⟩,⟨Z470,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2537,Z3828⟩,⟨Z645,Z1659,Z2766,Z3946⟩,⟨Z883,(R u37 Z1959 37),(R u121 Z3040 121),Z4021⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4127,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1169 85),Z2333,Z3575⟩,⟨Z501,(R u85 Z1487 85),Z2630,Z3880⟩,⟨Z766,Z1763,Z2839,Z3964⟩,⟨Z946,(R Z2034 u36 36),(R Z3205 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),(R (R Z2139 u41 41) u44 44),Z3319⟩,⟨⟨(R Z298 u69 69),Z4150,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2377,Z3670⟩,⟨Z541,Z1554,Z2675,Z3914⟩,⟨Z793,(R u100 Z1867 100),Z2909,Z3988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u108 (R u100 Z2251 100) 108),Z3412⟩,⟨Z405,(R u121 Z1274 121),Z2421,Z3762⟩,⟨Z567,Z1596,Z2691,Z3932⟩,⟨Z820,(R u37 Z1907 37),(R u58 (R u57 Z2949 57) 58),Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u108 Z2268 108),Z3512⟩,⟨Z474,Z1384,(R Z2588 u122 122),Z3854⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1698 65) 101),Z2792,Z3951⟩,⟨Z921,(R u101 Z1986 101),(R u108 Z3095 108),Z4026⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4131,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1182,Z2343,Z3614⟩,⟨Z505,(R u94 Z1532 94),Z2643,Z3885⟩,⟨Z774,(R Z1788 u36 36),(R Z2858 u127 127),Z3968⟩,⟨Z969,Z2047,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u108 Z2158 108),Z3325⟩,⟨⟨Z335,Z4155,Z335,Z335⟩,Z1222,(R u63 Z2385 63),Z3716⟩,⟨Z548,(R u63 Z1560 63),(R u100 Z2679 100),Z3919⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),(R u108 Z2255 108),Z3432⟩,⟨(R u65 Z443 65),(R u94 Z1319 94),(R Z2433 u127 127),Z3787⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1627 u28 28) u30 30),(R u37 (R u21 Z2710 21) 37),Z3937⟩,⟨Z829,(R u101 Z1935 101),(R u58 (R u57 Z2953 57) 58),Z4011⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u37 Z2285 37),Z3525⟩,⟨Z484,(R Z1389 u92 92),(R Z2593 u122 122),Z3862⟩,⟨(R Z697 u30 30),(R Z1735 u36 36),Z2802,Z3955⟩,⟨Z925,(R u101 Z1998 101),(R u121 Z3150 121),Z4030⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4136,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1193,Z2358,Z3618⟩,⟨Z515,(R u94 Z1538 94),Z2647,Z3897⟩,⟨Z778,(R u100 Z1801 100),Z2869,Z3973⟩,⟨Z979,(R u100 Z2054 100),Z3303,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3333⟩,⟨⟨Z363,Z4159,Z363,Z363⟩,Z1226,(R u63 Z2390 63),Z3724⟩,⟨Z555,(R u63 Z1569 63),(R u100 Z2683 100),Z3923⟩,⟨Z809,(R u101 Z1892 101),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u108 (R u100 Z2260 100) 108),Z3437⟩,⟨Z460,Z1341,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨(R u108 Z595 108),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1940 101),(R u121 Z3027 121),Z4017⟩⟩,⟨⟨⟨Z152,Z4122,Z152,Z152⟩,(R u85 Z1159 85),Z2325,Z3568⟩,⟨Z495,Z1393,Z2613,Z3868⟩,⟨Z719,(R u100 Z1754 100),(R u63 Z2811 63),Z3959⟩,⟨Z932,Z2019,(R u94 Z3188 94),Z4035⟩⟩,⟨⟨⟨Z258,Z4141,Z258,Z258⟩,Z1200,Z2365,Z3635⟩,⟨Z520,(R u94 Z1542 94),Z2652,Z3902⟩,⟨Z784,(R u100 Z1845 100),(R Z2884 u64 64),Z3979⟩,⟨Z983,(R u121 Z2093 121),Z3307,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R u1 Z15 1),(R u1 Z15 1)⟩,Z996,(R u121 Z2109 121),(R Z3315 u127 127)⟩,⟨⟨Z288,Z4146,Z288,Z288⟩,Z1215,Z2373,Z3665⟩,⟨Z532,(R u94 Z1547 94),Z2662,Z3909⟩,⟨Z790,(R u108 (R u100 Z1859 100) 108),Z2906,Z3985⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4077,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1060 85),(R u108 Z2201 108),Z3390⟩,⟨Z402,Z1232,(R u63 Z2401 63),Z3759⟩,⟨Z562,Z1585,Z2688,Z3929⟩,⟨Z817,(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4098,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u108 Z2265 108),Z3505⟩,⟨Z471,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2541,Z3829⟩,⟨Z647,(R u37 (R u1 Z1666 1) 37),Z2778,Z3947⟩,⟨Z894,(R u37 Z1961 37),(R u121 Z3041 121),Z4023⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,(R u85 Z1170 85),Z2340,Z3578⟩,⟨Z502,(R u94 Z1527 94),Z2636,Z3881⟩,⟨Z771,Z1765,Z2842,Z3965⟩,⟨Z962,(R u100 Z2043 100),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),(R u108 Z2147 108),Z3321⟩,⟨⟨(R Z323 u5 5),Z4151,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,Z2379,Z3689⟩,⟨Z543,(R u63 Z1557 63),(R u100 Z2676 100),Z3915⟩,⟨Z794,(R u37 Z1873 37),Z2910,Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u108 Z2252 108),Z3417⟩,⟨Z406,(R u121 Z1277 121),Z2426,Z3763⟩,⟨Z570,(R Z1601 u127 127),(R u100 Z2692 100),Z3933⟩,⟨Z825,(R u37 Z1908 37),(R u58 (R u57 Z2950 57) 58),Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u108 (R u100 Z2269 100) 108),Z3515⟩,⟨Z475,Z1386,(R Z2589 u122 122),Z3858⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1703 65) 101),Z2794,Z3952⟩,⟨Z922,(R u101 Z1987 101),(R (R Z3100 u92 92) u122 122),Z4027⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,Z1187,Z2344,Z3615⟩,⟨Z506,(R u94 Z1533 94),Z2644,Z3886⟩,⟨Z775,(R u100 Z1797 100),Z2859,Z3970⟩,⟨Z970,(R u100 Z2049 100),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R Z2168 u122 122),Z3327⟩,⟨⟨Z344,Z4156,Z344,Z344⟩,Z1223,Z2387,Z3718⟩,⟨Z550,(R u63 Z1562 63),Z2680,Z3920⟩,⟨Z805,(R u101 Z1889 101),(R u121 Z2937 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u108 (R u100 Z2257 100) 108),Z3433⟩,⟨(R u65 Z447 65),(R u94 Z1320 94),Z2435,Z3792⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 (R u21 Z2716 21) 37),Z3938⟩,⟨Z830,(R u101 Z1936 101),(R u58 (R u57 Z2954 57) 58),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u101 Z2311 101),Z3563⟩,⟨Z488,(R Z1390 u92 92),Z2594,Z3863⟩,⟨(R u94 Z707 94),(R u100 Z1750 100),Z2803,Z3956⟩,⟨Z927,(R u101 Z2000 101),(R Z3155 u127 127),Z4031⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4137,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1196,Z2359,Z3619⟩,⟨Z516,(R u94 Z1539 94),Z2648,Z3898⟩,⟨Z780,Z1810,Z2875,Z3976⟩,⟨Z980,(R u100 Z2055 100),Z3304,Z4050⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,(R Z1041 u92 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨Z378,Z4162,Z378,Z378⟩,Z1227,(R u63 Z2392 63),Z3742⟩,⟨Z556,(R u63 Z1572 63),Z2684,Z3924⟩,⟨Z810,(R u101 Z1894 101),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 (R u85 Z1104 85) 94),(R u108 Z2261 108),Z3439⟩,⟨Z462,Z1358,(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨(R u108 Z600 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),(R u121 Z3028 121),Z4018⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,(R u85 Z1166 85),Z2329,Z3569⟩,⟨Z497,(R u94 (R u85 Z1475 85) 94),(R (R Z2615 u49 49) u59 59),Z3874⟩,⟨Z724,Z1755,(R u63 Z2814 63),Z3961⟩,⟨Z934,Z2025,Z3198,Z4036⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,Z1201,Z2367,Z3645⟩,⟨Z521,(R u94 Z1543 94),Z2654,Z3903⟩,⟨Z785,(R u108 (R u100 Z1846 100) 108),(R Z2885 u64 64),Z3981⟩,⟨Z984,(R u121 Z2096 121),Z3308,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
