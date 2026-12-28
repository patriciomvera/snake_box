import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2752312 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 131407277777063) (lf 10201423896)) (node (lf 113810124972175) (lf 1515577) (lf 9445818464107210014928) (lf 126455112319016)) (node (lf 101715631349911) (lf 565315) (lf 3449251) (lf 17046683748)) (node (lf 55528357437477) (lf 53331750395977) (lf 3318163) (lf 55528357437477))) (node (node (lf 10000343173) (lf 7583703087) (lf 62129454227529) (lf 15771861020)) (node (lf 14161240211) (lf 12416622761) (lf 1040471) (lf 12214362166)) (node (lf 120407060603027) (lf 47833655336967) (lf 3293467) (lf 120407060603027)) (node (lf 96218610196615) (lf 2785300) (lf 3342703) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 1941739) (lf 139648580960286)) (node (lf 99516339626117) (lf 499757) (lf 17114816731) (lf 1597536)) (node (lf 7010483411371519295630) (lf 8560262142083443769480) (lf 3522869) (lf 7010483411371519295630)) (node (lf 89464347826474012186542088) (lf 9224371956933029675162) (lf 3539325) (lf 89464347826474012186542088))) (node (node (lf 92918464454789) (lf 9002839869819446395028) (lf 132507192058031) (lf 1335396)) (node (lf 87421443301511) (lf 8523341855) (lf 1153061709118423230) (lf 786518)) (node (lf 2214797329) (lf 7315497029) (lf 3539273) (lf 2214797329)) (node (lf 1532077) (lf 139652943790286) (lf 15771762704) (lf 1532077)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 131407143297191) (lf 86871887822876)) (node (lf 97317584773263) (lf 31339772715033) (lf 9445818464106941382832) (lf 100067638165556)) (node (lf 119309428072601) (lf 1728707) (lf 3358983) (lf 139653412798566)) (node (lf 88255274414894044026257412) (lf 53331750363153) (lf 3440993) (lf 88255274414894044026257412))) (node (node (lf 11074183301) (lf 7583703081) (lf 16175145191) (lf 10940039198)) (node (lf 3556941843) (lf 12685107355) (lf 712759) (lf 12214599734)) (node (lf 10478020867438799962132) (lf 1035941177349128326) (lf 3309861) (lf 10478020867438799962132)) (node (lf 127004935774343) (lf 1540282755446259734) (lf 3506545) (lf 127004935774343))) (node (node (lf 40134925950983) (lf 12550824083) (lf 1941613) (lf 12080930868)) (node (lf 17044108140563) (lf 103915996946589) (lf 3113068) (lf 15436636262)) (node (lf 8191210140627843072142) (lf 1679555) (lf 3408193) (lf 8191210140627843072142)) (node (lf 101716705222823) (lf 69825498701915) (lf 86871082516496) (lf 101716705222823))) (node (node (lf 110512261111941) (lf 34638307581975) (lf 9372026984762365821102) (lf 1925155)) (node (lf 100615985488007) (lf 105015642808479) (lf 17249059056) (lf 1925206)) (node (lf 88521357631641) (lf 6376005711) (lf 3293515) (lf 88521357631641)) (node (lf 1925295) (lf 193520556818512) (lf 10200834072) (lf 1925295)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 1071984270166769830) (lf 98966515908636)) (node (lf 7674566190327676371080) (lf 3825541145) (lf 2007219) (lf 12080300084)) (node (lf 7969822190145161576596) (lf 4899512325) (lf 3326221) (lf 139654083887216)) (node (lf 99517413499013) (lf 132505178595473) (lf 3539297) (lf 99517413499013))) (node (node (lf 79187223900077411688054791) (lf 132503030849681) (lf 15638257833) (lf 13087522846)) (node (lf 3557007381) (lf 12550824091) (lf 17248887001) (lf 15772074038)) (node (lf 8117288054694580748428) (lf 12101532526851584983048) (lf 3506473) (lf 8117288054694580748428)) (node (lf 8486285992611741450374) (lf 190221820583962) (lf 3187075) (lf 8486285992611741450374))) (node (node (lf 40134926016521) (lf 1387141674337476644) (lf 7315693645) (lf 1597475)) (node (lf 30238650343447) (lf 4228341815) (lf 2089087) (lf 17047249022)) (node (lf 2214846489) (lf 1925327) (lf 3522881) (lf 2214846489)) (node (lf 8560118005452542083208) (lf 53332690001951) (lf 98965710602256) (lf 8560118005452542083208))) (node (node (lf 110512261243017) (lf 101717107859607) (lf 13577312605488510992464) (lf 17046986878)) (node (lf 13745439023113) (lf 1144019321196232862) (lf 3227907) (lf 15435874400)) (node (lf 1335331) (lf 14966972615) (lf 3424597) (lf 1335331)) (node (lf 7315267629) (lf 1053968771877191842) (lf 100065759117336) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 57731273498665) (lf 10469687324)) (node (lf 10134659219) (lf 101717107875993) (lf 1859763) (lf 12080472116)) (node (lf 10404224882845128286226) (lf 112163408068740) (lf 3424537) (lf 10404224882845128286226)) (node (lf 30239724216359) (lf 1080978823360118928) (lf 3506533) (lf 30239724216359))) (node (node (lf 11208351879) (lf 132503030800529) (lf 132506789159081) (lf 10604019742)) (node (lf 99516339626131) (lf 499771) (lf 140753864818872) (lf 13423370312)) (node (lf 105014166282395) (lf 119310502125705) (lf 3326251) (lf 105014166282395)) (node (lf 57727649128457) (lf 16846151899) (lf 3416479) (lf 57727649128457))) (node (node (lf 92919001325703) (lf 103915996881045) (lf 1957999) (lf 1335382)) (node (lf 47832447000599) (lf 4228309023) (lf 141304358887615) (lf 126457259802696)) (node (lf 2214830105) (lf 1679437) (lf 3408201) (lf 2214830105)) (node (lf 483373) (lf 69825364418591) (lf 9664380944) (lf 483373))) (node (node (lf 95118293082253) (lf 855785096552530086) (lf 13577312604388730732592) (lf 109962437656616)) (node (lf 10330428900450345582600) (lf 1441185969646010400) (lf 3318163) (lf 15435874404)) (node (lf 1368227) (lf 8781650092566125265038) (lf 3359063) (lf 1368227)) (node (lf 11879686285) (lf 1603340847951945764) (lf 10201251864) (lf 11879686285))))) (node (node (node (node (lf 286725) (lf 4228243495) (lf 128108608413863) (lf 15771828248)) (node (lf 927837190414786694) (lf 3825655861) (lf 9445818464107210014896) (lf 15771959336)) (node (lf 119307817394327) (lf 581699) (lf 3482023) (lf 15435915366)) (node (lf 55528894308389) (lf 62128917192781) (lf 3342687) (lf 55528894308389))) (node (node (lf 11074084997) (lf 3288703017) (lf 62129454227497) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 12416622745) (lf 1040439) (lf 13087719478)) (node (lf 981886983818403986) (lf 127007486189767) (lf 3440925) (lf 981886983818403986)) (node (lf 127005338443943) (lf 22817570836) (lf 3408241) (lf 127005338443943))) (node (node (lf 1122313) (lf 12148170899) (lf 1958123) (lf 11274616867)) (node (lf 702645114753925252) (lf 499741) (lf 17114816699) (lf 819267)) (node (lf 8191075032088930599054) (lf 8560262142083443753096) (lf 3359031) (lf 8191075032088930599054)) (node (lf 89464347826477860678582280) (lf 14832845004) (lf 3383707) (lf 89464347826477860678582280))) (node (node (lf 110510650499205) (lf 9002857884217955877012) (lf 140203773452463) (lf 15435874339)) (node (lf 100615985504407) (lf 105015911309471) (lf 1153061708313116862) (lf 819286)) (node (lf 53328528744465) (lf 14027432133) (lf 3162443) (lf 53328528744465)) (node (lf 1925293) (lf 122610177917086) (lf 131951059927056) (lf 1925293)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 1071984270166999238) (lf 10469269532)) (node (lf 97316510998665) (lf 3825639465) (lf 2056437) (lf 12080144436)) (node (lf 119309428007049) (lf 1859779) (lf 3383707) (lf 16108052592)) (node (lf 99517413531813) (lf 62128917192721) (lf 3473761) (lf 99517413531813))) (node (node (lf 13221666949) (lf 7583703057) (lf 132506789404873) (lf 92369580261406)) (node (lf 1946361877) (lf 16845873339) (lf 17248985305) (lf 12214632502)) (node (lf 10478020867438799912972) (lf 1646665) (lf 3408169) (lf 10478020867438799912972)) (node (lf 127005875364007) (lf 14564270233) (lf 3539313) (lf 127005875364007))) (node (node (lf 22541666164741) (lf 6863008549520194945170) (lf 7584194661) (lf 12214255651)) (node (lf 30238247673875) (lf 103916332548268) (lf 25502253116) (lf 16107044931)) (node (lf 8191210140077751713934) (lf 1794253) (lf 3440961) (lf 8191210140077751713934)) (node (lf 128104447402121) (lf 53332690034719) (lf 9663963152) (lf 128104447402121))) (node (node (lf 92919001391241) (lf 11437260579666835849238) (lf 9372022478413690945710) (lf 16107044899)) (node (lf 711652314142883974) (lf 140200551833775) (lf 3162371) (lf 16107044950)) (node (lf 88521357631633) (lf 14027448519) (lf 3342667) (lf 88521357631633)) (node (lf 1532067) (lf 193520556818464) (lf 10939990040) (lf 1532067)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 1908841) (lf 100066027552796)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 2056419) (lf 12080382004)) (node (lf 7969822186296669536392) (lf 6778626117) (lf 3277079) (lf 7969822186296669536392)) (node (lf 774711505958748292) (lf 132505178579145) (lf 3391845) (lf 774711505958748292))) (node (node (lf 10134560903) (lf 97318390276241) (lf 128108608430249) (lf 109961766567966)) (node (lf 3556941829) (lf 16845856923) (lf 17248886969) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 12101532530700077023240) (lf 3522857) (lf 8117414157133615939732)) (node (lf 8486322024707295297670) (lf 14967087323) (lf 3219847) (lf 8486322024707295297670))) (node (node (lf 40134926082057) (lf 1387141674337476628) (lf 7315693613) (lf 13422362659)) (node (lf 47830836387863) (lf 4228341791) (lf 141304358985967) (lf 13422477384)) (node (lf 53328528793625) (lf 1794243) (lf 3547567) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 69825498701903) (lf 100065222246416) (lf 8560118009301034123400))) (node (node (lf 1155085) (lf 105015642841255) (lf 13577312605488510992432) (lf 98967321215016)) (node (lf 10330320810210796666888) (lf 3825606689) (lf 3252619) (lf 1925216)) (node (lf 303139) (lf 16040714439) (lf 3473749) (lf 303139)) (node (lf 3020201997) (lf 59930430971973) (lf 10201096216) (lf 3020201997)))) (node (node (node (lf 2483134469) (lf 8781505959783715618958) (lf 62129454243913) (lf 10469769244)) (node (lf 14161191059) (lf 12416639145) (lf 1126034062429536434) (lf 15772057652)) (node (lf 87421711769747) (lf 1630279) (lf 3473689) (lf 87421711769747)) (node (lf 25841275035655) (lf 14698569875) (lf 3539301) (lf 25841275035655))) (node (node (lf 11208417415) (lf 1080961229026328744) (lf 15638012073) (lf 126454441230366)) (node (lf 86321931657349) (lf 4094124085) (lf 140753864687800) (lf 704579)) (node (lf 105014166282391) (lf 8560262142083443769540) (lf 3391797) (lf 105014166282391)) (node (lf 89462576903014139050622984) (lf 14967070875) (lf 3441021) (lf 89462576903014139050622984))) (node (node (lf 110511187370119) (lf 6936804533563976614036) (lf 110621361574202983892762670) (lf 786467)) (node (lf 84023517546408279781031942) (lf 8523341879) (lf 141304358756543) (lf 15772221512)) (node (lf 53328528777241) (lf 5436448837) (lf 3424585) (lf 53328528777241)) (node (lf 10994736881380318609442) (lf 105785658223678075989245982) (lf 9664462864) (lf 10994736881380318609442))) (node (node (lf 112710479126669) (lf 855785096552530070) (lf 141303419363537) (lf 11274993704)) (node (lf 88520954929301) (lf 1441185969645944864) (lf 3326211) (lf 876644)) (node (lf 1466531) (lf 1712209) (lf 3408215) (lf 1466531)) (node (lf 15906250925) (lf 1603338648727093284) (lf 10201333784) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243471) (lf 131407143526599) (lf 131951596797976)) (node (lf 927837191354310790) (lf 3825655849) (lf 8892402629997261095088) (lf 131952670539816)) (node (lf 119307280507017) (lf 1614019) (lf 3514795) (lf 15772467302)) (node (lf 55528088969221) (lf 53331750395921) (lf 3375457) (lf 55528088969221))) (node (node (lf 13221568645) (lf 7583703085) (lf 57731139051561) (lf 139648446742556)) (node (lf 1220629) (lf 12416524441) (lf 843863) (lf 109963377180726)) (node (lf 981886983952621714) (lf 127007083520135) (lf 3522845) (lf 981886983952621714)) (node (lf 100616656707719) (lf 22817570836) (lf 3457393) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 12550856883) (lf 1925347) (lf 11275624488)) (node (lf 810731505810817156) (lf 4094074909) (lf 16846119099) (lf 1597540)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 3350935) (lf 8191210140627843104918)) (node (lf 89464347826477860678565896) (lf 1826911) (lf 83572547584016) (lf 89464347826477860678565896))) (node (node (lf 92919001325701) (lf 9002857885867424645268) (lf 140203773255855) (lf 15436374118)) (node (lf 100615582834823) (lf 140200551866551) (lf 1148555359906676926) (lf 15435874390)) (node (lf 6509830169) (lf 15906513101) (lf 3195211) (lf 6509830169)) (node (lf 1433763) (lf 139652943691934) (lf 85772107743256) (lf 1433763)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 1071984270166999206) (lf 10940022812)) (node (lf 114910844559501) (lf 3825639449) (lf 2007267) (lf 13087703092)) (node (lf 6789122479188201341064) (lf 1613893) (lf 3408135) (lf 17046683755)) (node (lf 95119098552453) (lf 101553901283135817486237712) (lf 3490145) (lf 95119098552453))) (node (node (lf 13221798021) (lf 97318524493969) (lf 132506789404841) (lf 98966650126366)) (node (lf 1677893637) (lf 12819325107) (lf 17248985273) (lf 126456051843126)) (node (lf 121508719730829) (lf 44535120453641) (lf 3424553) (lf 121508719730829)) (node (lf 127005875298439) (lf 14564262040) (lf 3252619) (lf 127005875298439))) (node (node (lf 40133852209157) (lf 1482805) (lf 7584194637) (lf 12215148598)) (node (lf 47830433718291) (lf 103916332482716) (lf 3113020) (lf 16107724912)) (node (lf 1318945) (lf 1695939) (lf 3473729) (lf 1318945)) (node (lf 6789194545579406164104) (lf 53332690001999) (lf 10939924496) (lf 6789194545579406164104))) (node (node (lf 110511187435657) (lf 105015777091751) (lf 1974385) (lf 16107462768)) (node (lf 819738705199775878) (lf 140200551833759) (lf 3187075) (lf 17046683734)) (node (lf 88521357598865) (lf 14966989007) (lf 3178833) (lf 88521357598865)) (node (lf 1053944579064430754) (lf 1585320401457250336) (lf 92369177608216) (lf 1053944579064430754)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 62129454243941) (lf 13087506460)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 2056403) (lf 12080414772)) (node (lf 7969822190145161576584) (lf 6778560517) (lf 3375385) (lf 7969822190145161576584)) (node (lf 810742502000967812) (lf 114912724066449) (lf 3424613) (lf 810742502000967812))) (node (node (lf 11208302727) (lf 132503030833321) (lf 16175145161) (lf 10603905054)) (node (lf 86321931657363) (lf 9224227824150620029082) (lf 17248755897) (lf 139650191573046)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 3244331) (lf 8117414157133615890572)) (node (lf 1384489) (lf 14832853147) (lf 3375485) (lf 1384489))) (node (node (lf 84122371432583) (lf 1387141674136010772) (lf 132507057627309) (lf 13423108168)) (node (lf 30238247673863) (lf 8523341883) (lf 141304358985951) (lf 13422559304)) (node (lf 2214846481) (lf 1925339) (lf 3178821) (lf 2214846481)) (node (lf 8560118009301034107016) (lf 53332689936415) (lf 13087408144) (lf 8560118009301034107016))) (node (node (lf 9887797121270329483268) (lf 100617327796375) (lf 13577312605488510795824) (lf 100066832859176)) (node (lf 10330428900450345598996) (lf 11806195463340117327904) (lf 3260675) (lf 16107044960)) (node (lf 319523) (lf 13893165199) (lf 3490133) (lf 319523)) (node (lf 11879686309) (lf 59930162274341) (lf 13087473688) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 62129454243881) (lf 10469802012)) (node (lf 10403111059) (lf 12416639129) (lf 2007221) (lf 131953475846196)) (node (lf 102815008792731) (lf 56630151028807) (lf 3490073) (lf 102815008792731)) (node (lf 56628540153895) (lf 119860928987282) (lf 3211631) (lf 56628540153895))) (node (node (lf 13355901063) (lf 1080961229026328720) (lf 893035) (lf 15771877406)) (node (lf 99516339658901) (lf 4094074909) (lf 134155989614776) (lf 1597526)) (node (lf 122606218076303) (lf 8560226109437932765320) (lf 3424565) (lf 122606218076303)) (node (lf 89464347826477860678582308) (lf 14698569883) (lf 3473789) (lf 89464347826477860678582308))) (node (node (lf 110512261111943) (lf 9002857885867424759972) (lf 140203907735783) (lf 1335392)) (node (lf 87421443301523) (lf 4228243487) (lf 1153061709118554334) (lf 131954818023496)) (node (lf 2214830097) (lf 7315529805) (lf 3457353) (lf 2214830097)) (node (lf 1433773) (lf 140202699612319) (lf 9664495632) (lf 1433773))) (node (node (lf 87420906365063) (lf 828762948696850582) (lf 141303419363505) (lf 11275075624)) (node (lf 84122774184073) (lf 1441185969377509408) (lf 3350935) (lf 1925220)) (node (lf 1859747) (lf 53331750412361) (lf 3359067) (lf 1859747)) (node (lf 12684992677) (lf 13134568226422339960868) (lf 10201366552) (lf 12684992677))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 127008828350631) (lf 139648178307096)) (node (lf 1187857) (lf 3825655833) (lf 9445818464107209818288) (lf 139649252048936)) (node (lf 119307817394325) (lf 1630403) (lf 3547567) (lf 131956831289446)) (node (lf 88253503491431971867082756) (lf 62128917192777) (lf 3408225) (lf 88253503491431971867082756))) (node (node (lf 11074117765) (lf 3288670225) (lf 62129453998121) (lf 10603487262)) (node (lf 1677893651) (lf 12819341499) (lf 843831) (lf 12214517814)) (node (lf 1286173) (lf 927851487757353094) (lf 3227941) (lf 1286173)) (node (lf 127005875314855) (lf 52232641372183) (lf 3482023) (lf 127005875314855))) (node (node (lf 40133852209159) (lf 12282388627) (lf 2056427) (lf 12080021539)) (node (lf 1237015) (lf 103916399665309) (lf 1144052309766652090) (lf 15435874371)) (node (lf 8191210140627843104910) (lf 1695949) (lf 3375425) (lf 8191210140627843104910)) (node (lf 128104447402149) (lf 53332690034775) (lf 85771570872336) (lf 128104447402149))) (node (node (lf 110511187370117) (lf 1499191) (lf 8855513644349823500462) (lf 876579)) (node (lf 100615985488019) (lf 140200551866527) (lf 17249067249) (lf 876630)) (node (lf 6509830161) (lf 15906480325) (lf 3244363) (lf 6509830161)) (node (lf 1532079) (lf 53332689952801) (lf 86871619387416) (lf 1532079)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 1044962122311188646) (lf 92369446043676)) (node (lf 6493974569610265067656) (lf 31339638497305) (lf 2007251) (lf 109963242962996)) (node (lf 7969714099905612644488) (lf 6778593349) (lf 3244301) (lf 17047576702)) (node (lf 99517145063557) (lf 132505178595529) (lf 3514795) (lf 99517145063557))) (node (node (lf 2617434119) (lf 132503030849705) (lf 15638257865) (lf 100066161770526)) (node (lf 3556974613) (lf 16845889723) (lf 16443580601) (lf 12214689846)) (node (lf 6936696433977169445004) (lf 12101532530700077023300) (lf 3457321) (lf 6936696433977169445004)) (node (lf 6715398561535624495238) (lf 6376087579) (lf 3449251) (lf 6715398561535624495238))) (node (node (lf 22541666230281) (lf 33538661720085) (lf 7584194605) (lf 548899)) (node (lf 17044108140551) (lf 1564735) (lf 25502253116) (lf 17046683715)) (node (lf 2214846493) (lf 1794255) (lf 3506497) (lf 2214846493)) (node (lf 8560118009301034123428) (lf 69825498701911) (lf 92368640737296) (lf 8560118009301034123428))) (node (node (lf 110512261177481) (lf 105015777091735) (lf 62129722695761) (lf 17046683683)) (node (lf 1253401) (lf 140200551768223) (lf 3219847) (lf 819296)) (node (lf 88521223381137) (lf 16040730831) (lf 3391829) (lf 88521223381137)) (node (lf 4094042157) (lf 193520556703776) (lf 98966247473176) (lf 4094042157)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 57731273498697) (lf 109961632350236)) (node (lf 7674638256168252833928) (lf 12416639157) (lf 2056371) (lf 126455917625396)) (node (lf 7969822190145161560200) (lf 97926681079912863791333380) (lf 3408153) (lf 7969822190145161560200)) (node (lf 1368103) (lf 132505178546321) (lf 3457381) (lf 1368103))) (node (node (lf 13355786375) (lf 132503030833297) (lf 16175145129) (lf 10603986974)) (node (lf 99516071190675) (lf 1548349) (lf 140753864818904) (lf 13422362691)) (node (lf 1302559) (lf 119311039013063) (lf 3309867) (lf 1302559)) (node (lf 31339370061861) (lf 14967070931) (lf 3391869) (lf 31339370061861))) (node (node (lf 92918464454791) (lf 11363464596172608667668) (lf 130307833036972) (lf 704547)) (node (lf 47830433718279) (lf 4228309039) (lf 141304358985919) (lf 13422592072)) (node (lf 6509830175) (lf 1053962173398220994) (lf 3227973) (lf 6509830175)) (node (lf 368675) (lf 69825498701855) (lf 109960827043856) (lf 368675))) (node (node (lf 86321394720901) (lf 105015642742935) (lf 13577312605488242360368) (lf 13087604776)) (node (lf 10330428900450345598984) (lf 1441185969646010416) (lf 3293443) (lf 17046683744)) (node (lf 1351843) (lf 16040714383) (lf 3539285) (lf 1351843)) (node (lf 12685025453) (lf 1603340847951945796) (lf 109961363914776) (lf 12685025453)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 57731273269289) (lf 126454307012636)) (node (lf 14161207443) (lf 101716973658265) (lf 1040487) (lf 139650057355316)) (node (lf 120407194837147) (lf 56630687899719) (lf 3522841) (lf 120407194837147)) (node (lf 100617059377319) (lf 2785348) (lf 3285391) (lf 100617059377319))) (node (node (lf 13356032135) (lf 12282405043) (lf 909419) (lf 131951999451166)) (node (lf 99516071190661) (lf 499765) (lf 140753059381432) (lf 786499)) (node (lf 105014031999119) (lf 8560262138234951729288) (lf 3506485) (lf 105014031999119)) (node (lf 89464347790445215167578120) (lf 16846119067) (lf 3506557) (lf 89464347790445215167578120))) (node (node (lf 84122371432581) (lf 9002857885867424759956) (lf 132507192058063) (lf 819235)) (node (lf 100615582834835) (lf 8523341871) (lf 1153061709118554302) (lf 139651399532616)) (node (lf 6509830173) (lf 5436448781) (lf 3490121) (lf 6509830173)) (node (lf 1417379) (lf 140202699514015) (lf 126453501706256) (lf 1417379))) (node (node (lf 96217938927759) (lf 855785096552431766) (lf 141303419117745) (lf 11275108392)) (node (lf 119307280507029) (lf 1441184869865881632) (lf 3416479) (lf 16107044964)) (node (lf 1351717) (lf 62128917192783) (lf 3211615) (lf 1351717)) (node (lf 11611185293) (lf 1892455) (lf 126454038577176) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac1c183c70689 0x16bc2c4471387de 0x3d41f587158a32 0x12441324717815e) (w 0x8fc13d425b84b6 0x3040c7825a8e33 0x140c2b9839e8e37 0xc3c21083fd0b2e)) (q (w 0x19c00b45038896 0x16e42c9471d80b6 0x142c2bc83a88b27 0xea238fc0f70a2a) (w 0x2bc129472187a2 0x1c962e185788e47 0x14542a1c5c30a85 0x1ca62dc85b68e4f))) (q (q (w 0xfac264872b8b0e 0x11402580048e5b 0x20e10c80828e5f 0x5a398c4990819) (w 0x4ba399c0b7017e 0x5a39ac11b0172 0x168a39bc0dd01c2 0x91409147398e52)) (q (w 0x34c390473b848e 0x1cf61d586d48e43 0x16e42a4473f8bf6 0x16ce2d985648e83) (w 0x14f23a1c5c30b09 0xbb413f47458b5e 0x12fa3a4c1a70e8f 0xbb413d474b8876)))) (q (q (q (w 0x1d3e2dc856e8e9b 0x1d3430347518b0e 0x1d0e3a185788ea7 0x153c3aac58f0b19) (w 0xbec3acc3ed0eaf 0x1d763a0853a8eb7 0x15c23a9c7530be1 0xa94339475f8b5e)) (q (w 0xbb42f847618546 0x1d962a185468ec7 0x95a3b3c1690281 0xbd617a854b0e8a) (w 0x1a3a3a2c18b03d9 0x5a40a147698756 0x14dc2c085688ed7 0x9f23b6c1db068a))) (q (q (w 0x90c12f476f834a 0x1dce21d84bc8ee3 0x14e60ed84fd0a71 0x9ea3bac58707dd) (w 0x124413e4777848e 0xcfc1b183408ef3 0x1df60fa81ec8ef7 0x14fa3bfc5b90a75)) (q (w 0x1b4a3c0c5750b1e 0x169c2b947838756 0x1e1e1d187858b2e 0x1d441f7478987f6) (w 0x1e360d384108f17 0x7b23c7c19f04fd 0x112c2fe479185ca 0x1e563ae82fe8f27))))) (q (q (q (q (w 0x12e23cbc58f0ae9 0x5e40e847998542 0x10e4336479b82ee 0x14dc0ed479d8f36) (w 0x10cc0d481d28f3f 0xe6c09083c08f43 0x18a431880168243 0x1af439b86348737)) (q (w 0x4e405143c18cb2 0x39406f80168273 0x18c636886b50c53 0x95a3d1c5af0b75) (w 0x1e560c182290f2a 0x43a3d2c44b099d 0x55c2ec83c100da 0x1bb2087c14d02ce))) (q (q (w 0x8a416d86eb09ce 0x1b8a3d3c2ff05f2 0x16ec26647a98306 0x94429e87ab8a02) (w 0xa9433d8183057e 0x1b8c24e86910502 0x1ebe22b84848f5b 0x1ec62f782970be1)) (q (w 0x1ec414e82a30d11 0x2ec05a80168f63 0x1d063a085b68f67 0x16e429547b585f2) (w 0x108c12881bd0a76 0x45a29dc1830452 0x18a438e87b78176 0x2d438e462981be)))) (q (q (q (w 0x18a631481150222 0x1c7629685af0a95 0xdc43dcc3bb07c1 0x179a3ddc1490282) (w 0x16bc2ad47bd82ae 0xccc3dfc5890ab7 0x16b427847c187da 0x1f1600285350f87)) (q (w 0x14b23e3c4c70935 0x1f0c2b3452d8b5e 0x1cea3e1c345000a 0x9ec0a4814b02d6) (w 0x126c26b827a8e77 0x1cac26647c9848e 0x9823e6c3ef0f97 0x16b42b347458e8a))) (q (q (w 0x1f4611f82608f9f 0xcbc2b785b90ab1 0x1f4e1878421073e 0x139c30283870bfa) (w 0x1f5618d84a10c0e 0x13ea3ebc18307f5 0x15bc1cf44fb89fa 0x7f40f644fd89fe)) (q (w 0x1c64130825f05c6 0x2e400b47d9847e 0x8fc12f80c10fb7 0xb0c2f787b10bca) (w 0x1f7613382b7057e 0x181a3eac7d50bf1 0x179a3efc4e70942 0x31c0ab85f10e9a)))))) (q (q (q (q (q (w 0x1f861d483eb0952 0xf4425487630bcd 0x13fc2bc85870fc2 0x13342da85b70a16) (w 0x122c27482bf09ca 0x17bc3ef84ad0922 0x1e4c2644763893a 0xd0a3f2c5b50fc7)) (q (w 0x1d4c00b84b500c6 0x13940a284970236 0x17142f285e705da 0x5340af8157061a) (w 0xfac1cf837b0716 0x14042c3857107d2 0x13342db85bb09fe 0x12a406385f10fba))) (q (q (w 0x1f9428585790752 0x134418d8763060e 0xf9c10382fa80c7 0x108c239847908b6) (w 0x13bc2aa859d062e 0xd142b1856509da 0x8a4260835706b2 0x1f7417685ed09ca)) (q (w 0x180c0bc83ff034e 0xf9e26885f30c02 0xf9c277c4a90be1 0xe7c1d0801f0f26) (w 0x14042a485a30ae2 0xc1c2db85bb09fe 0x18141918409007e 0xf442f383c7079a)))) (q (q (q (w 0x18c3f185f70bf2 0x100c01f817909d2 0x17e430284090ec6 0x18e18d87d50bee) (w 0x5c1f3c0b90ee1 0x60c0de45658e36 0x126a300c4230b3b 0x9140f64753877a)) (q (w 0x17e43ef80628ec7 0x1dc625085f880c7 0x1f5627387938c0e 0x1c623efc1830a05) (w 0x1f8e2f885ef0f62 0x1f8c14586010bf9 0x8a42db84ff0a56 0x69c3ee85ed099a))) (q (q (w 0xea425480c70be2 0x1f9426d850b0af2 0x65c0bc830709d2 0x17e403183c5007e) (w 0x136e18d87d50c0a 0x13fc2bc85870fc1 0x13342da85b70a16 0x12b427485ef057e)) (q (w 0x17e426d8491093a 0x1f5403183c50636 0x136e05883a080c7 0xfea2dac72b07dd) (w 0x17e2300c183084a 0x1f762f887d58952 0x60c2fe47e1834e 0x16ec280853d04a2))))) (q (q (q (q (w 0x17b414082bf099a 0x1f843ee82670f62 0x14f603184030972 0x55c1f5875705f1) (w 0xbb42f382bf0516 0x83c3f085ed035e 0x137c2f783c5059e 0x14f4245849d09ba)) (q (w 0x18c204803f02f2 0x12a434840638f26 0xa843eec6890a7b 0x12743ee47e18972) (w 0x83c0d784030fc2 0xfaa3f1c03f02f2 0x5941f547e58ea2 0x1fa627f87e78b0e))) (q (q (w 0xf143f5c3a10ade 0x94a3f1c7e3015e 0x15d4282853f057e 0x1fb605782810742) (w 0x1fbe355844b0d65 0x1fc6371844b0dd5 0x16dc26487ef0952 0x5941f5858709fe)) (q (w 0x1f840d782090912 0x12e41d683370fda 0x1f8c26f848b096e 0x100c01f8179078a) (w 0x13323f0c0630812 0x59415f87b58f6a 0xbe23f6c69d0fc7 0x1f8c34a47f38eba)))) (q (q (q (w 0x15c405783a08fc7 0xfba3fac5bb0a02 0x1fd434847f7870e 0x132422587e28feb) (w 0xd5a3fac7f50fc7 0x1224241836b08aa 0x12a434447f9860e 0x15c41d080af0ff7)) (q (w 0x1fd43f185bb0a02 0xa840e487f90fda 0x12e40d781ed0502 0x130426182cf041e) (w 0x137427184470916 0x100c01f81790fc2 0x1a523f0c0630812 0x1324266844b057e))) (q (q (w 0x1f8c3f485b68fc7 0x115622a84808fd3 0xafc3e5c7cb07d5 0x1fa422a869d02ca) (w 0x12dc0f683ad066e 0x122c26084c306ae 0x137c1e28371088e 0xc1c136829709c6)) (q (w 0x7ec240445582f2 0xa3c38b41fb8912 0x1a74375815301a6 0xfaa38bc63f0d0a) (w 0x1fa60a987210e86 0x2bc15f81650f29 0x18b431c87ed851e 0xafc3ca47f58c56))))))) (q (q (q (q (q (q (w 0x1a44371828f015e 0x1fd40a987e90cf6 0xd540f681fb0e2e 0xbb41d683e3066e) (w 0x137c1e2837105ca 0x12fc245849d09ba 0x69c0d584550972 0x100c0bc831b0fc2)) (q (w 0x115a22ac0630812 0x6ba240c48103f6 0x7b238bc2090392 0x72411d47e18986) (w 0x1fd625186a68393 0x157a3fcc7290a2d 0x70c19985310b1e 0x157e1148427070e))) (q (q (w 0x1a2228fc5070a3d 0x12743fec28d050e 0x69c20182810972 0x69c25186888fff) (w 0xc3c1cf4801893a 0x201605586109007 0x200624e88010d3d 0x1a7a403c37b07dd)) (q (w 0x12e415086890946 0x20060d384031002 0x16ea3ccc49d0f31 0x15d41d048098ebe) (w 0x203629f880b8a0a 0x16fa391c2bf0e46 0x203e266880b9016 0x12408c0af057e)))) (q (q (q (w 0x1c8a409c4f309e2 0x1c8e3ff8801015e 0x203412b81830e01 0x204403147ff857e) (w 0x12241b284569003 0x128434848158906 0x206624e869f102f 0x206e36b844b0db9)) (q (w 0x82440a84a30fdd 0xa5c0d781dd03d2 0x200440c84b9102e 0x5e403184550e46) (w 0x1c8e2018409007e 0x5941f583cf0fe9 0x13242db84ff0b0e 0x12e440b82970e46))) (q (q (w 0x18c22a88011032 0x12a437647238806 0x1a7c14b88158d6a 0x200440c84b90e46) (w 0xe7a22ac40308aa 0x1c8e2dd85010ae2 0x2066347830f0d29 0xb0415c85390b41)) (q (w 0x1aac18786a48a73 0x20761b084c88b43 0x5e40d5876304f5 0x208611f825c903f) (w 0x126a411c3890ba1 0x207c1228825855e 0x209e0d5817903da 0x5a299c5070a65))))) (q (q (q (q (w 0x97c38d88298486 0x20b60d181ec9057 0xcce1c384270665 0x141c2a0482f80a6) (w 0x1f163e281da8a83 0xfba3e8c2970fa1 0xa442af48318f7e 0x20d640886729067)) (q (w 0x132241bc53503b5 0x20e62b885010b76 0x1a9241dc80b0991 0x1ad241ec679034e) (w 0xa441438687034e 0x21062b38344907f 0xb1e16482c703d9 0x210e150882b9056))) (q (q (w 0x99412f818f1051 0x20a63a084ce84cb 0x111c24b82ab0e89 0x16962d385a48e8b) (w 0xfbc23c88458b16 0xfbc3df832e908f 0xe1c18784211093 0xc3c210832e9097)) (q (w 0x20ce0298832909b 0x14aa427c5930ab1 0x141c2d548518b26 0x141e1c5855108f2) (w 0x97a429c02904bd 0x169c2ae485583fa 0x2240a2455d8a36 0x2bc40240898296)))) (q (q (q (w 0x15762ae80f8828b 0xbf2402c2971041 0x157419948578a96 0xa5c38c433380a6) (w 0x21663a785168abb 0x13ae27684eb0009 0x1f6a276c2a10ac9 0xb1c402825f0052)) (q (w 0x126a2b2c23f052e 0x169c29747db813e 0xea242dc51b0a5f 0x142c3a68579018e) (w 0xfac3f485850c5a 0x1394176862c8a17 0x1a7c28583c507a2 0xc6c40881650942))) (q (q (w 0x1274248848b0812 0x2044348450b895a 0x142e24e850b0af3 0x1fea42ec49d0af1) (w 0x1274285885d1022 0x11be23783ee8a17 0x19d425a81a31055 0x3dc02180450686)) (q (w 0x13cc278800501ae 0x2ac38986130ace 0xdfc05280a7015a 0xe1c18686a50742) (w 0x15c41f7839f06f6 0x13fc28085170b0e 0x1a840bc85b70b76 0x1324357864b0d62)))))) (q (q (q (q (q (w 0xc1c34486b30fde 0x12a40b28403007e 0x2643e4471389ce 0x97c01480170136) (w 0x1f2611f8297100a 0xbe406382cf0ab9 0x13fc28b854901ea 0x1fa2415c3a10ade)) (q (w 0x18f40f647e987a2 0xa5c2ae874d05ca 0x111c3f0485d847e 0x27c1db839c8fc3) (w 0x9dc3f0849b09ca 0x2943e881fd10ba 0x8fc3e482b71056 0x16dc266485d82f2))) (q (q (w 0x1524430c4ff10bf 0x1f8a432c2ff10c7 0x161c27f88678b6e 0xc2435c3eb10d3) (w 0x2b4002872f01ae 0x14042b883a1014e 0xbf410287e30b76 0x219c27f850d0a92)) (q (w 0x13e4278853703b6 0xd142b3856909e6 0x1394260835706b2 0x21ac1e283cd078e) (w 0xc8c43282c10572 0x8a417688330d1e 0x1a6c34e862d0ce6 0x217434586990c8e)))) (q (q (q (w 0x139c38981a70356 0x102401f8197060e 0xc6c3f4850b080e 0xb0c415435982ca) (w 0x159431280ab09f3 0x1c3c34f86b50356 0xc1c0b284a906b2 0xd66285803f02f2)) (q (w 0x14361d0885901e9 0xd6229bc8590741 0x1bb21acc8110942 0x1fc441d45678946) (w 0x11541ac856709ce 0x11541ac86a700c6 0x15bc1d0471380c6 0x56c27c47e389fe))) (q (q (w 0x1c4c0d585650c32 0x142c01f8179060e 0xd6440086910dd2 0x15920adc06308aa) (w 0x6ba27cc1790356 0x1fc22b2c1791086 0x13241bd8449090a 0x1464280858907de)) (q (w 0x1cbc00280d501ee 0x76c29a84f309e2 0x16dc42f82c10572 0x59437386570d76) (w 0x16de06a80f68893 0x13cc278872f000a 0xb0415c81db0a6a 0x13fc28b85490f4e))))) (q (q (q (q (w 0x68c33d81650892 0x1a9c2b282010412 0x2b4055861909f2 0x1a440ad80a5014e) (w 0x195c37386e91002 0xc1c28583590d76 0x18c2048403007e 0xa1c353415b88aa)) (q (w 0x69c148867a83b7 0x76e031815b03b6 0x29405585650c25 0x184a1acc6b1093a) (w 0x133c15b82c309da 0xe842b885010b76 0x20fc27387ef06b2 0x68c3fe849d050e))) (q (q (w 0xd6601f8179060e 0x112614382910ce9 0x1eac2b8435986b2 0xadc055880e89db) (w 0x127427c87c90c1e 0xa4441a86870d06 0x76c2508359034e 0x5e4183845502b6)) (q (w 0x18e0318407007e 0x152c0adc5af0a31 0xbf41acc0f503b7 0x13c60bc871688ab) (w 0x13a2279c0d30c5d 0x13fe24b84e50f5e 0x140624e84b904be 0x1ed2285c1db01ed)))) (q (q (q (w 0x14142df451985b6 0x13541dc83e08a0b 0x135c26343b986e2 0x111c413827b03c2) (w 0x115a24ac497092a 0x139c24284c703c2 0xf3c3434457888e 0x46c05144d58cf6)) (q (w 0x14d617384e489af 0x133a2b2c7e103da 0x94a389c44b0586 0x1d5c1f747178a7e) (w 0x1e9e145867a8e5f 0x126a3d5c05f0121 0x1442af47af873a 0x19ec3c186eb0bb2))) (q (q (w 0x1fc603580948fd3 0x1d6a400c4a10d4d 0x12a435a42e185c2 0x209e3c584da8eb7) (w 0x20ae09180a10935 0x1ecc419c1690221 0x20fe3208625106b 0x1f2a421c4a90acd)) (q (w 0x219615f885d82ae 0x210e42188010d69 0x1864433c0b1101d 0x1ffa436c2bf0942) (w 0x20fc34380b10516 0x12ac41a813710da 0x1ffe0718307095a 0x1bb23f9c7f304a1)))))))) (q (q (q (q (q (q (q (w 0x1904432883587a2 0x21b61eb8864907f 0x112c264486f907e 0x21bc250863490e3) (w 0x210c0d387ff107e 0x1ffe031803f02f2 0x1eec08d82730f5d 0x9ce18381690ed6)) (q (w 0x18643b5c2c510cd 0xd3c1ba849504e6 0x12f41d58635064e 0x100c01f8307053a) (w 0x20fe3ff8063080e 0xc9a437c5670d4d 0x21d61b888738756 0x21bc14e883f097a))) (q (q (w 0x100c01f83070942 0x20aa41fc7ff00c6 0xefc3a9482b898e 0x92c3e343bf9056) (w 0x1f1e251862e8ea7 0xefc08f84c70f5d 0x1f1c06e81470496 0x6bc0f38211041e)) (q (w 0x5e414e82a50202 0xac424d4101849a 0xab441242b18566 0xe743a982b1028e) (w 0x128431a80e301ba 0x40c193834f06ea 0x5e408084bd0756 0x101c201803f060e)))) (q (q (q (w 0x20fc3ff824d00c6 0xa940f381ae8203 0x37424d84bd0496 0xf941db83ab01c6) (w 0xdc41dc83e1064e 0x92e01f830702f2 0xa94156c3ab0979 0x18f407181af064e)) (q (w 0x92c08081e906a2 0xfc1838179107e 0x93403184070806 0x2052080c86d0ffe) (w 0x92e0808063053a 0x15d42c7828b0e2d 0x189416284db0162 0x101c071849504e6))) (q (q (w 0x2192139c1a70d0e 0x9cc32082b387a2 0xd3c1b88375102a 0x12f41d586ed064e) (w 0xc1c3ff81010496 0x4060318403007e 0x1332125c29d0c51 0x1b41a1830d0e46)) (q (w 0xe2c3c186d30bb2 0x9ce1f7837b070e 0x55c42f85b90b0e 0x100c15986eb057e) (w 0xee608084e700c6 0xf6c1a285b30afd 0xf96108808e877f 0xa7415284f1035e))))) (q (q (q (q (w 0x43c0368077022e 0x5340bc87830da6 0x59c2ec815f0c32 0x125603b87aa821f) (w 0x43c1c3884d0dc5 0x9cc0af86190f66 0x217c2dc85590b0e 0xc6c0bc86eb057e)) (q (w 0xb2a087c03f060e 0x4d409881f70552 0x12ac3ed40938126 0x1f8408b810d0492) (w 0x82404581c903da 0x1392045c4e702f2 0x79c26181af05ca 0x1f7c315413182f2))) (q (q (w 0xb2c099811b0c72 0x22c04a806b0262 0x125400b809300f2 0x22e12681790f66) (w 0x1ac307828b0abd 0x7e42b240938086 0x24c04a80910412 0x65c04586090127)) (q (w 0x7260af814d02f2 0x5a0fcc4c30a69 0x12a42e9427380ca 0xaa2278c2ed0553) (w 0x1724278814901c6 0xdac1ba83c30392 0xd441a3834f06e2 0xc1c18d832b064e)))) (q (q (q (w 0x534273810f007e 0xa7415441c982ce 0x13c4272848b097a 0xa94038811689e3) (w 0xeac12545358756 0x171c2eb82a90497 0x534031830702f2 0x4ca154c16702be)) (q (w 0xecc1dd86090f66 0xd5c26084e507ba 0x83c1658095072a 0x79c0f482090422) (w 0x4ce036817903ba 0x1ecc1258535035d 0xb2e01f830702f2 0x14d408b829d035d))) (q (q (w 0x18721cac3ab02f2 0x16bc2dd84cf0896 0xe5405283a10ae2 0xc8c03681330596) (w 0x18c204803f060e 0x46c0a14395849a 0xdd424a80170e6e 0x185c0a1c37106d6)) (q (w 0xaa41ca83270c66 0xfc18381790392 0x139c1dc810f0812 0x100c20380630202) (w 0x7260af814d057e 0xb2a0a1c3070285 0x178c0a183270266 0x59c0e486230c7e)))))) (q (q (q (q (q (w 0xc1c0bc814d02be 0x9340318409007e 0x7261dc810109ce 0xe5409982cb0c45) (w 0x18c204803f060e 0x4ce4338323049a 0x16ec267844b0c71 0x182426d85710b5e)) (q (w 0x4cc0b6816f0c7e 0xe1c413413380c6 0x18fc31986090553 0x1a121cac16d02de) (w 0x20f4048838700d6 0x4ac141828b00e6 0x16bc2c785230e2e 0x2c441385710aea))) (q (q (w 0x18fa039c2bf09b6 0x18ca1d9c6230286 0xc1c0bc81430116 0xdac1b88351007e) (w 0x24c30b408b86ea 0x1cc1d9808b0c12 0xdac1ba83c3072a 0xd441a3834f06e2)) (q (w 0x5e40cb8133064e 0x102401f83070636 0x18c08084e70772 0x1ce0e482bf080e) (w 0x163c045c5bf0999 0x4ce1c387cc8127 0xbfc141828b1079 0xfbc2c6858f0a9e)))) (q (q (q (w 0x4cc2eb822b0716 0xc3c37f4395857e 0x161c2dc856f073e 0x178c36e838907de) (w 0x89c17f4395872a 0x22e15f808a8767 0x5a412584a90d65 0x163c2ba84db0c46)) (q (w 0xc1c0bc863f0116 0xe2c27885c88117 0x16341f583ef078a 0xe541d5808b0126) (w 0x102415f81c900e6 0x40427383b9021e 0x14ea039c40300c6 0x127425e408b857e))) (q (q (w 0x21a41f740938546 0x14f2080c38b02ce 0x43e07787b10546 0x1fea0e4c07300c6) (w 0x92e03986910356 0x50e1658143064d 0x59c31686110ba2 0x5e40a6815702be)) (q (w 0x50a165c03f060e 0x50e01f830702f2 0x5240a380dd0245 0xd3c1b8837503f2) (w 0x45407187fa83f3 0x7e419383ab00da 0x1a4401f83070286 0x7e62df88708287))))) (q (q (q (q (w 0x17420a1c16d0285 0x128434f81430202 0xb2c43583d10c5a 0xbb43fd41018d22) (w 0x21ac1e8862d0202 0x139c34e824b0596 0x72420484a10d3e 0x1ce039869100c6)) (q (w 0x4c4080c1fd0599 0x13e40d387d10f92 0x101c01f830702f2 0x9ca098c49d0812) (w 0x50e13081d50486 0x644104820f0a01 0x90c11f8017035e 0x5e4132825b04be))) (q (q (w 0x140c3714191893a 0x1682125c7830dd6 0x15c4125839f0952 0x115c26685bb0b5e) (w 0x24c1d5839d0936 0x1274399826102fe 0x9cc004819284e7 0x68c0d584ff04c2)) (q (w 0x101c0ee8209041e 0x64415b834f093a 0xd441a3837106d6 0x1ccc04983ab064e) (w 0x724039806302f2 0xc1c01f84030812 0xb2e11c87f084e7 0xb2c0d780e30fb1)))) (q (q (q (w 0xe2431a85d902da 0x161c1f583ef07ae 0x217c30c85b902be 0x12740bc86ed0f06) (w 0xe72165c4e70126 0xa9c24d881f013e 0x1f440fe81ed0556 0x101c1838179047e)) (q (w 0x12843ad4395893a 0xb2e27382cb0773 0x7b40fe81f70285 0xb2c27484e5054e) (w 0xb1c1ca81af0e8a 0xdd40c882b704e6 0xd1c1a7837106d6 0x24c1d5832706a2))) (q (q (w 0x7240398733093a 0x100c01f830702f2 0x210a039c0630812 0xeac193837109ba) (w 0xa9425c84bf0916 0xfc1838179035e 0x1cc03184090806 0x6463d4867a8287)) (q (w 0x72625086910496 0x1c0438887df0d0d 0xeac0e4869f0dbe 0xdac26e84810393) (w 0xc9c1a8834706e2 0x12fc245849d0756 0xc1c0d3829d0972 0x18c2048403007e))))))) (q (q (q (q (q (q (w 0x21cc25b424b80e6 0x137c271848b06e2 0x12843f44273860e 0xa04084810b012a) (w 0x12e424e81c88213 0xc9c1b584890212 0x426183831b0756 0x12fc25b84a10f59)) (q (w 0x9cc10881970212 0x8240d1803f041e 0x18c039824b0286 0x9cc40a84030812) (w 0x1cc1258143041e 0x1024201803f00c6 0x1ce25486e080c7 0x1d9413541098d52))) (q (q (w 0x18c084410b85fa 0x72604586ee8287 0x7ec33e86930dea 0xdc425b8327066e) (w 0x137c271848b0fc2 0x69c0d5826d052e 0x5e40cb82810286 0x1024201803f060e)) (q (w 0x8a437a414380c6 0xafc0a881fb05ea 0x18dc0f6828f0306 0x69c17682e50cfa) (w 0x1bcc10782cf02f2 0x9ce25486a88497 0x1a4c37780af0496 0xcac19b873f0dc2)))) (q (q (q (w 0x137c26e8371064e 0x12e425f848b093a 0x100c01f83070286 0x12e20a1c0630812) (w 0x1bda125c49d052e 0x1bda0a1c0630286 0x1c8c26742cb80c6 0xbd622582e5861e)) (q (w 0x99439e82b70dde 0x1a4c24e87330126 0x1aa414382830bf6 0xfc1838179034e) (w 0x18c27386f50806 0x99614081430596 0x1ccc04988750261 0x17ec34986a90263))) (q (q (w 0x19f4148828b050a 0xfc183817904ca 0xb2c03186f30806 0x5e409842658286) (w 0x1bcc201803f060e 0x4c603181430596 0x4c41bac1c90d25 0x139c37a8265032e)) (q (w 0x4c60a182cb00c6 0xdd637a819706e9 0x5fc2e085330379 0xadc24b82610996) (w 0xdac225850109ca 0x109c377834706e2 0xa8c1d5873d064e 0xdd424e87330126))))) (q (q (q (q (w 0x6bc0ee8209041e 0xc1c0bc81970262 0x1bcc2048403007e 0x1bd411481b504ca) (w 0x50c165806309ce 0x18dc06986e08263 0x9942738374872b 0xdd603181430596)) (q (w 0xa5c11f874d0729 0x4c42fd80c706ea 0xbfa1bac0630596 0x65c0e4435986b2) (w 0xb2c27386f504ca 0xd620e4c0630286 0xadc0ac83958156 0x127427c87c90c36))) (q (q (w 0xc1c0bc81c90d26 0x9943798407007e 0x17ec27386f50452 0x18c0a182cb0262) (w 0x426031810906ea 0x42433e81a704e5 0x20e41cf410980c6 0x50e2258131861e)) (q (w 0x42603181090dc1 0x14d20e4c14d05f1 0x38c13d426582d2 0xd9424142cb853a) (w 0x84404243658912 0x4c00780ea810b 0xeee055861286eb 0xf0e0ee81e105e1)))) (q (q (q (w 0x100e004800701d5 0x124424e82790d11 0x127413e8688880f 0x1e8c2ca44098922) (w 0x12561fe84cb08af 0x30441082a70599 0x214c40244c18052 0x14dc07944f1847e)) (q (w 0x9040c9825c81e7 0xfc13e44f983c2 0x5fc12d44ff807a 0x148e1b984688a03) (w 0xfe22afc5af0b29 0x10d4385456588ae 0x3940d8456f8db6 0x9e413d81790412))) (q (q (w 0x15fe03387b68ae3 0x1636187844b0929 0x4422cac5a70b2d 0x4022cbc1150042) (w 0x406130825f054e 0xad22d3c1ab04f1 0x8c12d42b5823a 0x29428045af8042)) (q (w 0x16ce105877c8a03 0x11e22dcc037081d 0x137a2ebc4c90e72 0x126413045e38926) (w 0x13ec0024629891a 0x1c5e0d6827c89f7 0x1e42391c2a705e1 0x84c13c473385d6)))))) (q (q (q (q (q (w 0x1c64107827c8e6f 0x1c64391820f847e 0x1ce642a82608e47 0x1c622a8c5530aa1) (w 0x1f64391473d8e66 0x1c8e11f825f041e 0x1d4e01a8039011d 0x9e204dc09b0935)) (q (w 0x20a417d47658076 0x1414267477d8896 0xb0c30945058aea 0x1e46161861e8aeb) (w 0x155a3d1c2c30c2d 0x155e18b83450f9e 0x1ea611f80e30e99 0x1eb601381ff0325))) (q (q (w 0x212041c3770105 0x5dc3d640398072 0x131e22384c6810b 0xca2235c44308d5) (w 0x110c2334329860e 0xfc618583f088cf 0xe72193c307064d 0xc1418c439d8612)) (q (w 0x6be0bc81ae8633 0x6c20d9c1790365 0x110c23441b182f2 0x64e0bb819288d3) (w 0x20120cac1770329 0x12743e847ad893a 0x1ea614a87a88f5f 0x148a2d9c1770b65)))) (q (q (q (w 0xc0418b45238886 0x61e0b98186862f 0x62222dc43f08b5 0x1743d0418982e6) (w 0x18c633886308f43 0x1d12278c29709e1 0x7ac27c47458916 0x1636210858c89f3)) (q (w 0x14ea3cac28b0f29 0x83c3ec453b8516 0x13de27b80048f67 0xc2002c4f50009) (w 0x158c1a240318a12 0x14262b4834489eb 0xec21a2c56b0689 0x170c01843b18afa))) (q (q (w 0xec62e183b08063 0x149228ec58f0a39 0x16c427a45258aa6 0x149e2d6852689eb) (w 0x1482002c59f0009 0x160427b45218b02 0x14262c0850889ef 0x5a288c5450a21)) (q (w 0xc2400b434d869a 0xc1618280168613 0x5a2a2c651002d 0xc2c00b4307860e) (w 0xd261a480168617 0x5a1a9c353002d 0x1b1400b45538cee 0x15a635c80168ac7))))) (q (q (q (q (w 0x5a2b5c6d1002d 0x1af400b457d8d9a 0x163e35180168b03 0x5a2cfc6c9002d) (w 0x1b0400b45ad8bea 0x170e34680168b63 0x5a2eac5d5002d 0x541ab40178c2a)) (q (w 0x360068356802b 0xfc2008c01106ad 0x5c42a2435782fa 0xc2e0be830a87e3) (w 0x154a278c49d09e1 0x19842b145458c8a 0x158e32a85688aa7 0x15f22b4c6710ad5))) (q (q (w 0x19642c0456b8cda 0x1606326858e8afb 0x16b22c7c6650b3d 0x19742d8459f8bd6) (w 0x16c632485c28b5b 0x5a2e1c5cd0ba9 0x207c13f40178c1a 0x22e145808a8b9b)) (q (w 0x64a2eac18304a1 0x17d613087390046 0x942306c77f0ba9 0x112c26585c10a82) (w 0x69c20746158306 0x19de08082788ca3 0x652346c20b0479 0x97a351c1d103ea)))) (q (q (q (w 0x125c2618739059a 0x1af6399827a8d73 0x10f40f883610ed9 0x1a5a1b0c3f907f6) (w 0x1b7a360c68f063e 0x982362c701061e 0x122c35c46c9831e 0xafc16186108917)) (q (w 0x39406f85b08d73 0x1b460d3840c8d9b 0x23a3dbc1650fed 0x97210ac20b042a) (w 0x13e627c82410052 0x112c3e3c82905fd 0x164c1fc47c98452 0x3e442c83a48f9b))) (q (q (w 0xcd23e8c0ab0f9f 0x14cc0e247d99062 0x1f64423859107ea 0x14c11481650f6e) (w 0x14dc07c47e9870e 0x1fc60b287c88a6f 0x112c41d47ff856e 0x90427c825e900b)) (q (w 0x2056065881289f3 0x207e1bf83830689 0xad2412c3cb07d5 0x9a40e148298482) (w 0x8a417f482b81ee 0x10f421f84729063 0x5d40b981bc887f 0x14cc28f882a9073))))))))) (q (q (q (q (q (q (q (q (w 0x36c00285129057 0x70c05680a7005e 0x20e428f80f901ee 0x35427d40058a66) (w 0x3e407b80ad014e 0x32c05380f4805f 0x12c02284fa81b7 0xfaa017c0db005e)) (q (w 0x32407a45138792 0x1f8c2c340c9814e 0x143241ec3eb0fc7 0x7d40c940d181a2) (w 0x7141fa8478907f 0x21360298387066a 0x23a04bc077012d 0xfba429c07d00f2))) (q (q (w 0x33c07b48558706 0xfe432f485f808a 0x35440a486782e6 0x21a602980f6902b) (w 0xc04361844b07ed 0xfbc1d7881e90d7 0x4a6055812907d6 0x15b21d7c301073d)) (q (w 0x7021c6c38d09ea 0x10f426444f5830a 0x5d40b981c08adb 0x7be0f784ce90df) (w 0x1332439c31309f9 0x114426448758572 0x12c05680f888a3 0xc6018851490ef)))) (q (q (q (w 0xc1216ac2d505f1 0xb4c17c4515805a 0x1142db48798572 0x5400885528b6f) (w 0x7c40f7487b801a 0x3e442d81c483df 0x14560bb851483e3 0x1f0a1adc35b073d)) (q (w 0x21dc412885f0192 0x217c06487c48f87 0x154428f887910ee 0x1db243ec223043e) (w 0x209443a835b06d2 0x16442e083ef07d6 0x88c10f887d0aee 0x1f1616087c490fb))) (q (q (w 0x21dc42f80c905ba 0x147c17e82ff10f2 0x21fe1f585910aa2 0x1e7a16ac2b905a9) (w 0x1db2440c21f0446 0xb7e17e82c105be 0x5400680110af9 0x1efc19a48838dd2)) (q (w 0x1d0443c47bf87da 0xb743b683bf10ea 0x152c17f82fd0582 0xefe1df87c302b6) (w 0xb5643a874105a9 0x1f0e17e871d0385 0x204a16fc2df05fd 0x32c134883709ea))))) (q (q (q (q (w 0xbe42db80f705a2 0x17042a8851f0a66 0x160c1ed40cb899a 0x145c17e802f05b2) (w 0xda41df88730a92 0xb5c3e1402f87de 0x76c07c42698332 0xda628f887683b7)) (q (w 0x6741fd88510381 0xefe22b83f68383 0xf6e215845d06c9 0xf5c215c87d10fd) (w 0xaae15584f889eb 0x127441084f10325 0x118420844f9852e 0x160e0ed82fc8a2f))) (q (q (w 0x217c06488771025 0xb0422984948193 0xec42c244958302 0x14841e485130232) (w 0xdf41c0879f0eda 0x1f3c3ec8495014e 0xe7a08cc7d1084a 0x46410f80050aee)) (q (w 0xe7a002c42505aa 0x124c206411990b2 0x139c22e84dd0763 0x124c20545138852) (w 0x144c22e806309ba 0x1ed2289c4e70852 0x87c13445218586 0x3dc393826a843f)))) (q (q (q (w 0x13dc24a879e84d3 0x10943e780a7015a 0x205407b4495861e 0x46618781188e4f) (w 0x87c24a82b90195 0x21441fd40cb884a 0x32a3e1c17310de 0xc3c3e1849503b2)) (q (w 0x1c9c41b40cb884a 0xc3c21287c30232 0x7663ab83ea8233 0x70e0e1885b01ed) (w 0x9e438c8197018e 0x112c23c4495847e 0x156c2d2884c8e4f 0x1d5e2a5854d0a5a))) (q (q (w 0x2423e1c82b05f9 0xfba048c13f0276 0x1374387413b870a 0x5dc12e413f888e) (w 0x110c09f438582f6 0xdfc29c845a827f 0x11cc0ce81990f92 0x9ac433843f08f2)) (q (w 0x15342a185930b4a 0x112c17e85470a92 0x1f1a0ccc4230452 0xcfa135c2c1089e) (w 0x6ba21fc77b0632 0x113e207840b0426 0xd5a22dc15b10ad 0x9419d4357888a)))))) (q (q (q (q (q (w 0xc6419d43418682 0x7b417384de8a73 0x8de11b82310fc2 0x16aa2a1c0ef0759) (w 0x112c17e84791056 0x1a9c1c382290eae 0x12f427382970dd6 0x59424e8543096e)) (q (w 0x1b8c369842500a6 0x125441586a68a8f 0xbf423c82cf0b56 0xe1c11487570896) (w 0x59427384b30dd6 0x12ea24ac42500a6 0x3bc14b8757875a 0x151c24a877b893a))) (q (q (w 0x9a224ac6e30da6 0x3540c0811905a2 0xc3c06581c10002 0x1254353821f033a) (w 0x14c0b286e70d76 0x10a437286d3084a 0x1fa2000c6e30a8e 0x1b4c00086eb084a)) (q (w 0xba42d340018dc6 0xc3c27a80048197 0x1aec32b805302ca 0x1bb437186d30dce) (w 0x437684a30002 0x97c05288048003 0x139c37587ff000b 0xa5c11f849d0496)))) (q (q (q (w 0x1f2415b800481ab 0x127406a84350dd6 0x1614b823f02ca 0xbfa06ac0a50a6d) (w 0x15442af820106c2 0xf4c1e480630362 0xcf413c85c10b76 0x145404884cd0f96)) (q (w 0x39c0bf8085056e 0x1ecc3d7825f01d2 0x195c32c86e9093a 0xa5c16a823f0d76) (w 0x11441c640918dc6 0x1d7c2c385bb07de 0xf4c1e483a10e9e 0x18d404880a5107a))) (q (q (w 0x13a4236839709ea 0x1aec32b81b50496 0x1bb419581650dce 0x1b8c00086a7000a) (w 0x24602785d90086 0x10bc08cc49f0dc9 0x1a9c00286ed0122 0x1862048c6e30002)) (q (w 0xadc16383590156 0x1ba43d9825f018e 0xb7a0c0c23f0cb2 0x1d7c2a885bb08a2) (w 0xf4c1e483a10aee 0x32c0c080a5107a 0x1b9427a82d50c6a 0x127404881b90832))))) (q (q (q (q (w 0x59437386bb0cae 0x143768297047e 0x24637180010d4e 0xadc07b87f90999) (w 0x8fc3d9825f018e 0x1ba427a863501aa 0x1b9c35d86570cb2 0x1bb404886a702ca)) (q (w 0x4371849d000a 0xba002c6a7052e 0xbf41e5854f0eaa 0x195c16c842b10fa) (w 0x13440b286e70d76 0x24611b8488805f 0x117406ac4a70dc9 0x13c2ec83970122))) (q (q (w 0x1f0a0c0c6590dd2 0x16441ed8551043a 0xf7c1ee83eb1106 0x139c0b28513078a) (w 0xbc31a818101aa 0x1b8c000800509ce 0x21d416b87c48303 0xbfc43b80db0b6e)) (q (w 0x147c394821d05fa 0x16442c383db0aa2 0xf7c1ee83eb1106 0x10643728513078a) (w 0x139c01786350302 0x59437386bb0cae 0xbe37180050002 0x204c0cc82d7106d)))) (q (q (q (w 0x11440280a701e2 0x1f2416082b90096 0x1fe426440db82ca 0x20dc056881501ee) (w 0xb0406d821f0a6e 0x108c22587c90572 0x195c268802f0dd6 0x140b286e70d76)) (q (w 0xbe00285670dc6 0x4017842f01a9 0x139c25b4001800a 0xbe1b78468800b) (w 0x1cb206dc0ab0741 0xf541f640f187e6 0x6660cf82788303 0x134420581090819))) (q (q (w 0x6e615f84ca8213 0x70601e8371064d 0x19ea100c3d10c55 0x2f412f421f87a2) (w 0x9a623384de846f 0x19e03380bf022d 0x19fa16ac0350a89 0x1e1c1fb42df8896)) (q (w 0xb5612382d486b3 0x1f021b0c0350b71 0xd40894371863e 0xefc267438d84fa) (w 0x19ea1dfc2bf0896 0x165c16a42018402 0x38c3a68747022a 0x19ec26a83d10c56))))))) (q (q (q (q (q (q (w 0xf2602f811685ab 0xf4e3a788030cfd 0x19f410f88650cf9 0x1d1c250868687b7) (w 0x20f220cc67b01c6 0x151405a860f02be 0x4540888035014a 0xb5607182d50b2e)) (q (w 0x1354215c4e7097d 0x19e434283eb086a 0x1d3c1c4838b0b0e 0x183c2e784db104e) (w 0xb540a6816902da 0xa041ed862b0832 0xe2c23c42d58cfa 0x1066288807487b7))) (q (q (w 0xb5616a82830ce9 0x114616a849d0ce5 0x1514187805b0cf1 0xadc2c385af09fa) (w 0x90c10f87cb07d6 0x5340b485f50c56 0x2f433e81110226 0x19fc14082d50ce6)) (q (w 0xe2c423421f88a2 0x13d622584958456 0xc3c1c484fd0ee9 0x13d434284350cf2) (w 0x90c2a245118826 0x45c01985f500be 0x12f228ac0bd02de 0x14542e781670a22)))) (q (q (q (w 0x19f433f8451043e 0x87e14082d50ce6 0x374070805f0a89 0x11460b68111022e) (w 0x1540b680e10229 0x161c39487128a2b 0x143e293850e8a6f 0x19e421a85370d09)) (q (w 0x1d3c1cf830f0126 0x19ec1e883eb0b0e 0x87c307867f02be 0x149e33e82d50ce6) (w 0x114405f80b70a89 0x173c293862b0a2a 0x114616a86730502 0x11de23b884507dd))) (q (q (w 0x1f2a288c5110cfd 0x1426a85158586 0x12740af851102be 0x104c27a867e8a23) (w 0xa042888685097a 0x87c307867d02be 0x114416a8673093a 0x4440198116843f)) (q (w 0x11461bd833c85ab 0xc5e2758555062d 0x1392275c5b5099d 0x1ce40c944f58106) (w 0xeac10f419384c2 0x13d624b84f4843f 0x209a288c4290971 0x18c206452782be))))) (q (q (q (q (w 0xf441f645378816 0xba4165454782ae 0x159e25286808aab 0x159c33d45978852) (w 0x2ec02f810c8b5f 0x1fc104808e8b6b 0x1c9a2dcc1af0b6f 0xfbc179867f0842)) (q (w 0x1a141c385870b46 0xf142d784d50a26 0xf4c33e821f0cf2 0x242179c21f0cf2) (w 0x1284343845d09ce 0x173c342862b0b2e 0xdec1c4838702ae 0xf4c2c383e907d6))) (q (q (w 0x19e433d85af05e6 0x1914341867d043e 0x87c3f385ec843f 0xf4e10b873685e7) (w 0x13321f4c0a50741 0x8fc140825f056e 0xa34339849d0892 0x87c2f682f30e52)) (q (w 0xbce179874f07d2 0xfa611f87650ab9 0x12fa2cbc03b0361 0x12743ab45af875a) (w 0x139c12584350502 0x17b4224828d0ce6 0x1f8c3fb45cf843e 0x1c9e05281650e27)))) (q (q (q (w 0x138c27083d30fc1 0x201c19e44e38e66 0x19e43a7842f0b0e 0x8403187270742) (w 0x1ce40d880a50056 0x1a1424e816503ba 0x39c2a282790b9e 0xbb41f4823f0e9a)) (q (w 0x17b4224828d0ce6 0xe82393c281043e 0x29416f87378a0a 0xfbc228867885bf) (w 0x133c2df87550f6e 0x17d433f802d0896 0x18c20082df04c2 0x19143f081b109ca))) (q (q (w 0x12740b282f3078a 0xadc13c85cf0d0a 0x1d34073854509e2 0xa0417683e9047e) (w 0x17b414686730892 0x1e92016c727043e 0x112c16fc4150aca 0x304130867f02fe)) (q (w 0x79c0d582cd0d02 0x13c415b8727005a 0xfa413c80e70a8a 0x127414082ed0e9a) (w 0x11241468673047e 0x87c2f685cf0d0a 0x1e22016c2f30402 0xb426a41e7861e)))))) (q (q (q (q (q (w 0x8240d8402d85e6 0xb6016867c8403 0xfe210fc30f0749 0x7bc17f42f3882a) (w 0xafc30a41ef8582 0xa1c0b280f4874b 0x94e05882528803 0x1dca228c3410a71)) (q (w 0x128435d4539854a 0x173e151825e8acb 0x432340c4350009 0xfaa393c16d00d6) (w 0x89c17e475782ae 0x173e24e85ce8ecb 0x166a3b9c429096d 0x112c282459b8aa2))) (q (q (w 0x1a2c36182bf075e 0x16544354505893a 0xebc36585730842 0x123408486c308ba) (w 0xcbc427886a8eeb 0xc0418186c30842 0x12843674303870e 0xeac29c478789ce)) (q (w 0x1f0e21884bc8a73 0x1a8635d84a90d41 0x9423e2c4d109d1 0x6a40e847cf857e) (w 0x1f8e0d381d08fa3 0xeba1c6c0e50719 0x12f21d7c86b0f0a 0xeac1d784130a0a)))) (q (q (q (w 0x12fa181c3030d6e 0xebe36384290f0e 0x1b3c27387750971 0xebc1d586b70aca) (w 0x1b2c25286c70852 0x1aec350829d0606 0xebe0d3827c8607 0x44a181c3030d7d)) (q (w 0x97a012c0250056 0x1a40e845058526 0xafc17c45658866 0x1afe25286f88d6f) (w 0xb9c41446cb8dc6 0x1e1610684688eeb 0xd0c1b980370651 0x117420847878676))) (q (q (w 0x1fa614d874a8fcf 0x7323dec1650f79 0x1ce23fcc0290042 0xddc23347ff817e) (w 0x5cc3e742198432 0x2016281865e8f9f 0x201e0b983ab0ca6 0x8a417e871d1071)) (q (w 0x26e157809a8e3b 0x69c0f683f106ae 0x19a40b8818b034a 0xfc2157c49d047e) (w 0x189c30580e90182 0x20a604c815102b2 0x20ae32182910a19 0x1ccc164825d0316))))) (q (q (q (q (w 0xfa432b84a10cde 0x19a40b880c107e2 0x31c14b849d047e 0x21164148099014a) (w 0x26407780070185 0x7dc3fc484d908a 0x130613b84c10ff3 0x197c33585030ca5)) (q (w 0x21460b984370876 0xfbc043835f0831 0x19ac11e812b0252 0x1d3c27385250b0e) (w 0x12841d0866f0aee 0x7540fb86570cb6 0x9e40cf88510972 0x193c0eb80030982))) (q (q (w 0xa5c24e823f0cce 0x13c41618829014a 0x21341f880210052 0x20ac422860b0132) (w 0xe06380a51052 0x1fc2043c32b0ef5 0x197c321866b0522 0x194a094c43b086a)) (q (w 0x196c1258129010e 0xa5c11f825f056e 0x1f6a043c003093a 0x69c1f8874506ae) (w 0x97c0b8803b033e 0x63c24e8297047e 0x11bc41c41298f5e 0x1ca42968755099e)))) (q (q (q (w 0xbfc2a4854b0a9e 0x4a432182910452 0x139c399866b04f2 0x21c32b84a10cde) (w 0x1ce415b865b02ca 0x19a40b8800304be 0xe14b849d047e 0x19bc069874d0c4d)) (q (w 0x2940ac84a101e6 0x12742ae823f0202 0xc10782c70c16 0x195c0b88669052e) (w 0x7dc42881d50086 0x157415381ed03fa 0xc0b8820f0cd2 0xb3c3da4087852e))) (q (q (w 0xb1c3058159056e 0x21c32182910aba 0xa5c001820f0cd2 0x147407c408782e2) (w 0x294029886f0a62 0x1c7433540f38522 0x104c0798653086a 0x7fc3a940f38522)) (q (w 0x2e40f685b307e2 0x189c30585cb05c6 0x5340a8815902c2 0x190a094c66902e2) (w 0x160a079c1c701e6 0x71e148804f044e 0x108c17e859b10cd 0x75e32f82290896)))))))) (q (q (q (q (q (q (q (w 0x196c33784a10001 0xa440eb866b09ce 0xb3c09480f30972 0x97413e82af0c86) (w 0x8fc043825f09e2 0x157414b820f093a 0x129433140038006 0x19aa079c429010f)) (q (w 0x195c32980f3100a 0x5cc12584bb0756 0xc2f48297093a 0xc40385e88253) (w 0x75e09484e70cd6 0x164c32f844b07f1 0x104c0b985470b0e 0x10bc04341fd870e))) (q (q (w 0x12f432b81fd0ca6 0x4a4273866b03ae 0x1ea43138297093a 0xe32d80030bd2) (w 0x195a094c30f07f5 0xe001866f0942 0x75e0d280e504f9 0x860c7802103a1)) (q (w 0xc32584a90cad 0x7f627384b88007 0x145a0ffc38907dd 0x112c43342af8346) (w 0xdcc193435f8cbe 0x432237c40d07e3 0x1f3a260c0e500b2 0x145e0018647051a)))) (q (q (q (w 0x422296c48d0819 0x10c4043453188ba 0x190c29d865e810f 0x12fc07980870cd6) (w 0xc32382bf02ea 0x14ee14d84bc81e7 0x117425c848d0211 0x3ca2a3c4e70852)) (q (w 0x145c26c85e90756 0x69c2a0810904f2 0x190c2e08653010e 0xafc04587a50b1a) (w 0x5d424684910cbe 0x192c001864702e6 0x19bc2a3866b0952 0x21e25286630942))) (q (q (w 0x17a421085390ca5 0x15042af851706be 0x1e9432185c10b76 0x19ac0ba865f0116) (w 0xafc25286630a8e 0x191c250866f010e 0x22c32f40878006 0x190c001864702ea)) (q (w 0x12a432580870536 0x1c7c029865281e7 0x34c0a8831b066e 0xf1431387e703f6) (w 0x1374176826d0e66 0x14084849309be 0x19ac273842908ba 0x198c334817101e6))))) (q (q (q (q (w 0xa04250866f094a 0xa742f4829b0c86 0x16254864b010e 0x197c22e808b0cd5) (w 0x1424684af0212 0x19bc043829b0c86 0x1294250864b0cc6 0xc32381750952)) (q (w 0x1621485308007 0x17ca001c0030cad 0xa5c1f440878606 0x3ce21682ae8117) (w 0x14820b8c2990981 0x5840e3417382be 0x71e112826a82eb 0xae19f802b087d))) (q (q (w 0x12e2135c003062d 0x1e0412b426d8536 0xc0e14b84ba855f 0x13aa18bc43704d9) (w 0x21ea19bc3870896 0xa7c11b435f8dfa 0x1640d281d0846f 0x52c0b4812287d3)) (q (w 0x20741cf41238292 0xf220a5c7290e9e 0xf5c41a43c9817e 0x18d41e7864087af) (w 0x118c20843d787ae 0x10fe269849a885b 0xea2257c46309c9 0x8fc28244c18e86)))) (q (q (q (w 0x137600184fa89a7 0x13da27dc0031025 0xc3cf44f78006 0x145e00188368a0b) (w 0x2202290c0030ed9 0xc06445318006 0xe00188148193 0xb22c1c4310df1)) (q (w 0x10ec29d459b8516 0x17a61c386d28b97 0x9f22f9c4310a75 0x1c40ea460b8e62) (w 0x11ac24246278876 0x12161e7883c88d7 0x16b2321c3c71079 0x1bcc00a800d0022))) (q (q (w 0x74c01181ce8c8f 0x193e0bc882c8c97 0x2082329c295041d 0xf1c42046578526) (w 0x67c3b1465b879a 0xa6c13f827b0cbf 0x9fc32f86bc8cc7 0x199e3bf82528cbf)) (q (w 0x94a334c73309c9 0xa240004253857a 0xde01b83268513 0x110c206803f0815) (w 0x2f4301403f888a 0x9e42cb827a8cd7 0x19be18f832e8b2f 0x1bca38ec0010d35)))))) (q (q (q (q (q (w 0x110c218871f8a6e 0x10a438f4743888a 0x110c0f187430476 0x18f20f1c44503d2) (w 0xf141e884e505da 0x1b4211dc443088e 0x188231ec4450886 0x59434d825b0cd6)) (q (w 0x38c13f466b82be 0x8fc13c46d18532 0x1c1425286e88e3f 0x1ba20f1c1e30e87) (w 0x1a6a3b1c70f0942 0x1dee24e876d9022 0x1ac23c0c75d05ed 0x38c178479f8946))) (q (q (w 0x1940c781d085e3 0x98405e82cc8f6b 0x124413c425d84ba 0x1f9e40886028f9f) (w 0xdc23f8c49f0e09 0x14821b8c6e9079e 0xc3c3eb48058582 0x201e0b282fc8faf)) (q (w 0x712409c44b0df9 0x129c358481580a6 0x20a625486e8903b 0x1c12415c4a70e09) (w 0x93c17f482d894a 0x5940578794849f 0x120c38582bf0de6 0x1a6c220844303c6)))) (q (q (q (w 0x1a0c14e86030496 0x6ba3cac6fd0536 0x7a4221840d007e 0xa943f3403f888a) (w 0x20aa0d7c2a10d36 0x1e5435881af007e 0xeac18786da807f 0x10544088603077e)) (q (w 0x1854341863d0e0a 0x92c34d84bf057e 0x78c241870b0dfa 0x20a435884410886) (w 0xb9436d41af807e 0xafc22586030756 0x127434d86fd051a 0x78c241870b0972))) (q (q (w 0xfc25f84410886 0x1f4c37e403f835e 0x1ba436d8387063e 0x14dc38280930756) (w 0x139c38584450886 0xbd437e41af807e 0x7a625e83ab0db6 0x111422185371055)) (q (w 0xc34038833e8907 0xb941df86830db6 0xca422584150c2a 0x1244255838d0dfa) (w 0x294382835103d2 0x1ac415f803f101e 0x111422185370906 0x1a6c01f84e70e16))))) (q (q (q (q (w 0x5fc31341e9835e 0xc3c2af86db05e6 0x105426783bf0b76 0x1bf415f81e30896) (w 0x6bc34d81e90b36 0x1c1401f84e70e16 0x1d8c22284430a6e 0x7a614e881c835f)) (q (w 0x110c29b8705035e 0x7520d7c6f3088a 0x1784179806f02fe 0x16ec36d838b0abe) (w 0x1a0c267833709d6 0x1c140f1844b0f92 0x1c2c22284430212 0xfc379816509ce))) (q (q (w 0xb9637e81af0c06 0x1d54374823b07d5 0x20aa11dc4cf0b7e 0xd4622284430212) (w 0x97c1c6c0b90739 0xd44358823f0936 0xadc2228355088e 0x1db417282c30c42)) (q (w 0x8ea172c1af0c06 0x112c0d7860302ca 0xfc37984e70e16 0x134c1c68620807f) (w 0x126c01f82b70586 0x1a0c34d823f0dfa 0xa1c148828d0d62 0x11141aa844705ca)))) (q (q (q (w 0x1fc201fc1af0c06 0x1c3c22284430a6e 0x1dec379803f0477 0x207201fc1af0c06) (w 0x424382803f052e 0x180c3b684450886 0xfe379823b035e 0x4261fb884f065d)) (q (w 0xe1c209831f061e 0x1ba437e86db0e16 0x10c438288130de6 0x1a0c21b870b0876) (w 0x10a43a141af807e 0xbfa11dc03f0e16 0x10bc41641d983b2 0x1c72146c6e9007e))) (q (q (w 0xb9637e82910fda 0xfc209844b108d 0x1b6c1c381af0452 0x19aa197c23b051a) (w 0x1f3415b82bf02fe 0x11e42d18729099e 0x8a401f84130896 0xa3436d8387035e)) (q (w 0x6be37e832f0476 0xbfa11dc2b709f1 0x202440141db83b6 0x6be0d786f2851b) (w 0x42a886b70d35 0x1f041f6831f0b22 0xf14140841302ca 0x10a438282cf027e))))))) (q (q (q (q (q (w 0x78c220848706f6 0x6bc259870f09be 0x15bc0298443088e 0xfc38584370d06) (w 0x7a4301413f8de6 0x1c2c2148705027e 0x1db209fc03f035e 0x1ac20f4c1af0542)) (q (w 0xe9434d84a9052e 0x7a434186fd05ca 0x1bcc0d78281027e 0x1dfc2ea86fc83d3) (w 0x8a415f82f70a92 0xa9415186830d36 0xb3c09f81e90c06 0x110c223870f09be))) (q (q (w 0xfc0d784b30502 0x104c0b28370827f 0x12cc221848706f6 0x14c0f18441035e) (w 0x1a0c21487050c06 0xfc2b7870b086e 0x1fc20f1c6f3027e 0xfe09f803f0862)) (q (w 0xe9434d82970f3d 0x4fc0d782810dfa 0xfe0f1803f0d06 0xfc14e88290d61) (w 0x13dc298403f835e 0x6be0298334827f 0x78e06680d709b9 0x135a0f4c3c70689)))) (q (q (q (w 0x59c3b242e5848e 0x18b43a6869e85ef 0x9f40bc873c865f 0xcd601f8295047e) (w 0x1ce40d680b70b59 0x8fc19a827d0ffe 0xcd637886f7052a 0xd4635287a90c65)) (q (w 0x103a1aac29504f9 0x8fc1aa41ad835a 0x10603e804086e3 0x145a128c2bb04a1) (w 0x9e215dc2d305ba 0xcc2169c17b02f2 0x7b2024c3210092 0xfc2e641ed807e))) (q (q (w 0xcc601f87b28643 0x1202163c03f058d 0xfc2d9438d807e 0x110601f87328827) (w 0x1cf2221c03f0e45 0xfc35e4445807e 0x3601f800c888f 0x52008c03f0021)) (q (w 0xfc0484015807e 0x120601f84e28123 0x19a2241c03f0cc5 0xfc3274487807e) (w 0xfe01f865e8967 0x189226bc0e904fd 0x137e30986090f52 0x1412271c22908f1))))) (q (q (q (w 0x542c044f985ae 0xbb401f456f801a 0x125c27045b381c6 0x173607182ed0e9a) (w 0x1d3439384f50291 0x5c60b880e305da 0x5c227ac2ef03d9 0x5dc130417182d2)) (q (w 0x2c42f745e182f6 0x17f20a2c1450bca 0x12ba301c695015e 0x5b42e342ef85de) (w 0x5bc2e444af82d2 0xff2257c4af0c12 0xc7c08443fd8896 0xc7e0d283548213))) (w 0xd5605a80bb0b59 0x8be117823503d9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6678158251129471049753),(1,14647012062339038109700),(2,140203907670242),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,70124486754712069675851909),(18,7969880750134456926341),(21,8560262138234951344264),(22,11274756136),(23,1144046262788169902),(24,84929621543246900267909127),(27,113263121064073),(28,113260906135695),(31,631406850801201707510618407062),(32,59847953106111429574983815),(36,99135754523020228232028167),(49,127006949040225),(51,65289410679069454651039877),(57,786487),(65,131401304367238),(66,11275640973),(67,548888),(68,67102393548584484380786833),(69,104465887043719),(72,5192928280801425499380662037373073),(73,127557845819545),(75,62870636594536924620849285),(77,73752813785104041485967507),(100,983009018435187404163063734297),(101,8523224525002509770911),(104,2066283051829241782292),(106,15435743287),(109,22817251353),(120,3874271172373993005088),(121,1085494517078286505),(128,73751522481490385890934932),(132,267426484357436310317410361412),(133,18740416487087378012569622),(135,12416393268),(140,15436079190),(144,9224371956933029240979),(145,4503234731298638596562915014361230),(148,1603338648727134244),(152,7248584777),(153,508960089106251808),(156,519992549275512371202573369491),(157,1585320400316006417),(159,262463237744567271133242507268),(161,7584129097),(162,98966516727829),(165,3416141),(173,3449113),(184,5172564149925958638748282758832276),(185,53330475155485),(186,279245718563225617),(192,12986944721041146249247),(195,10773132750418941878276),(196,10773348927599370608644),(200,92364748529701),(201,73751264213560905136504964),(202,98967590576260),(204,7010591510958326538409),(214,8560329705973257527431),(215,99135754491495030840434713),(216,1035923583082487942),(217,1035927981531652230),(220,25502253109),(224,122608969900183),(225,2109509262572796326225276819390472),(227,62126165434400),(228,1441240395605835832),(235,6789226075724801319047),(236,3579091721653733163040),(237,18135953545746069068087304),(241,15089828501747556081668),(243,468429891482976276),(244,1010191112170186332089059213378),(246,102266259734690),(247,1711543784019697696),(248,2109509262572796317218077564633096),(252,28723519589),(253,9445818464106941382829),(254,1148552061573202104),(255,1585320400047570961),(256,1035925232349929606),(263,828762948898250902),(266,7047444454062500708488),(268,131957436235919),(271,186923755315220),(279,1085469776657326242),(283,73751411787513494880100505),(285,824258249155215421),(293,140753059111093),(295,96716131843223760459268117),(296,1387141124581662756),(297,169328549208093),(301,846777897163456660),(302,604170961011094722933144453273),(306,7416352313389977116820),(308,633902378359568160581247025326),(309,247610980104290664207699984388),(310,1153055660596191401),(313,12214599767),(324,6678158251129403940889),(326,25569304649),(340,4169401049957945049117),(341,9261364506127960023208),(342,1099005865917612185),(343,12580949705037439074324),(344,1099002567986733211),(345,53332152852511),(346,75564874335441879278280861),(349,1783483730783207455),(355,851279847053607069),(357,855784546461016217),(361,104465954168995),(362,7969822190145161560199),(367,4169450606049741996068),(368,314466089897960451398019842079),(370,63475357754257671850197139),(375,9408965504507206557855),(376,76773837039535257325609111),(377,13134590746619634556964),(378,62129185562684),(379,11806353090426586865681),(385,1153055659522449589),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(395,1153055661200171177),(396,13691822212),(399,55315034770457620273873031),(400,8523251547150365327510),(403,113263121064070),(404,126457663250566),(407,455617249454896900188559278110),(408,604170356511291418674172444820),(409,2292152467645739126040792869838868),(410,604170054205923431333189435488),(411,4169419077551936471072),(416,8560262142083443769477),(418,15053020595190753755202),(420,923326993851793540),(422,932334193106534532),(424,77076400513297743734030366),(425,986377388634980484),(426,707149264137011296),(427,1884387),(428,486445941139210260),(429,22817677389),(431,119860593524836),(432,1044962122310688903),(434,9445818464106941358256),(436,15975132591953740505093),(440,824258248752439446),(442,89620802109591),(450,1098981675520925859),(454,9445818464106941382860),(458,18135953545746069336563734),(461,711649014467035166),(462,14631461010),(466,508962286988599337),(471,8523224525002509721750),(472,1130534363924848806),(473,11806186453940832567313),(476,17047142487),(477,819740897712480277),(479,508963939276062773),(480,689133764974657566),(481,139650795937950),(484,65288783476248604302254213),(489,1076461478293684399),(491,139648580722783),(493,111225344855152483302244369),(498,53199193175658590463164552),(499,9002857885867424587923),(500,70124486763719268796407943),(504,131405062922374),(510,13134590744420476813348),(512,10330613560679451508756),(513,86871620378757),(515,9039760381213090955316),(516,9039733349718648340532),(521,105015844151461),(524,15089778950056423038980),(533,1148550411701649592),(534,9408884439712303276198),(543,77682892848727232232439986),(544,1148522920622260386),(545,628947291221195749402011156628),(546,77075810226509984157679766),(547,77075810226508334890238102),(548,100066832883737),(551,70126220951332925597876358),(552,8560262142083645120710),(554,18740416455553383655456788),(555,3121509),(557,1265545583910060064),(563,1080995317645164718),(564,1144046262788145326),(565,5152328797761643523430703074508974),(567,70126220951334026250338438),(571,34156213156237183216386080),(576,633902377326298265033976938658),(577,7010587001310781128854),(578,572010484828733460),(579,77078245444448234050519202),(581,9408969982265559056532),(586,4169450606599229145105),(599,725163654659670032),(601,1040433780048076967),(608,1589822351347335190),(611,139654822838458),(617,9002857885317668872340),(618,1144006670839177256),(619,7010591510957521100935),(621,22817447965),(622,1842008532686258180),(623,54709649410832983379918876),(625,13577312604388730732585),(629,486442091439161376),(630,2793532),(631,100065759387672),(632,103366375415941),(633,6715326459403781218327),(634,9408699767386824523935),(635,1823994134176776196),(636,14905446627756328017964),(637,1787965337157812228),(638,3416132),(639,896317493198864519),(640,846777897162416149),(641,62129185562660),(642,1819512527466643500),(643,97020466474680590499446801),(644,14942340130748496445506),(645,11843061914494528831496),(646,252219172996694036),(647,2400525),(648,1153055661200564408),(649,1148550411634589793),(650,53332622442525),(651,1783483730447679532),(652,571990141783433248),(654,3514649),(655,3547417),(656,262470492037476332793191841836),(657,1144046262788087982),(658,3547421),(659,53331683090461),(662,1103512766160625830),(663,3481897),(664,1819512527466668073),(665,3547433),(666,905316444572688532),(667,1071984270166999137),(668,134153908854937),(669,1099005866924236969),(670,12080046132),(672,3547445),(673,14564261913),(674,756685010740740136),(675,140203907670200),(680,3547457),(681,80273342496868),(682,824256600089026713),(683,2150183033198643116711202311913476),(685,3449161),(686,104465887043734),(687,3449189),(689,900800198816596040),(690,69822882502617717389164677),(691,126455112196136),(692,1143994578694602878),(693,1080944183911415920),(694,3113067),(695,8043708269823003770934),(696,569509848836932697064733999257),(698,100066027610166),(700,12080300057),(702,80273342496854),(703,65289410679057909577621637),(704,819735405523927094),(705,128104446869604),(710,508962288129507364),(711,1035908187637710950),(713,3416421),(714,3481957),(715,69520245219352135872135336),(717,11274756149),(718,732891939054749636707565772838),(719,684627416702812184),(720,109963377156150),(722,3481969),(723,8523251547150365376687),(726,80273342496864),(727,1153049061378949272),(728,810728206269186100),(729,631405037375529256173798940825),(730,55616491367525793297211525),(731,52896666541324006669254792),(732,3691814546196360548097185681571974),(737,657604719426961424),(741,1098997069824581801),(742,77380661294714143680749721),(743,846776247694598292),(746,11363649245956555579433),(747,508966138500743216),(752,1098979476296196244),(753,1153061708313157822),(756,900782054391332945),(761,1099005317168423081),(762,73751264213560905136504969),(768,13134536684180303421481),(769,98966247866389),(773,71939646596753318401589398),(774,15385039454025237831721),(778,4169419057209830449193),(788,1022418282630906004),(792,9371635123209427206198),(801,436899197472735252),(803,119860593524832),(805,8560118009301034123397),(808,8560329705973257527465),(809,824258249356419222),(811,9002857885317668872356),(813,119687567288493311217205314),(819,1878034033720860701),(823,99135754595085519656919108),(827,604170356511291427470735278228),(832,1148552061573071049),(838,1080968925809049744),(848,1491011),(849,574459795457743817084587016324),(860,12080873533),(863,15435858007),(864,8486403092793753395252),(866,139651399532613),(868,73751264213560905203613829),(869,1884260),(870,6752319063033396625460),(872,7010586999661312336025),(905,508960089106022420),(906,2892057),(907,8523224525002509566087),(908,855785096552554646),(909,6936804533563372576901),(911,855785096552554662),(912,12618009843414641926169),(914,3383639),(915,55616823417926319323906193),(916,3416445),(917,3121505),(918,59380138229792),(919,176478126473248),(920,1071984270166614182),(922,56826191963905616159858828),(923,7248248852),(924,9002839869819446468756),(925,4503234731298564917676309767921806),(927,119303454654488),(928,3121473),(930,621503028255454755554388623508),(931,9408668240539762811030),(932,77077544224957611793178774),(933,1153040265353035945),(934,9408668240540568117398),(935,3416405),(936,2892117),(937,6494006103054195196039),(938,3514721),(939,193520556818463),(940,1445708813008764960),(941,139650191573079),(942,2629941),(943,3449173),(944,101715093651496),(947,57429843203460139597349006),(948,977380085454143540),(949,434205),(951,6789226075724801294471),(952,10201587736),(953,1153055661200564440),(954,77078245219249011094184093),(955,855785096552300691),(956,1103483076057809046),(958,4169419058309610471456),(960,1391646373744934960),(961,119307279974472),(962,1144046262788145329),(963,72241878047170969931948228),(964,468429891147431956),(965,187473242751008),(966,8781695141206178586793),(967,7010591510958125162646),(968,126454307012669),(969,17046896664),(971,3514709),(972,140753059094697),(973,1044936279962443912),(974,7416419872882348327024),(976,8523301086745796616327),(977,109961632350269),(978,208914793406524),(979,92364748562485),(980,1148518522441425049),(981,62870046267194771252543621),(982,103366375415972),(983,100617461989524),(984,101708449873944),(986,70124486754712069675884677),(987,1585329197751541785),(988,139652943691931),(989,76774132205442189797539982),(990,86871619936289),(991,257520848090832965900827885576),(993,1099005317168431273),(994,17248944255),(995,486421748863336480),(996,4169419057209830350880),(997,53332622671904),(998,1878060425221546020),(999,1103486374659940518),(1000,70126220762165797121491079),(1001,508962288599375942),(1002,10200997912),(1003,13134550210372683866153),(1004,31435650338658765123092488),(1005,9224471039420614762643),(1006,12215287860),(1007,508962288129450025),(1008,1148555905367113890),(1009,70126220762173494038659208),(1010,187473242865696),(1012,1153040265353027753),(1013,53332622385172),(1015,131953610039350),(1017,2287666511907509272608),(1018,12214853718),(1019,1585329197751541792),(1020,57128534157826009028796549),(1021,100067638435892),(1022,100067638190105),(1023,73751264213560905472090245),(1024,12214853686),(1025,22817841225),(1026,262470492037476332793393266734),(1027,11806353090426586923033),(1029,3121172),(1030,2531348),(1031,491540),(1032,434201),(1034,732891938021731965830582009881),(1035,12080635956),(1036,109963242938420),(1037,131954817998920),(1039,123314603042287727034376258),(1040,9002857885867559002276),(1041,6641476438213530296372),(1042,1585320401255530527),(1043,436893147877081117),(1047,99136086609449551411879961),(1048,11806425146921113165856),(1049,65288783377167763232702612),(1053,884756),(1054,53332622442516),(1055,97318054699140),(1056,14610298737421724516418),(1057,2080950),(1059,34156139369260888378179616),(1060,31435650338658765257605152),(1061,4169419077551936552992),(1065,435807185773826451725500874887),(1066,1585329197751574560),(1070,53332622671903),(1072,3416124),(1073,2629692),(1076,84627500849882925092773910),(1078,69825498357791),(1080,25502294117),(1082,3113019),(1083,10330428905398617710597),(1084,1441184320109936671),(1089,119860593524822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48a0b8c29902e1 0x7b2091c467069e 0xfa304c2e905c6 0x62c32b403f8882) (w 0x5400880168c43 0xf7c1344627801a 0x1d1c2e68497034e 0x17c2134c2ed0e9a)) (q (w 0x5fc1fc43bb8776 0x2e4060859e87f3 0x8fc18f463d8bca 0x18cc4018638863f) (w 0x195e01981cc8c9f 0x15ba32fc247075d 0x8fc1d7456f8022 0xebc24c86508cc7))) (q (q (w 0x10cc32846698866 0x69c13c466b8b1e 0x135e0d284d68d07 0x16b2117c22f03a5) (w 0x137234dc0e701d2 0x158a26ec0a7015a 0x8ba335c30b0cd6 0x19a41d78339048a)) (q (w 0x1992117c439034e 0x19da21cc17b075e 0x1ebc3244669847e 0x38c198467782ee) (w 0x19dc3498637093a 0xb1c30481988663 0x8fc24e825f0e72 0x10c4237840e8333)))) (q (q (q (w 0x664055861a88df 0xcc434986370bf6 0xf641e780a50cee 0xbac1eb86f68663) (w 0x97c163819f04f2 0x66611f849d0332 0x119a1ecc4a50d2d 0x126c272839d069e)) (q (w 0x1ade0d383d88d63 0x1a7c31682ed04f2 0xcac23783d88d7b 0x8340fa81ec8db7) (w 0x10ec034864b03a2 0x126413a86db0d1e 0x9d612385b1048a 0x1744115838b08ed))) (q (q (w 0x119c10c834f0e76 0x9d43a3878f034e 0x139427384590d3a 0x59435e849709c2) (w 0x5c417685ef09ae 0x1a7c34983d10c5a 0x5c61e286770332 0x9e40e681f70881)) (q (w 0x189405586068333 0x99c221863104eb 0x1f6c358434f814a 0x139c1e981a706ae) (w 0x110424084870cd2 0x63c1a7848b088a 0x8fc24e87af0e72 0x48a233c3c5014a))))) (q (q (q (q (w 0x125c12384e50106 0x78439384e7034e 0x1734368827b0f1e 0xbb42d984d701c6) (w 0x51434983d10c5a 0xcc40b884670d3e 0x20e0528677078a 0x10c0b388190f7d)) (q (w 0x5a4393810d0ba2 0x5943e543318d1e 0xbac31886070dee 0xb1c0cf820f04f2) (w 0x1ebc12f818f056e 0x119e11f8267093a 0xd5c24d809f0611 0x22c13c81a708ef))) (q (q (w 0xd3c24584450882 0x12743d78739031e 0xd3e052823f08ce 0x120634b85470d39) (w 0x161c39484a510e2 0x1a54071862d0eae 0x122c1d783d88917 0xe7a245c69f0922)) (q (w 0x13862c3874f1032 0x38c2d9c62d0eae 0x208c19846b18a72 0x1a52198c68f0e4e) (w 0x16ca35ec6c11096 0x122c29c86b10662 0x1942198c693014a 0x12941d486970636)))) (q (q (q (w 0x31c069832e8b67 0xe7c40c843b0b66 0x161c2c2874f0e4a 0xcbe246849107d6) (w 0x10dc21886bd0d39 0x1a4c34783ad097a 0x1ca443886948d7b 0x1a74360c3eb0b0e)) (q (w 0x1af421d84b909ce 0xcc42f78165065e 0x12841a7869f0d26 0xcbe05286770106) (w 0x122c1f5853909c1 0x18440a2869302be 0x20c250834f065e 0x1882041c0a50cee))) (q (q (w 0x5161748609058e 0x15a2174c2c3101d 0x37c07282eb0942 0x63c0cf820f04f2) (w 0x8dc33b87af058e 0x8de24e823f017a 0x3aa197c1650909 0x9e40a2820b0cae)) (q (w 0x127411f82c7033e 0x19dc0b88466828b 0x2e412c81448663 0x126c0cf87e0828b) (w 0x15a4185830904f2 0x13a21a7c0e90c12 0xcf425c81d308fe 0x1e2436f830d0876)))))) (q (q (q (q (q (w 0xcc220870103ce 0x3ac04581a509fe 0x1eb40bf818b069e 0x2e424e823f028a) (w 0xbb416941458182 0x5160a2867106ea 0x15a43d6818b0889 0x9f40bc81a5058e)) (q (w 0x2e40608145041e 0x20c11b84a10662 0x8fc0804145847e 0x11da11bc145093a) (w 0xcc60cf81a70e8a 0x63c11b808b04f2 0x127411f87af04be 0x5e1748016846f))) (q (q (w 0xcf604c80e5017e 0x9de13b87f90c11 0x69c174849f0c3d 0x13c4201827704f2) (w 0x8dc04c833d0186 0x8de0a2823f0106 0x178416982f10185 0x4c00581e503d6)) (q (w 0x13440a2849d046e 0x2fc05b8016846f 0x1794197861a802f 0x694221801705d2) (w 0x134411b827d02f2 0x51424e823f0106 0xcc424e8668802f 0x63c11f849d04be)))) (q (q (q (w 0x79c36f42378f5e 0x104c38081d30876 0x69401982a70882 0x1ce40bf82370116) (w 0x8fc33b87af04be 0x6642b44033893a 0x26411f80bf01fa 0x9dc07540fd84b2)) (q (w 0x3f604c80fd0186 0x1eb42b4818b0881 0x8fc13c80fd09e2 0x12942c740fd8132) (w 0x8de25287088333 0x20c12cc2b7101d 0x9dc278819884ef 0xcc04c80fd034e))) (q (q (w 0x3f60418145002e 0x26400380e50185 0x7ac16683848187 0xcc06180fd03be) (w 0x5c0a2849d0106 0x7b404d85688067 0x1eb40c58357007e 0x694080825909e2)) (q (w 0x1574107827d02f2 0x51400b80330cc6 0x5e11f8083093a 0x1c942c287570d25) (w 0x129434b84310b66 0x123420382ed0c5a 0x17ba019c69f04ce 0x1a4c35886c102ca))))) (q (q (q (q (w 0x129434b85470d3a 0x12840b8869f0066 0x5c35b80c7002e 0xeb401485648067) (w 0x2ec075403f818a 0x10c432884ff060e 0x101c17684a50d2e 0x1924133848d0922)) (q (w 0x3fc01f409b8132 0xf6404c8431097a 0x5c250869f0136 0xce00b86b70066) (w 0x8d4117803703a5 0x85c291837303da 0x10c43988651097a 0x9f4122849904fe))) (q (q (w 0x1cc426c826c806f 0x128434f83d90862 0x99c13e827f0812 0x5c35b8033002e) (w 0xcc17486108067 0x12e200bc0170106 0xa6c00b40338862 0xfe14684cc802f)) (q (w 0x1f843ba40838586 0x118c1d8409b83da 0x2ee0d1843305de 0x1e2a061c16703fd) (w 0x214a062c803070e 0x10cc3e8405780ae 0x3fe06e858081fb 0x2f412d82b7007d)))) (q (q (q (w 0x4040bf83fa8203 0x40640185730b2a 0x168408080830c25 0x74a041c0170d4a) (w 0x1e5c0fc4101845a 0x20e2548082828b 0x5c62a980dd0c71 0x5c0ccc4a90d55)) (q (w 0xb1c12d40838106 0x13ec32d41a5817a 0x127429c808283f3 0x7fe3cb88028107) (w 0x1d44401422f8b32 0x1ab41c3810884b3 0x168435487ef0d66 0x160a084c4a90d4a))) (q (q (w 0x10dc2188109094a 0x127400b83ad097a 0x12a435241098106 0x3f602e80fc84ef) (w 0xa36041801709dd 0x96c120818b03d9 0xbbe16382cd84be 0x1e84192847d0821)) (q (w 0x8cc02b42f18352 0x7a642a81e880af 0x74c0d184a50d59 0x2941dd82ef045a) (w 0x174c037883b0c9a 0x1acc3f78165092a 0x127425c86b509ce 0xa3425082730876))))))) (q (q (q (q (q (q (w 0x12a400b80830212 0x20c00b87fa8107 0x11bc00381948107 0x12340e881d303ea) (w 0x8ce35181d28213 0xe8a0a2c145073d 0x116c07b40198032 0xcbe11082fc851b)) (q (w 0x5c3fd82a10105 0x34c3a6863e802f 0xeac3a54083818e 0x1e5c2df81b88663) (w 0xdac194433d89b6 0xda194c33f0686 0x12441d7434f834e 0x69c237434f869e))) (q (q (w 0xdae304848286af 0x1bda07fc0e101fd 0x128432043758942 0xec61ba83d710ba) (w 0x139c1d880e30771 0xfe21d8c017057e 0x16ec21887e30abe 0x112c25287a50de2)) (q (w 0x1bbc2d686f500ca 0x10261528017057e 0x116e218843b0db1 0x1f8a233c3d110b9) (w 0xfc22d844b07f2 0x116e26685bb0abe 0xe6c31d80650c72 0x102425284670c7e)))) (q (q (q (w 0xafc07180e501be 0x10261d882a5002e 0x29435282650c25 0x1fbc01f833d1076) (w 0x119c25486ab0c5e 0xafc1d8840904e6 0xd3c38443b1802e 0x102625084a50ce2)) (q (w 0x44c248876f06a9 0x1b5439f80710a72 0xee415284088227 0x136439843558762) (w 0x9fe0d383af04fe 0xbd415280ef0225 0x1bd4225833d0c36 0x139c00b82bf0dde))) (q (q (w 0x185c0b481148227 0x206c3a3833d0396 0xa9421d84b10c66 0x1cac3ab41cb89ce) (w 0x206c17ac3d10372 0x72e273843b0396 0x187a1dcc3d10ead 0x9fc36c863b04ca)) (q (w 0x1b2a0e5c2a50396 0xcac187864f0e92 0xe7c1dc80a50396 0x1d7c3aa84db0742) (w 0x129426685bb0b7e 0xa9400b82bf0226 0x72e0b384948227 0x2942e9816f0a69))))) (q (q (q (q (w 0x20ec0e586a50c26 0x1acc3f7803f067a 0x44c13984a90d56 0xafc1d8835509ce) (w 0x20442fd4113802e 0x1712139c113002e 0x116c225806f0396 0x17dc273829b0c0a)) (q (w 0xfc30385ff0be2 0x17f425084a50952 0xafc08982731022 0x13fc1834113802e) (w 0x9fe218827e84e7 0xfba0d9c2090365 0x58e0b1833d8716 0x1ab21aac0d90a19))) (q (q (w 0x4221d8c4a50952 0xa6c0d3835706c2 0xa6c2188033091a 0x42625082368067) (w 0xee211bc2ed0595 0x1bc431d84fd0b0e 0xcc0848237094a 0x934195830f0b5e)) (q (w 0x124421b80170536 0x1b62084c113062e 0x9340198317894a 0x102625285fe86c3) (w 0xcc425086070a8e 0xa6c00b810906c2 0xcc36541098226 0x93408485fd0662)))) (q (q (q (w 0x426089829b002e 0xd8625281430e0d 0xbb4071878f04d1 0xacc25086330dbe) (w 0xcc1b086d50bee 0xa6c0898017049a 0x69c2ff41098212 0x181c17684a504f2)) (q (w 0x124415984a10bce 0x1d2c198826d0e7e 0x5c084832b0876 0x1afa084c29b0226) (w 0x4242fe83310066 0x44c14d8017049a 0x42440880168213 0x9a615283308213))) (q (q (w 0x9dc00b82bf007d 0xacc13484ee8567 0x5c40881990226 0x151c35a41098212) (w 0x5e40e741138d5a 0xce40e9419982ee 0xbf20e7c1a70ca2 0xf6a134c1670456)) (q (w 0xb4427c42b38456 0xcc614d834e85a3 0x12da1a7c0b10c49 0x113a1edc42f0756) (w 0xa3c01643f187e2 0x17b41d58678851f 0x116e038879a889f 0x158a231c4630819)))))) (q (q (q (q (q (w 0x3600a800d0022 0x460f684b308c5 0x13d200ac1590c35 0xf6c30342e785ce) (w 0x182419043db8dbe 0xa7407181148643 0x119e02280f688c7 0x5bc2bf86cd0229)) (q (w 0xcce0b2833288ef 0x76e029815903b5 0xe7223fc75905fd 0x198a050c0a1077a) (w 0x38c07f439d8526 0xef614c83e881ff 0x9aa1f4c29f0f69 0x10943eb426b8602))) (q (q (w 0x26e163809a8907 0xbba13fc29b04fd 0xe1416642ef8bc2 0xc061808556859b) (w 0x110a0e7c433039d 0xa2c1d243858bc2 0x15e0b58056874b 0x12fa219c2c50ccd)) (q (w 0xa6c2f844438756 0xa7425e4485854a 0x12560ac80f48917 0x12c60af81650bc9) (w 0x13e02781610519 0xa362f680ab0c1d 0x15a21a7c34f0d3d 0x117420644b381d2)))) (q (q (q (w 0x12de0bc817d0ce2 0x9e424c82450021 0x17ba270c1a70882 0x13be2cd802d0522) (w 0x13d60bd817904f9 0xdb404a43218642 0x9b204ac0810292 0x10e401b44f98862)) (q (w 0x69c1ff829b04fe 0xd5c01e8650806f 0x82c0f643578862 0xc2c18386508873) (w 0x18240c687e28aaf 0x3a4073855704de 0x119e06b846684df 0xde218803704d9))) (q (q (w 0x153c0e2c24f0389 0x3dc28d851d0a5e 0x109c0d7424f8452 0x14c213824e835f) (w 0x13ce06c84f2849f 0x7162a885330389 0x164441783a707d9 0x8a412781c50ac2)) (q (w 0x109c029838702ca 0xd1c1a583e2838b 0xe1c114847e849f 0xa6406f865e87c7) (w 0xf0e1e1868c88ff 0x52228dc7810ba9 0x1fc04a81410f72 0x5f40028664812b))))) (q (q (q (q (w 0x158611c81d28a5f 0xb421d4c3c50751 0x89617f82f9044a 0x78a17cc0550219) (w 0x39c25945638096 0x69c149871e8967 0x7160e283328aff 0xcce0af81670b8d)) (q (w 0x160e17f875d0ba9 0x13f22ccc15f057a 0xf940e645a1861e 0x1dc0c781a5045a) (w 0xa7c035816f0016 0x9fc3bc84b8839b 0x9fe0d384310536 0x79a14fc2910001))) (q (q (w 0x1a620f3c183084a 0x127418145af8372 0x16ce217840a8607 0x10aa2e3c44b0e59) (w 0x108c239442b886e 0x13fc19344738896 0xc9e206840f08be 0x3e222fc30f07ed)) (q (w 0x164428f80ad0032 0x19ba00cc5870e9e 0x21d428b44ff8836 0x1b4347460f83de) (w 0x26407546218ba2 0x10c4125803281d7 0xa6c21887e28067 0xd1c1b1846a8c67)))) (q (q (q (w 0xef4032855686c7 0x11fc14c81a703a2 0x9fe13f8330877b 0x972221c4350885) (w 0x5dc0bd81df093a 0x139c22141eb83d6 0x19b41d2866084bb 0x7ae15181ea8887)) (q (w 0x19c2235c4a50cb1 0x1964235852f0942 0x132e39484ca8a5f 0x11bc152843108b5) (w 0x5f60be8179001e 0x19940be84430a89 0x7ac2d8852f08d6 0x3c00580130bd6))) (q (q (w 0x161c2d0855282fb 0x1fdc007800b0026 0x8f20f5c17d02ca 0x6660e8819900de) (w 0x3c00580130af9 0x5dc0ef81988887 0x19220bcc1e502f2 0x5dc15b82bf0f5a)) (q (w 0x10ec14d81788333 0x154c0cc87c90c8a 0x4c23681eb0caa 0x16c20ccc00f0016) (w 0x10ec0bc82a11022 0x19542a987c90c8a 0x2c0b2846d03d6 0xd520efc013001e)))))))) (q (q (q (q (q (q (q (w 0x12741318443014a 0x77c15b82bf0c92 0x5dc0bd81990b02 0x3c005801302ca) (w 0x191421d81788017 0x5f400582810522 0x197423681eb0caa 0x89416082d08017)) (q (w 0x29c05684f6801f 0x102c10984688027 0xe942a94177881e 0xcfc037839882f3) (w 0x20442cf417b8676 0xd241a9800d0756 0x5ea0ccc00b069a 0x5e42a281990876))) (q (q (w 0x34183830508da 0x2c1a4834d06a6 0xc14236817a82f3 0xd4c006843b060e) (w 0x5ee0058349069a 0x29405582ef0c4d 0x68c0b282870a1a 0x19ac2c0840f01b2)) (q (w 0x5c2a984150b1e 0x5ec1d586470b3e 0xc2c150843b093a 0xd4c0068883060e) (w 0x16c40058349069a 0x12a4441417b82f2 0x2c1a98349069a 0x10bc21f84b88333)))) (q (q (q (w 0x29441d41df8b66 0xbcc0bf87af03cb 0xaac26381df0b1e 0x126c43885bb0abe) (w 0x6642c08297047e 0xc1c18585530896 0xd341a9800d0612 0x5e42d8800b0692)) (q (w 0x5e42d8849d02f6 0x5e6225835e801b 0xd340bc81310aa5 0x3400583530692) (w 0x4c61c387d2801b 0x5e614c849103ad 0x5ee05b80bf0af9 0x15f20ccc0e5063d))) (q (q (w 0x20c20ebc0df01ca 0x5640efc4cf0e82 0xc8c22841eb8586 0x203412a4225885e) (w 0x98e0b383b284ab 0x1fca155c4b304f9 0x1cbc13142d1857e 0x27409743058712)) (q (w 0xed4092409d8132 0xb0c0ae82fe824b 0x25410480408613 0x77a020c07d0f76) (w 0xaec17e40958d72 0xfd41f981bc8413 0x1ca40a584c904d6 0xbf4101874f073e))))) (q (q (q (q (w 0x16442a885330c1e 0x14c405381650522 0x1a2c3a783a10026 0x52e39488750d32) (w 0xfbc1f5835b0cb5 0x1a2c34884670296 0x59443b832b0d32 0x29c27d874f0522)) (q (w 0x1a2c34884670742 0x1d3c148816510ee 0x6f61e787ca8297 0x9ae1a1806f0ba1) (w 0x5dc1a3836f0449 0x1c5443441778b66 0x61405681f08577 0x1dcc2468004830b))) (q (q (w 0xc2e210869483e3 0x109c28181b70bad 0x14da0dbc44b070e 0x284158431f8bc6) (w 0xc2c20b84808143 0xf62158c0170d2a 0x123425e43238a8e 0x10bc25f433b8a6e)) (q (w 0x28e12480a28693 0x13ea1a6c3d50689 0x1a42026c04d008e 0x7d427043538646) (w 0x1f8c34f81d306ab 0xd6e32484a1034e 0x11da1b7c4a10d3d 0x7c180439980da)))) (q (q (q (w 0xc061cf83a1003f 0x624188801d0745 0x1860308096803b 0x201204bc3c70601) (w 0x21e440382ff05ba 0x132c2d1418982ca 0xb76225842108e2 0x87a17fc21708d1)) (q (w 0x7dc21c43018e9e 0x843d742a7854e 0x63c0d382930862 0xc460af85148043) (w 0xe8e03582a50ac1 0x11bc00380590465 0xeac25c8799091a 0xc940d640078862))) (q (q (w 0x8ce006856a835b 0x20c21d9c00b0cd9 0x39438b43b58a16 0x1ce4223838487ab) (w 0xa441da43f3847e 0x124c2618010876b 0xbe607082f88023 0xeca1fac11d028d)) (q (w 0x14bc1d9440b896e 0x2e005879c882f 0xe8a0f8c4e703e1 0xd9c1b143a3886e) (w 0x8961a3822486c7 0x13a1a3c5e107e5 0xa2c28d404f844e 0xfce145859886cf)))))) (q (q (q (q (q (w 0x7120edc29103b5 0x2ac28641c58522 0xc160b38304884f 0x183a025c04b0309) (w 0x15b400f41858ada 0x16ba00fc39f0742 0xb141574439887a 0x1a7c1a786250742)) (q (w 0x123414982ee855f 0x1f0a079c65101e6 0x1504129434f8542 0xaec3db42538b82) (w 0x12ea15dc29102ca 0xa6c341443d8546 0x2420180ed04de 0x79e05781e68013))) (q (q (w 0x9be11f82930d91 0xc9a165c2470595 0x15da21fc1a7039e 0xb1a1b4c1e306d2) (w 0x64c12f84030196 0xab621782ac8887 0xc7e273845d063d 0x12f2228c3ab08c5)) (q (w 0xf7c020445b852e 0xf7e0b682f88083 0x98415b817f05bd 0x1b8216fc44b04be) (w 0x118e0f38691053e 0xc3c02884250fb1 0xa7c2fc87830712 0xd32028c1670dc6)))) (q (q (q (w 0x1d543ab813b104a 0xbdc06784dd0a9e 0xa440b3804f02ea 0x1140188466809f) (w 0xc605684dd03c6 0xc41d083690a19 0x14c44038203040a 0x5941a285090a42)) (q (w 0xc61e383cd0522 0x16fc1f7835d0991 0x5943a787970b0e 0xe7c1898602819f) (w 0x33e07780cf0742 0x6ea09dc14b0d1d 0x4ec0298803003a 0x201c1f582030b0e))) (q (q (w 0x14a428285310cb6 0x7bc233801309f6 0x1a642a8851f0a66 0x33c14881650d16) (w 0x21d41d080ad014e 0x11cc04b40138d22 0x201c15d8521040e 0x144c2a7869d03de)) (q (w 0x14c423386970a3a 0x142427d84a503c6 0xf1c32d869f068a 0xfac1e283cf079a) (w 0x21d400985910b56 0xa440b2868b0d32 0xe8405680a7019e 0x7e41f540138d22))))) (q (q (q (q (w 0x16fc28f875508ce 0x29c05680130b82 0x59434586990742 0x4e06786910522) (w 0xe9c1a284dd01e9 0x21d401883cd078e 0x16fc0f7846707d6 0x1e5c2a8851f0b0e)) (q (w 0x33c00985770e9e 0xa440b2868b0d32 0x158c07c40138d22 0x114c3e3401d81ea) (w 0x7a2018c2230582 0x1a4a04bc3eb079a 0x1da41a440ad870e 0x1a4c14081b70d1e))) (q (q (w 0x1a4a067c1b509de 0x1d541dc40f5836e 0x11cc348862d0b52 0xcec2488459046e) (w 0x1a3c3b4842f055a 0x11b406784e901ea 0x13bc11486930502 0x33e1428689036a)) (q (w 0x1a5c07ac4a50d21 0x57c04a40cf819e 0x16842d140958c22 0x2b4225842308f2) (w 0x70a056c2290d1e 0x4c34940f98336 0x5120a5c5ef0277 0xe2c3108343061a)))) (q (q (q (w 0xdec0a583ab0d26 0x1a5c056842f0656 0x108c11485d6815b 0x5941f741458896) (w 0x5d606482088297 0xe62056c0ad0289 0x25425386890f62 0x174407780ad019e)) (q (w 0xe1c3b4868f0566 0x1a4c211844b09c6 0x17441cc87dc828b 0x33c04a868f0ed2) (w 0x1a4c0e586930896 0xfdc18784230896 0x112c0a285a30b26 0x129c3d840958846))) (q (q (w 0x25605680ef012a 0x14b2056c0f50159 0x33e218853b034e 0xcba0a2c37b04d5) (w 0x13427b8185001e 0x100407b80a7008e 0x161c2a8851f0e52 0x3e14387f70b22)) (q (w 0x11e264845708bd 0xc340a581630289 0x1a4c09d86730876 0xb3c14d8776809b) (w 0x31c06c82690d12 0x1a407b85b10ba2 0x594021805d00de 0x135c19440438d26))))))) (q (q (q (q (q (q (w 0x1a2414d82ed06b6 0x1c84254869f0c5a 0xc3419f831b0942 0x1a4c09d86730876) (w 0x33a02ec7250d22 0x105423a869708b2 0xe2c11586950896 0x1bc02185d10ffa)) (q (w 0x154428f85a500ba 0x1342c885850b16 0x19cc34880170d26 0xf3c07840438276) (w 0xa6c215869f0d2a 0x1a4400b869302ca 0x10c34e813b0ce6 0x10e40c86910ff6))) (q (q (w 0x69c27484d9080d 0x17cc019804d819e 0x1a5c0d786730536 0x1fdc2c4855b09fe) (w 0x10c348816504ce 0x1a7434983870656 0x1fa2019c6910ff6 0x99c14d85cb009a)) (q (w 0x17620a8016809b 0x13634b804d0ff5 0x19cc019868f00ba 0x1a54348869d0276) (w 0xf3c3f2839e8067 0x1f7414d842b0d3e 0x10c348869302ca 0x4c33940338066)))) (q (q (q (w 0x652019c6930066 0x74c0e881f50052 0xa621d802b00c6 0x97434e84150099) (w 0x17bc15288170d3e 0x1a5434880170066 0x1ec412e836e8057 0x1a54056869d0a7a)) (q (w 0x17bc348802b0ce6 0xc2c00b402b8066 0x1a52021c691002f 0x10c339804d812a) (w 0x205c34f83530d3a 0x1a3c01985ef0f62 0x1342f740438056 0x5c33940338066))) (q (q (w 0xac34786910066 0x1a740f883d8802f 0x10c251869f002e 0xb0c19b40178d22) (w 0x13434e402b82be 0xf4426083b88067 0x1ec419180328087 0xce34880ef0a7a)) (q (w 0xcc33987610561 0x1a3c34888170d3e 0x1361d680168067 0x145c11082d7100d) (w 0x71c00c800f0006 0x1ca443a85910aa2 0xe0b287f70b0e 0x2122007c0330099))))) (q (q (q (q (w 0x1a2200cc37d063a 0x192406380d904fe 0x17bc00986730d22 0x1a4c00b800f0756) (w 0x1592019c0f50d2e 0x135c07385b1031a 0xbb40d3827f09c2 0x19cc21d86490536)) (q (w 0x1a7c07a86970026 0x18b41d585ef0942 0x3c34880330086 0x1a443fd8693002e) (w 0x9e426c836e8067 0x1e34246849904da 0x1f7414d81a70ca2 0x3d434b80330636))) (q (q (w 0x17bc00986730876 0x5c00783ab0d22 0x324420400f8d26 0x14d42a881c88027) (w 0x1c426780290b82 0xafc30a86e10cf6 0x1b94156849d001e 0xeac371844b094e)) (q (w 0x133c1298618802f 0x1b8431a802904ca 0x1c4141801705b2 0x24c00782a5057e) (w 0x5e22583ab085e 0x5bc17e85070bb1 0xa541a34033829a 0x3840b8404d891e)))) (q (q (q (w 0x1042a9405d826e 0x47c08d81ed06be 0x19843b38149023a 0x1ec03c805d02d6) (w 0x1aac25187008083 0x1984034c60905ce 0x86c0468378812b 0x8ea046c70108ca)) (q (w 0x1ca436584cd0afe 0x20441f5800f0b0e 0x12a4355860902ca 0x1b8c1e280790cc2) (w 0x1542a940a78dde 0x5ac0a080410236 0x1dc05385fd00ba 0xedc05a80a28083))) (q (q (w 0x4f41af81ed0aa6 0x1984040807f00fa 0x17f402e807b00f2 0x10202ac077014e) (w 0x10603c8055012a 0x484124812d0569 0xd7c0f68553098a 0x1984040807f00fa)) (q (w 0x10403b807b00f2 0x1b8c250808c80ab 0xd7c2a9803d0076 0x52408f811b03da) (w 0x198402a814707ea 0x1dc03d807902d6 0x1284371403b8082 0x1e4034803a8083)))))) (q (q (q (q (q (w 0x20442fe403b8cc2 0x17600780b500ab 0x1aac034c4a90dc5 0x10438082ed00f7) (w 0x1ee073807a8083 0x17f403482cb0d55 0x1fc163800f1022 0x19840b5811b0282)) (q (w 0x4ba020c04100f6 0x46c020873500ba 0x8ca01dc03b02d6 0x7a020c193016e) (w 0xf34226874f0e52 0x7640ef8549078e 0x17c200fc2291062 0xd5c01b405d9022))) (q (q (w 0x1a64088604806f 0xce43c283550c65 0x194420681cf06e6 0x69c14d84310766) (w 0x9b426c84e880f7 0x14ec03d84990d06 0x13a203ec29b0862 0x18cc0e981f509c2)) (q (w 0x9b403e878d0672 0xa6c21883b30a76 0x136417f407d834e 0x103403d83730e96) (w 0x1f424687cf0ca2 0x1ee0d3829b0862 0x12342488357075d 0x126401b407d8536)))) (q (q (q (w 0xa6c26c803784f2 0x206218826d034e 0xde0d3829b006d 0x1ec03e83ad0a75) (w 0x9c3d5408d8862 0x3940e985570786 0x11fc0718103020a 0x12641d7808d077a)) (q (w 0x148c01783770ca2 0xecc040821705fe 0x10c429d81a70536 0xbe03d807d006e) (w 0x1ec03e84e904d9 0x128436f40818862 0x11fc1d6408d8da6 0x1f429d83b3060e))) (q (q (w 0xef204ac07b0862 0xbb404a8403031a 0xf42498081090e 0x1e34206860b0382) (w 0x1ec03e8037005e 0x10c41d9829b034e 0xde021862e805f 0xfa407f40438d4e)) (q (w 0x1f626083ea80f7 0x126c20284e5078a 0x26439c801105ce 0x3b40b28243013e) (w 0x1a9c021807b0be2 0xc6c150849d007a 0x222021c43100c6 0x10140f6823d0142))))) (q (q (q (q (w 0x1f41e284e50176 0x7440fa801105ce 0xecc1d6833903a6 0x17c40b286a70636) (w 0x18c150849d0d52 0xecc35480430862 0x4c41a84011805e 0xa8424e86ab055a)) (q (w 0x1aa418d81370022 0x1a9c01b802f0d66 0x13a401786a90636 0x10b2008c4310f32) (w 0x79417740378346 0x17c203dc0370087 0x16ec1d5875f01b6 0x184c01584cf0d4a))) (q (q (w 0x1aac225807b0aea 0xa8424e86b30d52 0x44274802f0862 0x172008c4310f32) (w 0x3c0a186a50756 0xbc35980110d56 0xae408800e8023 0x108402ec1090d4d)) (q (w 0x1ee01786b30d56 0x10c2ba83bb0e6d 0xa8439683c50176 0x13cc0b2800f093a) (w 0xeac35385f11022 0x1aac225807b0d4a 0xbc00886b30d52 0x17421086a48023)))) (q (q (q (w 0xac2f883ab0087 0x10c400884e90f32 0x4601786ab0d66 0xee40a6833d095d) (w 0x1d54014811709b6 0x16ec2df80710ebe 0x3c40881b90be2 0x112c21884bd093a)) (q (w 0xac24240298d56 0x1acc35380290542 0x10c01786a90022 0x4601786b30d56) (w 0x3e2014c3c70e59 0x14840f184dd008a 0xdfc41d8029103e 0x12c42382b90706))) (q (q (w 0xa60b280310f92 0x1abc35085f10452 0xbe22582810846 0xc607783a50f61) (w 0x1a9c018802f0d51 0x4433a86b30d56 0x1aa401486a6805f 0x108c35786a10896)) (q (w 0x19d422482290d56 0x3a014c6b30022 0xab424e8031874a 0x19d435581430d4a) (w 0x17c401786b30022 0x1c5c00640298052 0x8fc05f80b703ae 0x2940bf87ae805f))))))))) (q (q (q (q (q (q (q (q (w 0xc3c2c9830107fa 0x5fc15b858c8087 0xa5c24e87af04be 0x3a438b4045847e) (w 0xb1c27883e70466 0xa5c24e83b30196 0x11141c2404b847e 0x1ee250871080bb)) (q (w 0xc44311407d8dd6 0x1f422085a7058e 0x38c375863f07a2 0x13c405f87ff00ba) (w 0xecc30283d50082 0x8fc14b849d0dea 0x1f617585a680bb 0x1432040c2c704bd))) (q (q (w 0xecc163825f014a 0x22421386228113 0x1bd414881650106 0xa5c11f807d093a) (w 0x20e02e86850dd6 0x12ec125842f0759 0x22614b849d09d2 0x17602e80ef0106)) (q (w 0x17400780ef00d1 0x1ea041c0110052 0x18342c3407b846e 0x2561e882bf0eae) (w 0x18142cd807b0c7e 0x1a1437a86ff0106 0x44014805d001e 0x20e0ff853e80f7)))) (q (q (q (w 0x166c15685d50dba 0x1ec2488069057e 0x17400786850dfe 0x1ee37580110052) (w 0x1ec14e8069001d 0x176014801100ba 0x1d541f683a70769 0x153c1c38053038a)) (q (w 0xafc41886d70dc6 0x14e0078165074a 0x17b2034c3a50bf9 0x3c14e80111022) (w 0x3a03dc029052e 0x1b0a04fc297015e 0x25a050c00f074a 0x153c0ad8755003a))) (q (q (w 0xafc37d88310a96 0x5940078281074a 0x1b8a00ec2970142 0x27c00e8097874a) (w 0xa414b800f00ba 0x17403d806900f6 0xa414b800f053a 0x1a61d286d6803b)) (q (w 0x14a03dc29f001d 0x93402e8011051e 0xf440ab83e280a7 0x16d401d800c813f) (w 0x27c31c80e305f2 0xc1405285dd02de 0x149c30e82bf101e 0xe1c2fe86e30b36))))) (q (q (q (q (w 0x7402980690fbe 0x36008802900ba 0xafc31c8157003d 0xab424882370b36) (w 0x1c0200fc0550656 0xe94371801f0942 0xa402e801d001a 0x148c0bb400d8022)) (q (w 0xbd4315401f885e 0x12441e9801f046e 0x113c156833b091a 0x19e421788110bda) (w 0x19fc33d844b0286 0x1740148011001a 0x2fc022400d803a 0xf540208679003f))) (q (q (w 0x19fc11f849d055a 0x19fc26a85c68077 0x294040828c808b 0x1f4225823f1076) (w 0x8fc24e8165008a 0xecc01d85ed0cfe 0xf5c0ab82e08077 0xadc07183870c6a)) (q (w 0xab412f83470da6 0xa7c11485f9005e 0x11611f849d0dda 0x23425081430e01) (w 0xec022849d055a 0x97a022c00f0112 0x14e11f849d03ca 0xe8405283f90f5d)))) (q (q (q (w 0x133c2dd875f0abe 0x108c2258053056e 0xab409986d680a7 0xa441ca4055893a) (w 0x18740af80550bfa 0x97c1a382c7018e 0x1f40298229093a 0xa4424a4055847e)) (q (w 0x1d3430e85fd018e 0xee431c804b0f52 0x15dc3a7851f0b0e 0x152034c23f0742) (w 0x1a4052825f056e 0x8fc24e83b300a6 0x15614881ea80a7 0x168a029c0530075))) (q (q (w 0x5fc1c384e30f9a 0xbc15687af0da6 0xa7c211844b0bf2 0xec02280530dc6) (w 0x74006800f093a 0x3602e80290022 0x139200ec7290f49 0x138c22c832d0752)) (q (w 0x15ec2d181bf08e6 0x5fc0cb801d0a56 0x11043f087af04f2 0x13c43ff80bf056e) (w 0xf5419a8041018e 0x127421183b307fe 0x1f426886ef0896 0xbe33e8229047e)))))) (q (q (q (q (q (w 0x108c40a80430a55 0x186a01dc2910452 0xadc16380a503b6 0xec0bf88210f5e) (w 0x1bbc1d9802f0bf6 0x8a411f807d093a 0xb3c045402f8cfa 0x5442d680a508aa)) (q (w 0x18dc278825f01a6 0x186c02582c707ce 0xab42fd829103d6 0x1f4114802f0daa) (w 0x8fc24e867d0766 0xbe377844b0dc2 0x17ec1ea801f0081 0x92c21786d50a86))) (q (q (w 0x127437784e90606 0x1bbc018802f047e 0x494097401f8cfa 0x17400f8028805f) (w 0xc200fc011001a 0x1bbc33e801f052e 0x44014805d001a 0x1b40b68450801b)) (q (w 0x1cfc0f883748023 0x7e40886e1001a 0xa74014c54706e9 0x1b8400f81e70bf6) (w 0x7e37786a9001a 0x34370829b0051 0x7e00f867d0d52 0x1e34269809904e5)))) (q (q (q (w 0x15fc11f847d054e 0x12843704029873a 0x3c14b85470dee 0x7e00686a9003e) (w 0xc62dd855f0c01 0x15cc3d885950c01 0x7c41d6839f01de 0xc3c40086b50226)) (q (w 0xcac355800d07fe 0x121440081128077 0xec33a800d07fe 0x12741d687c28083) (w 0x19d41958811001e 0x10e02080ef0076 0x10402182a10055 0x15ba01dc03b0cea))) (q (q (w 0x1ad2020c38f0726 0x1a9c28980438942 0xf82022c00d003e 0x12e00681f1044a) (w 0xeec105809b049d 0x3c24481fb071a 0x139c22e831f107a 0x17c435a81651022)) (q (w 0x10402583ab0942 0xec352864d0852 0xf14353801f001a 0x13c2e94041808a) (w 0xb3c3178675072e 0xf740078799071a 0x2044273845d063e 0xeac25085f10d6a))))) (q (q (q (q (w 0x1a9435786a10852 0x1a9c00f800d0076 0xee020834b008a 0x1a9c01d81f10085) (w 0x240ca403b801a 0xce411a800b0c66 0x10fc19383af007a 0x1c2468491081e)) (q (w 0xa6c0d384f9097e 0x34214803b0496 0x3c4088792800f 0x1234002803b0496) (w 0x1e0a004c00d0852 0x1b8a005c6df0942 0x1d7c250803d9006 0x10615f84cd0b76))) (q (q (w 0x1242ce8251027d 0x60c29585590106 0x1bb434384fd084a 0x104380870d0d8a) (w 0x166c40780a90166 0x3bc043800b057e 0x241d58327032e 0xec125800f097e)) (q (w 0x12340028491000e 0x1dc2004c00d0852 0xa744088607053a 0xec125800f0012) (w 0x34214848d000a 0xec1258578800b 0x1332004c00d0852 0x242fc400b8062)))) (q (q (q (w 0xec0028511053a 0xcac1d64009801a 0x1dcc01d8511053a 0xc7a018c00d000a) (w 0x7c006842905da 0x12841ed40438076 0xc404a85e70086 0x3c00f85ed0bfa)) (q (w 0xa0400384290496 0x340028511053a 0x3c40880090076 0x34214803b0496) (w 0xd5c246853a800b 0xec2148331075a 0x1e006800509ce 0xf5c31a82590ead))) (q (q (w 0x3a004c27d01c6 0xec11f80318082 0xf5c18886188083 0xd1c2e780e3058e) (w 0x2a021c29d02f6 0x139c021800f057e 0x7c0068005082e 0x6ac187829d07aa)) (q (w 0x2e01d81a70cf6 0x24005849d0061 0xa74006800509ce 0x1b4c020801f0076) (w 0x118c33d40098dc6 0x1b8c2fc80070da6 0x204403d40078cb2 0x128400480068017))))))) (q (q (q (q (q (q (w 0x15f4010867a800f 0x17e407380e90016 0x7c18883cf07ae 0x34002803b09ce) (w 0xc600585f88013 0xc44020c3cf09aa 0x7c00484f504fe 0x1401d829709ce)) (q (w 0x1fac31e4009801a 0xd1c38b8041014a 0x139c00f84f504fe 0x141568009047e) (w 0x1c01d8297001a 0x15f406086188083 0xfaa021c0990942 0x1d5406583d70f7a))) (q (q (w 0x6f430c40458b7e 0x133402282c70962 0x93412f8677056e 0x1ef441e4045847e) (w 0x29402180e907ae 0xab40048041008a 0x139c01d801f052e 0x26003800d000a)) (q (w 0x12842fc87830915 0x3401d84291022 0x2400780070656 0x44409c82ca8013) (w 0x17e42be863503ae 0x166c0c882568083 0x15f4020847f014a 0x17042a084a10bf2)))) (q (q (q (w 0x124443682bf099a 0x127400781ad095a 0x14255801f091a 0xec0038009091e) (w 0x18d2020c00d0852 0x128413e85f901c6 0x1041a0806310da 0x12b424880070076)) (q (w 0x11ec24e800f0956 0x7c004848d0a6e 0x2044002800d0852 0x1e004849d001e) (w 0xac004c49d08b5 0xae00684290076 0x190405280e31065 0x60c04a880f055e))) (q (q (w 0x10600782bf0516 0x69c198864b0c61 0x1bb423e80410d0e 0xac303829d0676) (w 0x10a4205803b0012 0x139c0038701003e 0x1752015c00d000a 0x15a2020c2bf0b36)) (q (w 0xd1c3ff83d5016e 0x1a1c020800f047e 0x1904071827f0642 0x1d3c2a085870772) (w 0x1bb436f88030aee 0x10a4205803b0756 0x139c0038701003e 0xac25584b5001a))))) (q (q (q (q (w 0x21d409f4041800a 0x147c2df880710ee 0x1e5c06680d70aa2 0x2941d0850d0aee) (w 0x59438c8347059e 0x10e408800f0522 0x1434052844304e9 0x3c11f8043018e)) (q (w 0x102c01d88110016 0x12d438686cf0852 0x7c0b2802b0956 0x1043038291036a) (w 0x3400284e7000e 0xce407982748017 0x1e840e9883d01d6 0x84155802907ae))) (q (q (w 0xeb40078331047e 0x2c34381a71022 0x12ac020860702ca 0x1c205802b096a) (w 0x7c01d800509ce 0x12a4002c00d0852 0xd3a005c6ed000f 0x128c005400d893a)) (q (w 0x1c370401f8a8e 0x1b4c1c382dc8043 0x2c2a386eb002e 0x116437182bf0946) (w 0x3400784310676 0x8400382a5000a 0xa60a186e2802f 0xae152801f0009)))) (q (q (q (w 0xac01dc0290dd5 0x1f5400b80070f06 0x127421e4017800a 0x10616187c88057) (w 0x3a021c0070bf1 0xf7428940458b9e 0x12e00386e28093 0x169415685e908f1)) (q (w 0x3c2a6849d0546 0xe94211844b05fa 0xa1402580430452 0x1416c80170cf6) (w 0x7a027c02102ae 0xb4200fc0050546 0x1bac00f800f0306 0x8416c8157009e))) (q (q (w 0x19ec142804b0086 0x220a00fc005002e 0x11741b2848906da 0x87427385130092) (w 0x8425183670016 0x18d400b867b0096 0xafc0028429003e 0xb6c18f800a8093)) (q (w 0x10a40108005059e 0x99c1f88536809f 0x14e0108017000a 0x8c403f82150435) (w 0x2142dc82c708c2 0x126431485f50b9e 0x186405e83df00a6 0x1442ec817302da)))))) (q (q (q (q (q (w 0x12741518093055a 0x10a40278049001e 0x10c010817d04ce 0x1400b867b050a) (w 0x1b4a00fc01f0c6a 0x127415182ad0286 0x7c37583a5001e 0x12c02180170cf6)) (q (w 0xb200bc0050952 0xa2433d401f850a 0x5c0028007005b 0x14039800f001a) (w 0x10e1618618801b 0xc041fe82b70a01 0x10841878593003a 0x1262a18016803b))) (q (q (w 0x99c2248001001d 0x19ec00b8021000a 0x99c35080028003 0x126024800c8007) (w 0x12e30c82db02e5 0x1c6c1f382f10af9 0x2c28c804b056e 0xb415087990a8e)) (q (w 0xa1c007849d0dd6 0x5c0108165000a 0x3bc00383ad085e 0x1e62016c00d002e) (w 0x11b4218800f0f8a 0x4042ec404b805a 0x68c01b838b0672 0xecc15b82c709d6)))) (q (q (q (w 0x294068403788da 0x83404d82cd0c6a 0x1e8419284110316 0xf9c11981a901fa) (w 0x59422580370e36 0x1402486e3050e 0x10c41d98021002e 0x11b400680070542)) (q (w 0x1274025800b005a 0x112c39b4005801e 0x1b8c30c80430156 0x1c0168017000a) (w 0x5c40880070002 0x16150800e8003 0x16d2003c415077d 0x3a005c16b01c6))) (q (q (w 0x42b3400d85be 0x2f400740178cf6 0xb62ae800e8043 0xe8201bc243001d) (w 0x149409540498aee 0xb2400740498092 0x13e0c5800e8097 0x3a028c261001d)) (q (w 0x97c00740538e32 0x18e14b800e80bb 0x3a034c25b001d 0x304007406d8e36) (w 0x1f605c800e80f7 0x3a040c0b7001d 0x12740074085817e 0x2360c7800e8113))))) (q (q (q (q (w 0x3a049c293001d 0x8fc0074099852a 0x286120800e813f 0x3a051c7ad001d) (w 0x1ebc00740a7858e 0x2b6125800e8153 0x3a057c7a9001d 0x111400740b38e72)) (q (w 0x2e6107800e816f 0x3a05dc5f5001d 0x19c007408b8116 0x2f61e4800e80cf) (w 0x3a05fc653001d 0xe1400740c186e2 0x32e31e800e8193 0x3a04dc09b001d))) (q (q (w 0x69400740cd89be 0x3461f3800e819f 0x3a069c1cd001d 0x66400740d78606) (w 0x36e126843881b3 0x3a070c347001d 0x2400740eb84de 0x3b60bd800e8013)) (q (w 0x3a026c04d001d 0x74007402b8056 0xa640eb810c801f 0x45402d80ec803b) (w 0x57c020405b8222 0x3c605280508083 0x17e2017c02f0269 0x120c37140f39022)))) (q (q (q (w 0x98c2ec80110da6 0x17042dd85510abe 0xafc40885f9099a 0x128c353886d0c6a) (w 0x1b92008c67b0b36 0xf2c28440f58002 0x3de1f783eb0702 0x11a07cc86305f5)) (q (w 0x352023c41b0896 0xd8c18c40d58002 0x15541b58025046a 0x1bb4436863501c6) (w 0xc3400386eb0856 0x2424881790652 0x10ec29c80710dc6 0x1b9432c86d30f06))) (q (q (w 0x1a9c15286e10002 0x57c154400781aa 0x7540bf82548013 0x2437584370472) (w 0xe2004c2bd0162 0x184005808f0722 0x954052801d004e 0xe8c0ea82bf02fe)) (q (w 0x18640b784370472 0x1a9c003806b0012 0xec37082a501aa 0x1d3c01e4009800e) (w 0x242ec80c30b0e 0x1dba003c6e1000e 0x27c04280ed03ae 0x3ac0eb80e08013)))))))) (q (q (q (q (q (q (w 0x1a9c00380890012 0x1a02003c2a501aa 0x222004c6d30f06 0x25c33d400b812e) (w 0xcc021401d800e 0x53416c801f0efa 0x4372841d0dc2 0x112c003867b0452)) (q (w 0x10c167877c804b 0x3407d802104f6 0x1b9401286a7013e 0x19ec00582290002) (w 0x1b8c0a6801d000e 0x7625386a68017 0x4372800b053a 0x40c05984468017))) (q (q (w 0x224015809f020e 0x3dc2984025853a 0x160c04182510b0e 0x1e9c15f81910c1a) (w 0x107c1878019004a 0xa7412e86d30dc6 0x1bac27380d50d4e 0x1aec32c86e70016)) (q (w 0x19ec37080010dca 0x462005c14d000e 0x2c37680198002 0x53400f81d88017) (w 0x19ec0b685d9044e 0x18d40b48043000e 0x1b8a012c6e10016 0x176411380af07e6)))) (q (q (q (w 0x1864003867b02da 0x1b84005863502d2 0x1bb2012c0250d4e 0x43728025093e) (w 0x14c16780f8804b 0x1764113814d0022 0x10c003867b02da 0x38c14e86e102d2)) (q (w 0x48a013c00b0c6a 0x139427382190426 0x173424b8245048e 0x1bb411b82ed0e8e) (w 0x414e80e3004e 0x941e2800b0c6a 0x9e02086e2804b 0x1bac12e80c30da5))) (q (q (w 0x53428c86ed004e 0xc242a787550086 0x186401286a7003e 0x5b42ec822702d2) (w 0x2c31a80070cf6 0x10cc08740278dc2 0x7c1848549004e 0x5a430c80250d4e)) (q (w 0x19ec0b685d9044e 0x2e0058635000e 0x974369822f0905 0x74003867b053a) (w 0x1b9437183a50dd6 0x44376867b0002 0x3c2008c0070dc2 0x27c00e402582fe))))) (q (q (q (q (w 0x16542de84cc803b 0x1140bf82b707f6 0x1b8c187801d00a2 0x19ec20f8089021e) (w 0x8400086e5000e 0x4400e40278022 0x4a200ec0010dca 0x1d7c2af821f004a)) (q (w 0x43c37184cd0b76 0x19ec20f80110112 0x10c00086e5000e 0x1fd200ec01d004e) (w 0x16c03386ed03ae 0x7436987830012 0x224087800b0dd6 0x7c08540098022))) (q (q (w 0x1a9c0ab82d9033a 0x19c06381d70782 0x1b94369878300b6 0x44087800b0002) (w 0x19ec00482290dc2 0x1e0048029000e 0x5a004c2bf10c1 0x16400b400b83aa)) (q (w 0x760e880168023 0xb4c13c819f014d 0x23a00fc093013e 0x8441cd807700be) (w 0x15c413c80e501be 0x3840538441003e 0x8404480450166 0x2bc04c80cd0b92)))) (q (q (q (w 0x5f4268809f04ce 0x1dc01185b6804b 0x2a4059859f0136 0xb413c80cb01ce) (w 0x27c04480630116 0x1ef42e284b105da 0x57c0ab8167004a 0x17ec012c17d029a)) (q (w 0x1e404e802e804f 0x18da014c1e10096 0x33c30d802b829e 0xbe04c81dd009e) (w 0x9c01280af0055 0x16b4069861a8057 0xbc05b80df0056 0x264057802502fa))) (q (q (w 0x2a2017c02701b2 0xe6a019c085011a 0x38201cc5c302aa 0x37c04080990112) (w 0x36405780330072 0x18da017c027005e 0xf942cb4033815e 0x17c220857104f2)) (q (w 0x16b401080770052 0x39406f861b0bb6 0x264057817d013e 0xbc015803302aa) (w 0xa60a68025004e 0xd408680210c35 0xa405f80c10362 0x9c04c802f0056)))))) (q (q (q (q (w 0xb2012c14d004a 0x5440b2863705da 0x22405d4027804a 0x8040d8807f011e) (w 0x1ec074809f04e2 0x9e2014c69b00ee 0xbb404f802900c6 0x24c00f806c8053)) (q (w 0x18dc34d82ed0052 0x564013861b0bb6 0x940b0816502a2 0x5442fd401f829a) (w 0x17ea012c7bd0c6e 0x7a00ac4b1002a 0xd413e401f8002 0x55c1ba4027813e))) (q (q (w 0x129431d4029803e 0x1c07180290002 0x176c0ae861a8053 0x8c05f80cf0666) (w 0x534042810d00be 0xa4077817d0132 0x9c17285ac8057 0x264010810d009a)) (q (w 0xbe04480c8804f 0xce014801f0132 0x186c01980a505d1 0xa40a68637004e) (w 0x128430c40278056 0x57c00f80210c4a 0x26400f8027005e 0x8401740278052)))) (q (q (q (w 0x9c0a781570c36 0x9e00f80990052 0xa62e281650bb5 0xae0b081670bf5) (w 0x16b405184130ea5 0x1ec03e80a700f2 0x9f405c860905c6 0x27c32e802d005e)) (q (w 0x1d4c41f80a28067 0x32c053807900ae 0x9f405c860900f6 0x5940be802d005e) (w 0x7c0a6809f0066 0xac0148025024e 0x16dc13c401f804e 0x1dc30480a70046))) (q (w 0x8e059805d00a2 0x5f4065859f0112 0x8a016c127013e 0x197434d808900f6) (w 0x3a4073802d02ca 0x940158029003e 0x54013814d013e 0xac063004e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,34156065550746200398290969),(2,12416524340),(3,1253462),(4,3416117),(5,8560118009300698333224),(6,604170356326675332207580323892),(7,15385413281934387781684),(8,84121834545192),(9,381133865048005235161100188365071239602201),(10,12281348129),(11,1376296),(12,1040470),(14,8560118003803140194344),(16,86321931657268),(18,10604445729),(24,83569393975337),(27,12013690932),(31,6778593340),(35,62129320009801),(36,270233571774595084),(39,95119098552372),(42,508966134272466969),(46,9002857885867223187508),(49,12416639028),(52,846777896022474804),(57,786487),(61,86321663090740),(64,84122639949876),(67,548888),(68,2007092),(69,104465886666804),(70,92919806599220),(72,5192928280801425499380662037373073),(74,30528956005463643778261023),(79,12282388532),(80,12550823988),(81,103366375276596),(83,851275997957562420),(84,100616321007668),(86,140753059110964),(87,1148518520964980788),(94,65288783381669163299807284),(98,508962289740226592),(104,9002857885865813893172),(106,704567),(107,140751985369140),(109,25502244917),(112,9002839870917078843444),(121,10201251893),(122,835670),(161,7584129097),(186,435607954788752548287666426111278746689561),(192,12986944721041146249247),(195,10773132750418941878276),(196,435579043897361967706576557381414954459161),(217,1035927981732978822),(220,25502253109),(227,62126165434400),(229,508966138500882449),(242,1220716),(246,102266259734690),(254,1148552061573202104),(283,1148518522240098457),(298,32988905898004),(305,11806353089327075237905),(315,109963377303624),(345,13577312604388730871825),(362,7969822190145161560199),(377,13134590746619634556964),(395,126457259679816),(411,4169419077551936471072),(428,486445941139210260),(432,1080990361184821321),(466,62129185398825),(472,15436529751),(476,193520556761119),(516,126454038454296),(523,163),(524,15089778950056423038980),(544,1148522920622260386),(630,2793532),(638,3416132),(647,2400525),(654,3514649),(658,3547421),(687,3449189),(702,80273342496854),(711,1035908187637710950),(722,3481969),(801,436899197472735252),(863,15435858007),(869,1884260),(905,508960089106022420),(906,2892057),(923,7248248852),(934,9408668240540568117398),(938,3514721),(941,139650191573079),(943,3449173),(949,434205),(963,72241878047170969931948228),(968,126454307012669),(971,3514709),(977,109961632350269),(996,4169419057209830350880),(997,53332622671904),(1015,131953610039350),(1029,3121172),(1032,434201),(1037,131954817998920),(1039,123314603042287727034376258),(1042,1585320401255530527),(1043,436893147877081117),(1057,2080950),(1066,1585329197751574560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x25200fc4a901a9 0xa9400b40238516 0x5a014c4bf004f 0x13c00b402b886e) (w 0xbe21d8016805b 0x5a019c29b002d 0x1bc00b4035845a 0xee03280168073)) (q (w 0x5a01ec08d002d 0x68400b4041833e 0x1600280168087 0x15f200bc1d3002d) (w 0x116000858f094a 0x602025c0010e05 0x37c022404d86fe 0x1425e404f81ca))) (q (q (w 0x1bc2028c089005e 0x72029c001094a 0x22a02bc00b0366 0xf401680450882) (w 0xae01581fc80b3 0x46008803b0089 0xee06f808101c1 0x4202dc0530dc1)) (q (w 0x5d202fc11701ba 0x4a012c137004a 0x4e42a804d104a 0x17dc30283370bf9) (w 0x1340c440618bf6 0x136412822910aa 0x7b2009c7550025 0x105c0534065882e)))) (q (q (q (w 0x1ae20b809080cf 0x4202cc41700b1 0x4608a8111016a 0x4036c4a50e0d) (w 0x4252861e80df 0x1de00380f280e3 0x207c00d81f30831 0x12412a838b0706)) (q (w 0xb1405888270c86 0xeac01780288037 0x1e5c2df80da8053 0x21c05883a10036) (w 0x1dc000881100da 0x1c430c401b82be 0x1dac30d401b8036 0x1c2fc401b8036))) (q (q (w 0x5a402f80108093 0x17e00086f88023 0x1be4036c1430db1 0x129402440718002) (w 0x1c6038881100ef 0xee405280110c75 0x16fc3af87550742 0x1be422581b90b76)) (q (w 0x461d58001004e 0x17fc00883a50df1 0x12400d84a50002 0x46038881100b6) (w 0x46008806f0dd5 0x204402480010d7d 0x9e15f803f0037 0x204402480010811))))) (q (q (q (q (w 0x42508708807f 0x12425288110092 0xa418b406f9022 0x12401f80270002) (w 0x4403784e71022 0xe5c3c3806a8053 0x18ec2ef84350756 0x129427380010db2)) (q (w 0x15241cf8263061a 0xa2c011800909da 0x6c15f806f0052 0x2044024801100a6) (w 0x9e2004c03f004e 0x22c02240118082 0x27c176874d01ce 0x4a00dc00900c6))) (q (q (w 0x112009c1530a3a 0x840b782d5017a 0x1c5401240218012 0x3bc009854f009a) (w 0x59414881c70452 0x8e004805c8027 0xda012c00900d1 0x240c340278012)) (q (w 0xde00480888053 0x28201fc009013d 0x2405140418012 0x14e0048066809b) (w 0x2b202ec0090151 0x2405740678012 0x1ae00480d080d3 0x382037c00901ad)))) (q (q (q (w 0x2400640718012 0x18e0048062801b 0x1ea007c009001d 0x2400240798012) (w 0xf6004803c800b 0xb200ac0090029 0x2401d402d8012 0x16600480588077)) (q (w 0x1bfa004c00900a1 0xa1c37d86d70006 0x6625080188007 0x4200bc035002d) (w 0x46019803f05d6 0xce00c875b0091 0x1bba004c3ab0011 0xd636b86ff0e26))) (q (q (w 0x14626780a51015 0x12435f836104ed 0xdc002802b0002 0x1b72024c0330012) (w 0x1ee36b86d9001a 0x1940228043002d 0x104013802d007a 0x10c0fb8064802f)) (q (w 0x9402b801d0016 0x40068041002e 0xe40f28005006e 0x17ec0e585c50017) (w 0x42ff8415005e 0xcc01586050896 0x1242fe8037000a 0x5c02385f6802f)))))) (q (q (q (q (q (w 0x1242ff85fd0c0a 0xdc00080330056 0x129c3834017800a 0x72c00585d2803b) (w 0x1a943f78415005e 0x7c35586ad0d66 0x14421802b0002 0x31400e400b806e)) (q (w 0xe19581650006 0xc35580c50d65 0x594421802b0016 0x5c00280370002) (w 0xc35480730007 0x1c2425286ec8007 0x1baa005c0190002 0x2c0158707094a))) (q (q (w 0x5e0008005006e 0x14c026806b00b1 0xc0088005006e 0xbc27480668023) (w 0x7600c80030dbe 0xb0c006844b00a1 0x962f285ff0bfa 0x1b2a013c0ab0e6d)) (q (w 0x794006402d8002 0x36225803f006e 0x3430f8791004d 0x24012802d0896) (w 0xfc00280370002 0x5c236801d0022 0x143c03a40098006 0xbcc15981f30052)))) (q (q (q (w 0x14942af85a50256 0x16ec2de8313062a 0x29426783590b82 0x206c30b87a3082a) (w 0x2436b86d900f6 0x5c236801d0022 0xfc00280370002 0x13a004c003002a)) (q (w 0x1740388061007a 0x187405280ab0586 0xfbc2c3800f006a 0xac0088017070e) (w 0xdc004832b0016 0x16c0018015000a 0x108c20e805e8007 0xadc3e440058006))) (q (q (w 0x5401f80370046 0x1a9a004c00300c6 0x10d4033801f0762 0x3600584e70002) (w 0xeb403784a50d4d 0x2c273807701de 0x18ea007c01f001a 0x13f411b85870772)) (q (w 0xfc037830f075a 0x3d435686d90df2 0x3400f800f0de2 0x2e000800b09ce) (w 0xa003c4a5000d 0x6a006c4a50062 0x3402d400f80f2 0xf443e54007800e))))) (q (q (w 0x1a4010863b0f22 0x1c2401b83ab0076 0x177c3568063002a 0x3d437c844b0396) (w 0x640008707000a 0x18ec007861e800b 0xa4400980550012 0x1c1c22580050bfe)) (q (w 0x12c35686f90e12 0x7c00386c70de2 0x64001800b0002 0x1be403687068007) (w 0x40058003000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h41 h42 h44 h46 h59 h62 h64 h96 h107 h112 h114 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2627,Z3934⟩,⟨Z335,Z1394,Z2906,Z4027⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),Z3333,(R Z4147 u114 114)⟩,⟨Z896,Z2022,Z3756,Z896⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1191 32),Z2659,Z3956⟩,⟨(R u65 Z450 65),(R u124 Z1435 124),(R u59 (R u57 Z3011 57) 59),Z4051⟩,⟨Z651,Z1774,Z3447,Z651⟩,⟨Z968,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3825,Z968⟩⟩,⟨⟨Z139,(R u121 Z1268 121),(R u101 (R u85 Z2736 85) 101),Z3980⟩,⟨Z502,(R u62 (R u32 Z1515 32) 62),(R u121 Z3143 121),(R Z4086 u112 112)⟩,⟨Z771,Z1869,Z3570,Z771⟩,⟨Z1013,Z2325,Z3879,Z1013⟩⟩,⟨⟨Z179,Z1338,Z2839,(R Z4002 u114 114)⟩,⟨Z543,(R u32 Z1563 32),(R Z3260 u123 123),(R (R Z4124 u107 107) u112 112)⟩,⟨(R u32 Z794 32),(R u37 Z1911 37),Z3660,(R u32 Z794 32)⟩,⟨(R u85 Z1062 85),(R (R Z2429 u107 107) u112 112),Z3913,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),Z2639,Z3940⟩,⟨Z387,Z1402,Z2910,Z4034⟩,⟨Z610,(R u101 (R u65 Z1703 65) 101),Z3340,Z4153⟩,⟨Z908,Z2029,Z3760,Z908⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1200 32),(R u124 Z2678 124),Z3962⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),(R u59 (R u57 Z3015 57) 59),(R Z4056 u112 112)⟩,⟨(R Z694 u46 46),(R Z1817 u107 107),Z3495,(R Z694 u46 46)⟩,⟨Z972,(R (R Z2192 u41 41) u44 44),Z3831,Z972⟩⟩,⟨⟨Z151,(R u121 Z1280 121),Z2753,Z3984⟩,⟨Z513,Z1543,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4090⟩,⟨Z775,(R u101 Z1890 101),Z3615,Z775⟩,⟨Z1020,Z2385,Z3897,Z1020⟩⟩,⟨⟨Z183,Z1358,Z2856,Z4006⟩,⟨Z555,Z1596,(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4128 u107 107)⟩,⟨Z804,(R u37 Z1960 37),Z3668,Z804⟩,⟨(R u85 Z1068 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3920,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),(R Z2645 u123 123),Z3944⟩,⟨Z401,(R u32 Z1411 32),(R u121 Z2934 121),(R Z4040 u107 107)⟩,⟨Z614,(R u42 Z1727 42),Z3380,Z4164⟩,⟨Z926,Z2047,Z3764,Z926⟩⟩,⟨⟨Z113,Z1218,(R u124 Z2682 124),Z3968⟩,⟨(R u42 Z478 42),(R u85 Z1490 85),(R u124 Z3095 124),Z4060⟩,⟨Z719,(R Z1842 u44 44),Z3514,Z719⟩,⟨Z985,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3866,Z985⟩⟩,⟨⟨Z160,(R (R Z1310 u25 25) u58 58),(R u62 Z2770 62),Z3990⟩,⟨Z518,(R u32 Z1554 32),Z3211,Z4102⟩,⟨(R u32 Z783 32),(R u101 Z1896 101),Z3619,(R u32 Z783 32)⟩,⟨Z1039,Z2389,Z3901,Z1039⟩⟩,⟨⟨Z187,Z1375,(R Z2880 u64 64),Z4016⟩,⟨Z567,(R Z1603 u96 96),Z3321,(R Z4134 u112 112)⟩,⟨Z830,(R u101 Z1995 101),Z3710,Z830⟩,⟨(R u21 Z1080 21),(R Z2537 u114 114),Z3924,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2651,(R Z3951 u107 107)⟩,⟨(R u65 Z434 65),Z1428,(R u121 Z2943 121),Z4044⟩,⟨(R Z639 u5 5),(R (R Z1763 u106 106) u114 114),Z3434,(R Z639 u5 5)⟩,⟨Z941,(R Z2061 u112 112),Z3782,Z941⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2692,(R Z3973 u114 114)⟩,⟨Z491,(R u62 (R u32 Z1504 32) 62),(R u124 (R Z3100 u123 123) 124),Z4080⟩,⟨Z753,Z1853,Z3525,Z753⟩,⟨Z1008,(R u101 Z2316 101),Z3875,Z1008⟩⟩,⟨⟨Z175,Z1331,Z2806,(R Z3998 u107 107)⟩,⟨Z522,(R u32 Z1559 32),Z3246,Z4107⟩,⟨(R u32 Z789 32),Z1905,Z3653,(R u32 Z789 32)⟩,⟨(R u21 Z1046 21),Z2401,(R Z3908 u107 107),(R u21 Z1046 21)⟩⟩,⟨⟨Z287,(R Z1389 u123 123),(R Z2885 u64 64),Z4022⟩,⟨(R Z591 u44 44),(R (R u32 Z1629 32) u64 64),Z3326,(R Z4141 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2009,Z3716,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1105 85),(R (R Z2563 u49 49) u58 58),(R Z3930 u107 107),(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1140 21),Z2630,Z3935⟩,⟨(R Z349 u69 69),(R u32 Z1395 32),Z2907,Z4029⟩,⟨Z598,(R u37 (R u1 Z1672 1) 37),Z3335,Z4148⟩,⟨Z898,Z2025,Z3757,Z898⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1193 32),Z2660,Z3957⟩,⟨Z455,(R u124 Z1436 124),(R u59 (R u57 Z3012 57) 59),Z4052⟩,⟨(R Z669 u69 69),Z1797,Z3454,(R Z669 u69 69)⟩,⟨Z969,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3827,Z969⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R Z507 u106 106),(R u62 (R u32 Z1516 32) 62),(R u121 Z3144 121),(R Z4087 u114 114)⟩,⟨Z772,Z1870,Z3572,Z772⟩,⟨Z1014,(R (R (R Z2376 u106 106) u112 112) u126 126),Z3881,Z1014⟩⟩,⟨⟨Z180,Z1339,Z2850,Z4003⟩,⟨Z544,Z1591,(R Z3262 u123 123),(R (R Z4125 u107 107) u114 114)⟩,⟨Z795,(R u101 Z1932 101),Z3661,Z795⟩,⟨(R u85 Z1064 85),(R (R Z2430 u107 107) u112 112),Z3914,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R Z2641 u123 123),Z3941⟩,⟨Z391,(R u32 Z1405 32),(R u121 Z2931 121),Z4036⟩,⟨Z611,(R u101 (R u65 Z1704 65) 101),Z3341,Z4155⟩,⟨Z920,Z2031,Z3761,Z920⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1202 32),Z2679,Z3963⟩,⟨(R u42 Z472 42),(R u85 Z1482 85),(R u124 Z3090 124),(R Z4057 u114 114)⟩,⟨(R Z697 u46 46),Z1818,Z3509,(R Z697 u46 46)⟩,⟨Z980,(R u124 Z2269 124),Z3832,Z980⟩⟩,⟨⟨Z155,Z1282,(R u62 Z2764 62),Z3985⟩,⟨Z515,(R (R Z1548 u96 96) u126 126),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4095⟩,⟨Z776,(R u101 Z1891 101),Z3616,Z776⟩,⟨Z1025,Z2386,Z3898,Z1025⟩⟩,⟨⟨Z184,(R Z1362 u25 25),Z2858,Z4009⟩,⟨(R Z560 u107 107),Z1597,Z3317,(R Z4129 u107 107)⟩,⟨Z805,(R u101 Z1985 101),Z3670,Z805⟩,⟨(R u85 Z1069 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3921,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1168 85),Z2647,Z3945⟩,⟨Z403,Z1422,(R u121 Z2939 121),(R Z4041 u112 112)⟩,⟨Z615,(R u42 Z1729 42),Z3427,Z615⟩,⟨(R Z932 u114 114),Z2049,Z3776,(R Z932 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2683,Z3969⟩,⟨(R u42 Z479 42),(R u85 Z1493 85),(R u124 Z3096 124),Z4061⟩,⟨Z720,(R Z1843 u44 44),Z3515,Z720⟩,⟨Z988,(R u101 Z2304 101),Z3868,Z988⟩⟩,⟨⟨Z161,(R (R Z1311 u25 25) u58 58),(R u62 Z2771 62),Z3993⟩,⟨Z519,(R u32 Z1556 32),Z3239,(R Z4104 u107 107)⟩,⟨Z784,(R u101 Z1898 101),Z3620,Z784⟩,⟨Z1040,Z2390,Z3902,Z1040⟩⟩,⟨⟨Z247,Z1378,(R Z2881 u64 64),Z4017⟩,⟨(R Z587 u44 44),(R u32 Z1623 32),Z3322,(R Z4136 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1996 101),Z3712,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1082 21),Z2553,Z3926,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1180,Z2653,(R Z3952 u112 112)⟩,⟨(R u65 Z441 65),(R u124 Z1429 124),(R (R u121 Z2945 121) u123 123),Z4045⟩,⟨Z645,Z1765,Z3436,Z645⟩,⟨Z942,(R u121 Z2109 121),Z3783,Z942⟩⟩,⟨⟨(R u65 Z128 65),(R Z1230 u96 96),(R u124 Z2693 124),Z3974⟩,⟨Z496,(R u62 Z1507 62),(R u124 (R Z3101 u123 123) 124),(R Z4083 u107 107)⟩,⟨Z756,Z1865,Z3564,Z756⟩,⟨Z1010,(R u101 Z2317 101),Z3876,Z1010⟩⟩,⟨⟨Z176,Z1335,Z2832,(R Z3999 u112 112)⟩,⟨Z538,(R u32 Z1560 32),Z3247,Z4109⟩,⟨Z790,(R u37 Z1906 37),Z3654,Z790⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2408,(R Z3909 u112 112),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z288,(R Z1390 u123 123),Z2893,(R Z4024 u107 107)⟩,⟨Z592,(R (R u32 Z1630 32) u64 64),Z3327,(R Z4142 u114 114)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3718,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1106 85),(R (R Z2565 u49 49) u58 58),(R Z3931 u112 112),(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1143 21),Z2632,Z3936⟩,⟨(R Z352 u69 69),(R u32 Z1399 32),Z2908,Z4030⟩,⟨Z600,(R u101 (R u65 Z1692 65) 101),Z3337,Z4149⟩,⟨Z899,Z2026,Z3758,Z899⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1197 32),Z2663,Z3960⟩,⟨Z459,(R u124 Z1440 124),(R u59 (R u57 Z3013 57) 59),Z4053⟩,⟨(R Z670 u69 69),Z1801,Z3458,(R Z670 u69 69)⟩,⟨Z970,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3829,Z970⟩⟩,⟨⟨Z149,(R u121 Z1274 121),(R u101 (R u85 Z2745 85) 101),Z3982⟩,⟨(R Z509 u106 106),(R u62 Z1519 62),(R u121 Z3150 121),(R Z4088 u114 114)⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z3613,Z773⟩,⟨Z1015,Z2382,Z3895,Z1015⟩⟩,⟨⟨Z181,Z1340,Z2852,Z4004⟩,⟨Z546,Z1592,(R Z3263 u123 123),(R Z4126 u107 107)⟩,⟨(R u32 Z796 32),(R u101 Z1934 101),Z3663,(R u32 Z796 32)⟩,⟨(R u85 Z1065 85),(R (R Z2433 u107 107) u112 112),Z3918,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R Z2642 u123 123),Z3942⟩,⟨Z395,(R u32 Z1406 32),(R u121 Z2932 121),Z4037⟩,⟨Z612,Z1712,Z3342,Z4160⟩,⟨Z921,Z2034,Z3762,Z921⟩⟩,⟨⟨(R u65 Z71 65),Z1214,Z2680,Z3964⟩,⟨(R u42 Z474 42),(R u85 Z1484 85),(R u124 Z3091 124),Z4058⟩,⟨Z717,Z1825,Z3510,Z717⟩,⟨Z982,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3854,Z982⟩⟩,⟨⟨Z156,Z1288,(R u62 Z2767 62),Z3986⟩,⟨Z516,(R (R Z1550 u96 96) u126 126),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4096⟩,⟨Z777,(R u101 Z1894 101),Z3617,Z777⟩,⟨Z1036,Z2387,Z3899,Z1036⟩⟩,⟨⟨Z185,Z1372,Z2859,Z4010⟩,⟨(R Z562 u107 107),Z1598,Z3318,(R Z4132 u107 107)⟩,⟨Z808,(R u101 Z1986 101),Z3689,Z808⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2460 u44 44) u64 64),Z3922,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),Z2648,Z3948⟩,⟨Z404,Z1423,(R u121 Z2940 121),(R Z4042 u114 114)⟩,⟨Z616,(R u42 Z1732 42),Z3432,Z616⟩,⟨(R Z934 u114 114),Z2050,Z3778,(R Z934 u114 114)⟩⟩,⟨⟨(R u65 Z117 65),Z1221,(R u124 Z2690 124),(R Z3971 u107 107)⟩,⟨Z486,Z1496,(R u124 Z3097 124),Z4064⟩,⟨Z723,(R Z1844 u44 44),Z3521,Z723⟩,⟨Z989,(R u101 Z2311 101),Z3873,Z989⟩⟩,⟨⟨Z172,(R (R Z1313 u25 25) u58 58),Z2795,Z3994⟩,⟨Z520,(R u32 Z1557 32),Z3240,(R Z4105 u112 112)⟩,⟨(R u32 Z785 32),(R u101 Z1901 101),Z3632,(R u32 Z785 32)⟩,⟨Z1041,Z2391,Z3905,Z1041⟩⟩,⟨⟨(R Z270 u5 5),Z1381,(R Z2883 u64 64),Z4018⟩,⟨(R Z588 u44 44),(R u32 Z1627 32),Z3323,(R Z4137 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1997 101),Z3713,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2560,Z3927,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2654,(R Z3953 u114 114)⟩,⟨(R u65 Z443 65),(R u124 Z1430 124),(R u124 (R u121 Z2976 121) 124),Z4046⟩,⟨Z647,Z1771,Z3437,Z647⟩,⟨Z945,(R (R Z2112 u106 106) u107 107),Z3820,Z945⟩⟩,⟨⟨(R u65 Z129 65),(R Z1232 u96 96),(R u37 (R u21 Z2710 21) 37),Z3976⟩,⟨Z497,(R u32 Z1512 32),(R u124 (R Z3102 u123 123) 124),(R Z4084 u107 107)⟩,⟨Z765,Z1867,Z3566,Z765⟩,⟨Z1011,(R u101 Z2320 101),Z3877,Z1011⟩⟩,⟨⟨Z177,Z1336,Z2837,(R Z4000 u112 112)⟩,⟨Z539,(R u32 Z1561 32),(R Z3258 u123 123),Z4110⟩,⟨(R u32 Z791 32),(R u37 Z1908 37),Z3656,(R u32 Z791 32)⟩,⟨(R u85 Z1060 85),Z2424,(R Z3910 u114 114),(R u85 Z1060 85)⟩⟩,⟨⟨Z331,(R Z1391 u123 123),Z2894,(R Z4025 u112 112)⟩,⟨Z593,(R (R u32 Z1631 32) u64 64),Z3328,(R Z4143 u114 114)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2016,Z3733,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1107 85),(R Z2567 u58 58),(R Z3932 u114 114),(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),Z2636,Z3939⟩,⟨Z353,(R u32 Z1400 32),Z2909,Z4033⟩,⟨Z604,(R u101 (R u65 Z1698 65) 101),Z3339,Z4150⟩,⟨Z904,Z2028,Z3759,Z904⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),Z2666,Z3961⟩,⟨(R u42 Z463 42),(R u85 Z1475 85),(R u59 (R u57 Z3014 57) 59),(R Z4055 u107 107)⟩,⟨Z671,(R Z1813 u107 107),Z3491,Z671⟩,⟨Z971,Z2188,Z3830,Z971⟩⟩,⟨⟨Z150,(R u121 Z1277 121),(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨Z512,Z1532,(R Z3155 u126 126),Z4089⟩,⟨Z774,(R u101 Z1889 101),Z3614,Z774⟩,⟨Z1019,Z2383,Z3896,Z1019⟩⟩,⟨⟨Z182,Z1341,Z2855,Z4005⟩,⟨Z550,Z1595,(R u124 Z3295 124),(R Z4127 u107 107)⟩,⟨(R u32 Z797 32),(R u101 Z1937 101),Z3665,(R u32 Z797 32)⟩,⟨(R u85 Z1066 85),Z2444,Z3919,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R Z2644 u123 123),Z3943⟩,⟨Z400,Z1408,(R u121 Z2933 121),Z4038⟩,⟨Z613,(R u42 Z1726 42),Z3375,Z4161⟩,⟨Z923,Z2043,Z3763,Z923⟩⟩,⟨⟨(R u1 Z102 1),Z1215,(R u124 Z2681 124),Z3965⟩,⟨(R u42 Z475 42),(R u85 Z1488 85),(R u124 Z3093 124),Z4059⟩,⟨Z718,(R Z1839 u44 44),Z3512,Z718⟩,⟨Z983,(R u37 Z2291 37),Z3861,Z983⟩⟩,⟨⟨Z158,Z1305,(R u62 Z2768 62),Z3989⟩,⟨Z517,Z1553,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4101⟩,⟨(R u32 Z780 32),(R u101 Z1895 101),Z3618,(R u32 Z780 32)⟩,⟨Z1037,Z2388,Z3900,Z1037⟩⟩,⟨⟨Z186,Z1373,Z2871,Z4015⟩,⟨Z565,Z1599,Z3320,(R (R Z4133 u112 112) u114 114)⟩,⟨Z814,(R u101 Z1987 101),Z3708,Z814⟩,⟨(R u21 Z1078 21),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3923,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1170 85),Z2650,Z3949⟩,⟨Z405,(R u124 Z1424 124),(R u121 Z2941 121),Z4043⟩,⟨Z617,Z1735,Z3433,Z617⟩,⟨Z936,Z2056,Z3780,Z936⟩⟩,⟨⟨(R u65 Z118 65),Z1224,(R u124 Z2691 124),(R Z3972 u112 112)⟩,⟨Z488,Z1500,(R u124 (R Z3099 u123 123) 124),Z4079⟩,⟨Z724,Z1849,Z3524,Z724⟩,⟨Z1000,(R u101 Z2313 101),Z3874,Z1000⟩⟩,⟨⟨Z173,(R Z1314 u58 58),(R (R Z2804 u114 114) u126 126),(R Z3997 u107 107)⟩,⟨Z521,(R u32 Z1558 32),Z3241,(R Z4106 u114 114)⟩,⟨(R u32 Z787 32),(R u101 (R Z1904 u69 69) 101),Z3635,(R u32 Z787 32)⟩,⟨(R u21 Z1045 21),Z2392,Z3906,(R u21 Z1045 21)⟩⟩,⟨⟨Z284,Z1384,(R Z2884 u64 64),Z4021⟩,⟨(R Z590 u44 44),(R (R u32 Z1628 32) u64 64),Z3325,(R Z4140 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3715,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),(R (R Z2562 u49 49) u58 58),Z3928,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),Z2657,Z3954⟩,⟨(R u65 Z447 65),Z1434,(R u59 (R u57 Z3010 57) 59),Z4049⟩,⟨Z648,Z1773,Z3439,Z648⟩,⟨Z967,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3823,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),(R u37 (R u21 Z2716 21) 37),Z3977⟩,⟨Z499,(R u62 (R u32 Z1513 32) 62),(R u124 (R Z3103 u123 123) 124),(R Z4085 u112 112)⟩,⟨Z767,Z1868,Z3569,Z767⟩,⟨Z1012,(R u101 Z2322 101),Z3878,Z1012⟩⟩,⟨⟨Z178,Z1337,Z2838,(R Z4001 u114 114)⟩,⟨Z541,(R u32 Z1562 32),(R Z3259 u123 123),Z4113⟩,⟨(R u32 Z793 32),(R u37 Z1909 37),Z3658,(R u32 Z793 32)⟩,⟨(R u85 Z1061 85),Z2428,Z3911,(R u85 Z1061 85)⟩⟩,⟨⟨Z334,(R Z1392 u123 123),Z2905,(R Z4026 u114 114)⟩,⟨Z595,(R (R u32 Z1632 32) u64 64),Z3331,(R Z4144 u114 114)⟩,⟨Z883,Z2019,Z3752,Z883⟩,⟨(R u85 Z1108 85),Z2594,Z3933,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
