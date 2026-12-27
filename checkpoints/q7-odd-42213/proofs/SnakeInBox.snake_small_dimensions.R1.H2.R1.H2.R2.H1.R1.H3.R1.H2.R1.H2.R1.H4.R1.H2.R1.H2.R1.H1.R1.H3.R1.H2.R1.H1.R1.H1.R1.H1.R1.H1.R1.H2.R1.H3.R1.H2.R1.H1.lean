import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 101716168335497) (lf 15906513101) (lf 3178773)) (node (lf 110512261177481) (lf 132503030849705) (lf 16980353181) (lf 3293515)) (node (lf 253971) (lf 8254890043) (lf 62129453998121) (lf 16912613392)) (node (lf 10805829777) (lf 1613893) (lf 2056403) (lf 10805829777))) (node (node (lf 4630683653) (lf 3288703013) (lf 14966972615) (lf 3227943)) (node (lf 96217938927759) (lf 6863008549520194945170) (lf 1810649) (lf 3178845)) (node (lf 972878685320454280) (lf 106115557187765) (lf 9150666052578913616040) (lf 2064419)) (node (lf 29139809902597) (lf 4899528711) (lf 17114833147) (lf 29139809902597))) (node (node (lf 319495) (lf 1433647) (lf 14027432081) (lf 3375413)) (node (lf 172051) (lf 846777897163456660) (lf 13134568226422340206660) (lf 3424615)) (node (lf 85837127663781805736230924) (lf 35738356244511) (lf 139104127590605) (lf 16644571200)) (node (lf 8412526037914533249156) (lf 12101532526851584983048) (lf 1720444884831944766) (lf 8412526037914533249156))) (node (node (lf 40134926016521) (lf 16040452239) (lf 1794139) (lf 3506497)) (node (lf 3556941829) (lf 101717107974297) (lf 9076870068535266394310) (lf 3391859)) (node (lf 8191210140627843104910) (lf 105015642808479) (lf 1974385) (lf 16644964464)) (node (lf 127005875314855) (lf 1486246157188972620) (lf 3195139) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 8560118009301034123428) (lf 15906480269) (lf 3408153)) (node (lf 42333143932933) (lf 8855301943827497287824) (lf 69825364451359) (lf 3375445)) (node (lf 450567) (lf 16845873339) (lf 128108608659625) (lf 16644243480)) (node (lf 10805780625) (lf 6778626117) (lf 1126035161941164210) (lf 10805780625))) (node (node (lf 11074084997) (lf 7315365933) (lf 16040714383) (lf 3424553)) (node (lf 113811198828687) (lf 33538661720085) (lf 1777825) (lf 3318163)) (node (lf 102815008792731) (lf 106115557138605) (lf 1007723) (lf 105564391079976)) (node (lf 55528894275589) (lf 127007486189767) (lf 16846119099) (lf 55528894275589))) (node (node (lf 13355786375) (lf 7449468967) (lf 119860928987282) (lf 3522869)) (node (lf 14161240211) (lf 1396149973036711974) (lf 130307766132901) (lf 3211625)) (node (lf 6936696433977169445004) (lf 35738356146207) (lf 9298240007368015970476) (lf 2064579)) (node (lf 30239321546759) (lf 110514274869385) (lf 140204578824383) (lf 30239321546759))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 14698569883) (lf 3227973)) (node (lf 99516339626131) (lf 136901614297241) (lf 9076870068535266164902) (lf 3449251)) (node (lf 35736342749213) (lf 1581121) (lf 13577312605488242360368) (lf 17047715966)) (node (lf 127005875298439) (lf 1695939) (lf 3318163) (lf 127005875298439)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 6376005711) (lf 3522841)) (node (lf 95118293049477) (lf 3959857203) (lf 14967070879) (lf 3490133)) (node (lf 1261025489527668744) (lf 16845856923) (lf 128108608430249) (lf 16912711708)) (node (lf 811043) (lf 125907840344261) (lf 16577781943) (lf 811043))) (node (node (lf 13221601413) (lf 15906250925) (lf 62127843418185) (lf 3162411)) (node (lf 82209907429036952849055752) (lf 1387141674136010772) (lf 6913040483) (lf 3309923)) (node (lf 120407194820755) (lf 139100905971885) (lf 2056427) (lf 16644472884)) (node (lf 99517145063557) (lf 927851487757353094) (lf 16980484285) (lf 99517145063557))) (node (node (lf 1122313) (lf 11879702695) (lf 186923151294484) (lf 3473719)) (node (lf 3556941843) (lf 855785096552530086) (lf 1062975421309026468) (lf 3375473)) (node (lf 8117414155484147122316) (lf 69823216705567) (lf 69826572574799) (lf 16644866148)) (node (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 2089209) (lf 88858040197222780681601030))) (node (node (lf 110512261111943) (lf 62125695672361) (lf 6241869853) (lf 3375433)) (node (lf 99516339626117) (lf 106115288604825) (lf 57731273498697) (lf 3359103)) (node (lf 35736342732817) (lf 1441187619047702560) (lf 1007667) (lf 35736342732817)) (node (lf 22542605918217) (lf 1679437) (lf 3514795) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 100949364644900102929432590) (lf 3293473)) (node (lf 1171471) (lf 12550840499) (lf 1827037) (lf 3424599)) (node (lf 828750302635262088) (lf 35738222026781) (lf 132506789159081) (lf 12080930868)) (node (lf 1859747) (lf 1026932878448541828) (lf 2056315) (lf 1859747))) (node (node (lf 1105927) (lf 12684992653) (lf 114912858284177) (lf 3326251)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 1876069) (lf 3457381)) (node (lf 33537319477269) (lf 9298023808194401697964) (lf 13429734148749316948012) (lf 16644489270)) (node (lf 125905692565637) (lf 40136939708425) (lf 69827243532351) (lf 125905692565637))) (node (node (lf 22541666164741) (lf 11745419407) (lf 14564270233) (lf 3375425)) (node (lf 1677893637) (lf 1107989974287311014) (lf 13208364209916567371846) (lf 3482023)) (node (lf 122608365592731) (lf 106115691372703) (lf 132507192058063) (lf 2031723)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 2040049) (lf 100617059377319))) (node (node (lf 110511187370117) (lf 62126769446953) (lf 14832853149) (lf 3490121)) (node (lf 204819) (lf 9150449853405433594024) (lf 57731273269289) (lf 3473791)) (node (lf 88521357631633) (lf 1614019) (lf 2023651) (lf 88521357631633)) (node (lf 10920940892388331929608) (lf 6241755205) (lf 3293449) (lf 10920940892388331929608))))) (node (node (node (node (lf 1106053) (lf 128104447402121) (lf 15906480325) (lf 3211543)) (node (lf 110512261243017) (lf 97318390276241) (lf 139103053652125) (lf 3342667)) (node (lf 450579) (lf 94905178124558541550665754) (lf 13282128667113555558440) (lf 92369177608216)) (node (lf 88521223381137) (lf 5167980613) (lf 2056371) (lf 88521223381137))) (node (node (lf 4630814725) (lf 4094042157) (lf 16040714439) (lf 3309863)) (node (lf 113810124972175) (lf 1482805) (lf 1810641) (lf 3195229)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 893035) (lf 2064547)) (node (lf 55528894308389) (lf 6912860231) (lf 16980599003) (lf 55528894308389))) (node (node (lf 581639) (lf 3288719399) (lf 16174948553) (lf 3391797)) (node (lf 10403094675) (lf 1499191) (lf 13134568226422340206628) (lf 3457383)) (node (lf 86322065875085) (lf 69823350956091) (lf 139104127590573) (lf 16913006656)) (node (lf 1368103) (lf 12101532530700077023240) (lf 1720444884026638398) (lf 1368103))) (node (node (lf 40134926082057) (lf 1450033) (lf 6376104027) (lf 3522881)) (node (lf 83417800140907063963435012) (lf 136901614297269) (lf 9076870068535266394278) (lf 3424627)) (node (lf 999903581619609742) (lf 140200551833775) (lf 62129856946225) (lf 16913399920)) (node (lf 127004935774343) (lf 1695949) (lf 3227907) (lf 127004935774343)))) (node (node (node (lf 1335431) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 3424537)) (node (lf 86321394720901) (lf 8855301943827363070096) (lf 8523604047) (lf 3391829)) (node (lf 10256632915856673882118) (lf 12819325083) (lf 132506789404873) (lf 16912678936)) (node (lf 12953329817) (lf 5167947781) (lf 16712130791) (lf 12953329817))) (node (node (lf 13221568645) (lf 11879686309) (lf 8781650092566125265038) (lf 3457321)) (node (lf 927837190414786694) (lf 1387141674136125476) (lf 1712289) (lf 3514795)) (node (lf 120407194837147) (lf 106115557138589) (lf 1941739) (lf 16644374568)) (node (lf 88255274378863047984037892) (lf 127007083520135) (lf 9372081034554964132026) (lf 88255274378863047984037892))) (node (node (lf 11208351879) (lf 7449600047) (lf 22817767492) (lf 3359031)) (node (lf 945853788618653843) (lf 105015777091763) (lf 1062977070778040516) (lf 3178861)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 1957999) (lf 17047249022)) (node (lf 56628540153895) (lf 119310502125705) (lf 9408965512754617893054) (lf 56628540153895))) (node (node (lf 110510650499207) (lf 62126769446959) (lf 16846119067) (lf 3227975)) (node (lf 86321931657349) (lf 101716973658265) (lf 9076870067985174806694) (lf 3187075)) (node (lf 35736342749209) (lf 35738356260913) (lf 13577312604388730732592) (lf 35736342749209)) (node (lf 6715398561535624495238) (lf 1794255) (lf 3326211) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 385069) (lf 7449731143) (lf 3440925)) (node (lf 112711552966797) (lf 3557187603) (lf 14966972575) (lf 3539285)) (node (lf 101715094446217) (lf 9224227824150620029082) (lf 136904835899593) (lf 98966650126366)) (node (lf 1351843) (lf 125907571875973) (lf 16712130745) (lf 1351843))) (node (node (lf 11074183301) (lf 12684992677) (lf 62127843385361) (lf 3195179)) (node (lf 79724190736521) (lf 103916265447589) (lf 13060772241828668530722) (lf 3342691)) (node (lf 981886983818403986) (lf 139100905971869) (lf 1941613) (lf 16912908340)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 1139548160517701820) (lf 125906229469349))) (node (node (lf 22541666164743) (lf 12819243183) (lf 778311) (lf 3506487)) (node (lf 29139004497941) (lf 9076653869361651925158) (lf 1062977070777794724) (lf 3408241)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 69826572574767) (lf 16913301604)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 2072825) (lf 88859811084653856798556166))) (node (node (lf 84122371432581) (lf 35737416605713) (lf 6241755165) (lf 3408201)) (node (lf 702645114753925252) (lf 136902151184553) (lf 57731273498665) (lf 3383707)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 811059) (lf 35736342700049)) (node (lf 10920688686960707141640) (lf 5436448837) (lf 3547567) (lf 10920688686960707141640)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 14027448519) (lf 3178789)) (node (lf 9961593097067841052678) (lf 12148170899) (lf 14967054545) (lf 3473751)) (node (lf 972865490711117960) (lf 35738221977645) (lf 136904835670185) (lf 12886237248)) (node (lf 1351717) (lf 1630279) (lf 8523833435) (lf 1351717))) (node (node (lf 73735) (lf 15906349229) (lf 14027448465) (lf 3359023)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 59930162520101) (lf 3539301)) (node (lf 51131384602653) (lf 9298023808194401632412) (lf 13429720636300764741676) (lf 16912924726)) (node (lf 125906229436549) (lf 44535120453641) (lf 69826438225983) (lf 125906229436549))) (node (node (lf 40133852209157) (lf 16040452263) (lf 16711884953) (lf 3408193)) (node (lf 3556974613) (lf 1107989974220161190) (lf 13208364209916567371814) (lf 3506545)) (node (lf 855771900802187406) (lf 140200686117047) (lf 140203773452495) (lf 2031851)) (node (lf 96218610196615) (lf 647245) (lf 2040001) (lf 96218610196615))) (node (node (lf 110512261111941) (lf 62125695639569) (lf 139103053766813) (lf 3539273)) (node (lf 253977) (lf 9150449853405433495704) (lf 62129454227529) (lf 3506559)) (node (lf 10805829789) (lf 1630403) (lf 2023635) (lf 10805829789)) (node (lf 10920940892388331913224) (lf 7315497029) (lf 3244303) (lf 10920940892388331913224))))) (node (node (node (node (lf 1204357) (lf 128105521160329) (lf 13758931085) (lf 3293463)) (node (lf 7379454313395251101828) (lf 132503030833321) (lf 1826911) (lf 3359055)) (node (lf 253959) (lf 12819341499) (lf 136904835916005) (lf 105563317338136)) (node (lf 10805813401) (lf 6778593349) (lf 1859763) (lf 10805813401))) (node (node (lf 9463472261) (lf 7315267629) (lf 13893165199) (lf 3375401)) (node (lf 96217938911367) (lf 33538661834789) (lf 1810593) (lf 3293533)) (node (lf 50031738724379) (lf 139100906021045) (lf 909419) (lf 17046986878)) (node (lf 55528088969221) (lf 6912794631) (lf 16980598971) (lf 55528088969221))) (node (node (lf 4765048839) (lf 4228259887) (lf 14027399313) (lf 3473717)) (node (lf 14161191059) (lf 3691405351) (lf 13134550210374361710628) (lf 3506535)) (node (lf 121506572230805) (lf 35738356211759) (lf 139104127393965) (lf 139650862661696)) (node (lf 30239724216359) (lf 12101532530700077006856) (lf 14093884496544365527102) (lf 30239724216359))) (node (node (lf 79790579942186610048679940) (lf 26941189333009) (lf 8255152219) (lf 3547567)) (node (lf 86321931657363) (lf 101717107875993) (lf 8781695141208057757862) (lf 3539315)) (node (lf 999903581552459918) (lf 9371810785588751548590) (lf 13577312605488510992464) (lf 2064632)) (node (lf 100617059360903) (lf 1679555) (lf 3252619) (lf 100617059360903)))) (node (node (node (lf 1597575) (lf 8560118005452542083208) (lf 1695823) (lf 3473689)) (node (lf 95118293082253) (lf 1466419) (lf 8523603999) (lf 3424597)) (node (lf 1253401) (lf 16845889723) (lf 136904835915977) (lf 10940022812)) (node (lf 303139) (lf 6778560517) (lf 16712130743) (lf 303139))) (node (node (lf 10000375941) (lf 12685025453) (lf 1712209) (lf 3506473)) (node (lf 18143082831881) (lf 1387141674136125460) (lf 999920078052524192) (lf 3195235)) (node (lf 120407060603027) (lf 139101174472885) (lf 1958123) (lf 16912810024)) (node (lf 99517413531813) (lf 127007486173319) (lf 16980599021) (lf 99517413531813))) (node (node (lf 13355835527) (lf 7449468943) (lf 22817767444) (lf 3408183)) (node (lf 1220629) (lf 101717107957927) (lf 1062977070778040484) (lf 3309933)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 69826572574823) (lf 16644636744)) (node (lf 56627600613383) (lf 128107668906181) (lf 17114833145) (lf 56627600613383))) (node (node (lf 92919001325703) (lf 35737416605737) (lf 9224371956933029675162) (lf 3293511)) (node (lf 99516339658901) (lf 136901614280873) (lf 1908841) (lf 3219847)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 16175194349) (lf 35736342749201)) (node (lf 8486285992611741450374) (lf 1794243) (lf 3350935) (lf 8486285992611741450374)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 5302181903) (lf 3178785)) (node (lf 918828891648401540) (lf 3959873587) (lf 1144036915530023070) (lf 3359063)) (node (lf 119307280490633) (lf 1548349) (lf 136904835899561) (lf 16644292638)) (node (lf 1368227) (lf 125907840311429) (lf 16712016057) (lf 1368227))) (node (node (lf 13221666949) (lf 11611185293) (lf 12396576851988690042896) (lf 3244331)) (node (lf 114908697059465) (lf 101716973625493) (lf 15504023779) (lf 3375461)) (node (lf 981886983952621714) (lf 139100905906333) (lf 62129722662989) (lf 139650057355316)) (node (lf 125905424130181) (lf 1646665) (lf 2089087) (lf 125905424130181))) (node (node (lf 40134925950983) (lf 16040468655) (lf 22952001606) (lf 3522871)) (node (lf 1946361877) (lf 1107989974287311026) (lf 1892455) (lf 3441009)) (node (lf 1302559) (lf 106115691405495) (lf 69826438291535) (lf 16644882534)) (node (lf 88859811120682653817520134) (lf 8560262138234951729288) (lf 2072817) (lf 88859811120682653817520134))) (node (node (lf 110510650499205) (lf 62126769446957) (lf 1567303803656044572) (lf 3424585)) (node (lf 810731505810817156) (lf 136902151184537) (lf 62129454243913) (lf 3408255)) (node (lf 10625473221738958618640) (lf 1441187619047604256) (lf 203417839222834) (lf 10625473221738958618640)) (node (lf 10920940892388331929636) (lf 6241787981) (lf 3383707) (lf 10920940892388331929636)))) (node (node (node (lf 4630618117) (lf 1053944579064430754) (lf 16040730831) (lf 3309861)) (node (lf 87420906365063) (lf 12550856883) (lf 1827033) (lf 3490135)) (node (lf 972878685320454292) (lf 35738221977629) (lf 9150666052579048063176) (lf 2031651)) (node (lf 29140078370853) (lf 5302198343) (lf 8523833403) (lf 29140078370853))) (node (node (lf 2617319431) (lf 15906218125) (lf 14027432137) (lf 3457327)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 55531981545509) (lf 3359079)) (node (lf 51131384569877) (lf 1564735) (lf 132507057823949) (lf 13087801408)) (node (lf 6641602578041397330052) (lf 44535120437257) (lf 1720444884832075870) (lf 6641602578041397330052))) (node (node (lf 40134925950981) (lf 12819226767) (lf 136903761928345) (lf 3440961)) (node (lf 1946329093) (lf 106115288719541) (lf 13208337187768711561254) (lf 3539313)) (node (lf 999887088878043278) (lf 105015911309471) (lf 131407143362735) (lf 2064491)) (node (lf 127005338443943) (lf 745549) (lf 3162371) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 16980353229) (lf 3162443)) (node (lf 204807) (lf 9150449853405299277976) (lf 62129454227497) (lf 3539327)) (node (lf 88521357598865) (lf 1728707) (lf 2023603) (lf 88521357598865)) (node (lf 97318121824421) (lf 7315628109) (lf 3457297) (lf 97318121824421))))) (node (node (node (node (lf 1597573) (lf 6789194545579406164104) (lf 14832738445) (lf 3375385)) (node (lf 42333143965709) (lf 8855301943827497320616) (lf 8523604059) (lf 3342673)) (node (lf 450591) (lf 12685107355) (lf 128108608659657) (lf 109961363914776)) (node (lf 10805813393) (lf 4899512325) (lf 1728691) (lf 10805813393))) (node (node (lf 10000343173) (lf 4094009381) (lf 16040845519) (lf 3408169)) (node (lf 113810124955783) (lf 33538661834773) (lf 1777873) (lf 3342685)) (node (lf 87421711769747) (lf 139100906021021) (lf 876643) (lf 98967321215016)) (node (lf 55528894341157) (lf 12027736546106405347334) (lf 17114816699) (lf 55528894341157))) (node (node (lf 11208302727) (lf 7449485359) (lf 14698569875) (lf 3506485)) (node (lf 12013756563) (lf 4228309031) (lf 13134568226422339960868) (lf 3539303)) (node (lf 121506572181645) (lf 69823350956087) (lf 8855504637150434525356) (lf 2031811)) (node (lf 56628003282983) (lf 114912455614661) (lf 17114718399) (lf 56628003282983))) (node (node (lf 79791760533807327459983364) (lf 62125695688745) (lf 14967070931) (lf 3178821)) (node (lf 99516071190675) (lf 136901614297257) (lf 9076843046387410583718) (lf 3252619)) (node (lf 1318945) (lf 9371810785588751483038) (lf 13577312605488510992432) (lf 17047683198)) (node (lf 127005875364007) (lf 1794253) (lf 3293443) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 5436465223) (lf 3490073)) (node (lf 112710479126669) (lf 3691421747) (lf 69825364353055) (lf 3473749)) (node (lf 2214797321) (lf 12550824091) (lf 136904835915945) (lf 16644276252)) (node (lf 319523) (lf 11953940561512800755716) (lf 17114783927) (lf 319523))) (node (node (lf 11074117765) (lf 11879686285) (lf 62127843434569) (lf 3522857)) (node (lf 82209907429036952849072140) (lf 1387137825643986964) (lf 1859683) (lf 3228003)) (node (lf 120409073885339) (lf 103915996946589) (lf 1925347) (lf 105565196386356)) (node (lf 125905692598437) (lf 1035941177416278210) (lf 16980484317) (lf 125905692598437))) (node (node (lf 891803995215036551) (lf 91277957943850287122137102) (lf 22817570836) (lf 3424567)) (node (lf 1946329107) (lf 105015777091751) (lf 1044961022799544484) (lf 3342701)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 62129856897071) (lf 16913072200)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 2089213) (lf 56628540203047))) (node (node (lf 110511187370119) (lf 26941055115281) (lf 1810525) (lf 3342663)) (node (lf 99516071190661) (lf 136901614280857) (lf 62129454243941) (lf 3416479)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 1007715) (lf 35736342732825)) (node (lf 1384489) (lf 1053962173398220994) (lf 3416479) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 7449862223) (lf 3244321)) (node (lf 918828892453707908) (lf 12282405043) (lf 14967087321) (lf 3408215)) (node (lf 119309428007061) (lf 35738222026805) (lf 128108474212521) (lf 16912728094)) (node (lf 1466531) (lf 918844288368394372) (lf 1121531562716496056) (lf 1466531))) (node (node (lf 13221798021) (lf 15906218149) (lf 14027448521) (lf 3309867)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 8634112179769926238370) (lf 3391845)) (node (lf 1286173) (lf 7084401006900703232156) (lf 62129722662957) (lf 126456051843126)) (node (lf 125906229502117) (lf 44535120453701) (lf 69827243663455) (lf 125906229502117))) (node (node (lf 13745036271621) (lf 12819226791) (lf 16711885001) (lf 3391803)) (node (lf 29138736029701) (lf 1107986675685277862) (lf 61029808365639) (lf 3457393)) (node (lf 122606218076303) (lf 106115691372719) (lf 140203907735783) (lf 16913317990)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 2072769) (lf 88859811120685952352403462))) (node (node (lf 92919001325701) (lf 35737416572945) (lf 16980353243) (lf 3457353)) (node (lf 810733704834072708) (lf 136901614182553) (lf 62129454243881) (lf 3441023)) (node (lf 88521357631641) (lf 1441187618913386528) (lf 2056439) (lf 88521357631641)) (node (lf 10920940888539839889416) (lf 7315529805) (lf 3178761) (lf 10920940888539839889416)))) (node (node (node (lf 2483200005) (lf 1417261) (lf 14027448463) (lf 3211559)) (node (lf 113809185431687) (lf 12282388627) (lf 1827025) (lf 3539287)) (node (lf 972878684850651272) (lf 35738221912093) (lf 9150666052579047833768) (lf 2031779)) (node (lf 55528357437477) (lf 6912811079) (lf 8255135803) (lf 55528357437477))) (node (node (lf 4764803079) (lf 8707709976289488437388) (lf 114912724066449) (lf 3522863)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 57731139018789) (lf 3408231)) (node (lf 51131384569869) (lf 35738356244535) (lf 132507057823917) (lf 15772155968)) (node (lf 8412490009117514285188) (lf 12101532530700077023300) (lf 1720444884832075838) (lf 8412490009117514285188))) (node (node (lf 22541666230281) (lf 16040583343) (lf 136354006106264) (lf 3473729)) (node (lf 3557007381) (lf 101717107974313) (lf 13208364209916567142438) (lf 3359091)) (node (lf 999903581619609754) (lf 140200551866551) (lf 9372026984762365821102) (lf 2064619)) (node (lf 100616656707719) (lf 745551) (lf 3187075) (lf 100616656707719))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 14832738461) (lf 3244363)) (node (lf 450585) (lf 4228358203) (lf 57731139051561) (lf 16644177936)) (node (lf 10805829785) (lf 1859779) (lf 2056419) (lf 10805829785)) (node (lf 128104984289447) (lf 14027432133) (lf 3522833) (lf 128104984289447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb46168857d05b1 0xb0216cc29705a9 0xf4a0d8c0f10362 0x1bbc35b476b8a22) (w 0x2523b6c6d30d6f 0x36c156476f880a 0x1dce37986948ee3 0x1bcc32547758ce2)) (q (w 0xd4c0e282c88eef 0x186c31a81ab042a 0x17742f185df0bca 0x1614271461b8002) (w 0x15342df47798afa 0x124c24883ee8ef7 0x1dfe37986f08efb 0x52609380e90291))) (q (q (w 0x1ca63a082f70e51 0x1e062e985db0e85 0x1d323c1c17f0241 0x1c1a3c2c45b08b2) (w 0x1c1e3c2870908ae 0x1e1e39885d30e65 0x1e2634a86f30d11 0x1ca23c5c6ef0cb5)) (q (w 0xbc4395478d85ea 0x113a178c7290f1a 0x15d2394c4550f12 0x1caa36fc5f50dbe) (w 0x1a6a3c4c2eb05de 0x1a2a3c6c6c30db2 0x1e2c321478f8dde 0x1c1417987088f17)))) (q (q (q (w 0x1a32178c2f10e06 0x50422886130dd2 0x1c9c17b87308283 0xd1c2e042f38f12) (w 0x184e379865888a3 0xaea301c6030215 0x5dc0ae468d8afa 0x1c1620485b28e07)) (q (w 0x1b42393c64b0591 0x1e4e35e87918de6 0x1b4a2f4c5e90c09 0x1aa434046058dde) (w 0x1e5610a83e10c6e 0x11523cbc29b0575 0x17b431c4799882a 0x163c16a4639842a))) (q (q (w 0x1e760ef82d08f37 0xdd23cfc5730989 0xffc1eb47a1867a 0x1bbc32147a387aa) (w 0x1c7c3a380128f4b 0xb9417b87388e8f 0x1a4435586468f4f 0x113c3d5c2af0f53)) (q (w 0x1a3a3d7c28f0f5b 0x113c3d8c6b90db2 0xccc15d47b3898a 0x1ede0ec82d08f6b) (w 0x1bc21afc35f0439 0x1e2c1bb47b98c26 0x1a4635586908f77 0x1ef60c981950419))))) (q (q (q (q (w 0xb5a3dfc6f30d79 0x8522bdc57b0b0e 0x1e4437845878c6e 0x14440f1820e8c6f) (w 0x111c096846c8f23 0x11b614b87b4825b 0x68c13c87bb0561 0x1eee03f811a8f6b)) (q (w 0x189a3e0c3470591 0x1f1632187c38dde 0x9e427e82ab03ea 0x3ac09147c78346) (w 0x18a4374865c8f93 0x17c434e84548f97 0x1ba434c45f18ca6 0x1f3622a86f70d33))) (q (q (w 0x19d23e7c34d06e9 0x1ba432747d18dd2 0x193e2e082c90dee 0x18d43e9c6e70bc5) (w 0x8dc2a447d58002 0x8723ebc4cb099e 0x1ba431443318662 0xcc619283308c53)) (q (w 0xf8400087d30cfd 0x1f66373867e8fa7 0x19ca3edc2970579 0x132a3eec68b0dde) (w 0x150426647df8a82 0x1f8e14782c88fc3 0xc9e19383350439 0x58c0ae830b06c9)))) (q (q (q (w 0x17ae2f685ea8fcb 0x112a065c29b0195 0x8722f6c5ef0d16 0xaf415d835d0466) (w 0x16222f7c29705b2 0x1aac34e47e7853a 0x1e5e07487968d3b 0x7d23f4c0c90299)) (q (w 0x1fb627e87eb8346 0x1f8a3f7c29d0439 0x1e2c1b847f1868e 0x169c10e47f3855a) (w 0x19e635586788b4f 0x17cc30847f58c5a 0x1fde1c2844a8c23 0x178e2f285e30001))) (q (q (w 0x1a2a2f2c5f50e4d 0x13fc1e045f58f86 0x1f0e094815e8e4f 0xb52393c0630e4d) (w 0x1fe60ca81e70fde 0x16223fdc2970571 0x17cc31747fd861a 0x19562f986548c5f)) (q (w 0x77410e47ff8592 0x19262f9864883bb 0x1fea3eac7d50429 0xb8c3ed4801836e) (w 0x18d631a82149007 0xf02402c5730591 0x19fc1f0480780c6 0xc86190821c8cff)))))) (q (q (q (q (q (w 0xc8e19783230439 0xefa36bc6d90dad 0xafa404c38509f6 0x1bbc304480b8b06) (w 0x9e43f646438c86 0x15ac2f986dc8fdb 0xcc15d45f38cc6 0x203e11982ba901b)) (q (w 0x19da408c0db055d 0x31c15046778db2 0xa86046823e818f 0x1fea409c7dd089d) (w 0xb8c16c481585c6 0x20662a184cc902f 0x206e2678381089d 0x240ec5710b81))) (q (q (w 0x19022eec5df0bba 0x1b6431545df8ee6 0x204240fc60d0c57 0x14c42d348218c92) (w 0x208e09583ee8b4f 0x182e32e86e90c15 0xf62309c6130d29 0x35c0884695885a)) (q (w 0x2096093814c81af 0x1892413c6711011 0x192e32588298de6 0x1622415c0c302b9) (w 0xce2188c311061e 0x20c0914307860e 0xc8619483208673 0x159a416c2330675)))) (q (q (q (w 0x1094411482f8c6e 0xdec3be816302be 0x1fd63fa83c08efb 0x1ad2411c5330acd) (w 0xd342e046b58de6 0x15cc2614831891a 0x207c0884833855e 0x20d6031850103f2)) (q (w 0x140441bc06303f1 0x13642b785c49073 0x20ee21983c28b8b 0x16f241ec0a10179) (w 0x1ad4378483f8a9a 0x18de31b85688d6b 0x139a378c6e90ded 0x21062c58505096a))) (q (q (w 0x20523eec7dd0789 0x113a406c297101a 0x1d7c1904843870a 0x144c2cb4321865a) (w 0xcc43a1484588ae 0x212637786be908f 0x1362425c4230abd 0xf023c9c5670f26)) (q (w 0x12d427147758eea 0x115c2868596909b 0x1b5637486d4909f 0x15a2428c6c10ace) (w 0x214426d48538da2 0x2156023812090a3 0x4ca42bc76d0acd 0x130242cc15b0922))))) (q (q (q (q (w 0x1bc436044c18f62 0x1b0e36c86c28de3 0x1af23d8c8490d15 0x1e43e446bd9052) (w 0x1da424687169053 0x1ae636c86b89093 0x216e09080270239 0x21762c585050b2d)) (q (w 0xaf415d83051059 0x217e07682c0905b 0x15ac33ac6d50ce9 0x1b560308433078a) (w 0xc4a430c1e705a5 0x4a40a648638252 0x219e35e84de90cb 0x139a434c235017d))) (q (q (w 0x12140b1486b8092 0x121434b845490db 0x21c62c282b890df 0x2439c4330789) (w 0x1841e245eb8bd6 0x21de0f482d690eb 0xd9a43cc0a102c5 0xd8c1af487b860a)) (q (w 0xcee10d833a86bf 0xb4a1b1c1bb0579 0x95c16b487d84b6 0x170a12bc29705b2) (w 0x15341b9887f8f72 0x169412b821c9103 0x19d41e148838aee 0x2216219854d0ad2)))) (q (q (q (w 0xb62443c4b109b5 0x95c43d48898b22 0x1814345487b85b2 0xaf2345c5670c0b) (w 0x204c1e0480f901e 0x12341a688809117 0x70c19e82d09103 0x223e2ea8764911b)) (q (w 0x198a184c3090b11 0x9640b146638cca 0x5fc448c36105a2 0x22561af82d89127) (w 0x225e1cf84b109b9 0x21ea44cc5990b65 0xa5c15d82570bde 0x22562c7889490f7))) (q (q (w 0xd6e1ad858f05b1 0x226e023804b016d 0x211a44ec0c50b11 0xc079473f8e7e) (w 0x1bc42e148478012 0xe7c2a684df113f 0x1b0637486c09143 0x14f629e83910995)) (q (w 0x1152451c54b09d5 0x1f6433448a5873e 0x1cea334c38f07c2 0x1d4a3ecc717020e) (w 0x6fa453c74f070a 0x1dba454c02f046a 0x64c454476f8062 0x14c629885aa9153))))))) (q (q (q (q (q (q (w 0xeba1d9c37b0765 0xdfc25b43af86f6 0xec61bd83b0896f 0xe62224c37d0891) (w 0xde41cb439986f2 0x7ae0ca81ea872f 0x157a0f6c19503d9 0x14ac2a3455f8a5a)) (q (w 0x14ae29585488a8f 0x6f20dfc193037d 0x64c0e041bd8326 0x15262c688168383) (w 0xd6a063c30f018d 0x14b4425430f85ba 0x14b6291853a86b7 0x75229cc5230a71))) (q (q (w 0x63c0e841d5831e 0x75e0c781d683a3 0x12ca0c7c18f03a5 0x6340d541d38a4e) (w 0x12ce03887908357 0x213a293c2e31019 0x13c444b453b8b16 0x1e462c887f88b57)) (q (w 0x1e623bec17b0ef9 0x9ec36a47998916 0x1b5627a88a084f7 0x22122f7c2570bdd) (w 0x63430d47f989ea 0x179e2f38000831b 0x852000c5e10001 0x18cc10a45e18c62)))) (q (q (q (w 0x186e31d824e842b 0x93a318c63d049d 0x195c181424f8c7e 0x18ce33e83e08607) (w 0xf8231dc68107c1 0x1a1420c43e18d06 0x18f635781d28833 0x74a31fc6b303a5)) (q (w 0x1ac40e946578d5a 0x19f6370857483a7 0x15d2340c6e30ae9 0x1bcc30d45758dca) (w 0x106637984188c37 0x19f2181c6ef0605 0x1b642fe467d8dde 0x18c636c86308bfb))) (q (q (w 0x183a340c6e90d01 0x19942ff460f8d56 0x93e332824e8bff 0x18ca2f0c6eb0bc1) (w 0x1bb435146338dd6 0x637680008ccb 0x195a10ac6ed0429 0x1b9c31046578dda)) (q (w 0x19ae373866a8c43 0x17e231ec6e70c79 0x1aa430c45f98d52 0x19b6354866c8c33) (w 0x179a341c6a90d49 0x1aa431d45e78d52 0xfa61f480128c77 0x4a1bec37d0025))))) (q (q (q (q (w 0xdec009437986f2 0xdfe1bf801286f7 0x4a1f2c3e50025 0x1cf400943ed87da) (w 0x1a8e3a480128d0b 0xfba009c74b0025 0x1c1f740118022 0x3600683ee800f)) (q (w 0x31a1f7c199096d 0x6641bf40c7832e 0x12de0c8863e86ff 0x195a0e9c19103a5) (w 0x64431e463f8322 0x18f638d86848323 0x4a32bc7230d45 0x1e4416840138e4a))) (q (q (w 0x9ee280827a8d0b 0x131a351c1a31065 0x1e7c15546a58346 0xc7438846a98346) (w 0xa4c14887d48d57 0xac415681a10d5b 0x203c01481be8d5f 0x1adc35446b1857a)) (q (w 0x443a346a98f4a 0x1ace3ad8007001a 0x78436cc59109cd 0x1b8e1af879a8dc3) (w 0x1b96221851907ad 0x15ee2bd81df06f9 0x1b9e32286b90985 0x1664275854b0b7d)))) (q (q (q (w 0xcc15c46e98afe 0x1bb645481528dd7 0x1f52377c78f089d 0x221a379c1c7039a) (w 0x14942b347258396 0x1b34296473d8a46 0x13f43a846cd8c76 0x1d2e0eb81f48e93)) (q (w 0xf123c8c5370acd 0x13623cdc063070a 0x2fa3cfc4b10a9a 0x22c03a80070872) (w 0x10e616e82d48117 0x1fea1a8c3510b81 0x91c2df480d8336 0xa5c17d4817848a))) (q (q (w 0x14e217dc2c1057e 0x20ce29186330d96 0xaea425c2250a71 0x137216ec29705ba) (w 0x10c26e484f8ae6 0x91c1218886910b 0x16406c8110848f 0xcb4195871081b3)) (q (w 0xb7619682dc912f 0x131a196c0411109 0x16f2442c3f907fa 0xf0a294c5290a4a) (w 0xa5c21c48a180c6 0x22ae01b83788873 0xb6a456c0630221 0x1640fd48af83ce)))))) (q (q (q (q (q (w 0x207c0fd48b1834a 0x1bb417d481f8222 0x22ce19e85c08ddb 0x17b2455c1931155) (w 0x16742df43f387e6 0x1f2e3e581f8916b 0xdd2305c60b0221 0x11ec359487f90fe)) (q (w 0x16942d9447b8906 0x1c9420984dc916f 0x13760e584b109e6 0xb8c3fd8527037d) (w 0x17962f28624837f 0x1dfc45cc54b0b85 0x65c0c982b89177 0xf52386c70d0656))) (q (q (w 0x7aa3d1c7a30732 0x22f627384e104b6 0xf3a1f7c52f07dd 0xf3a297c3d70056) (w 0x1bac15d48bf8732 0x23061cc83d08dd7 0x157a430c36110c1 0x73c16448c3883a)) (q (w 0x66c15e41cf868a 0x9ce1398376918b 0xaea169c1d905a5 0x97405548c781da) (w 0x1244464c15f02ba 0x51c04b48cb87d6 0x2f4117802d080e 0x164443b41478172)))) (q (q (q (w 0x1fe61cf87f8880f 0x48a435c04710d5 0x5f4090407380e6 0x15342e1412380d2) (w 0x1774333838e919b 0x199e2a185b2871f 0x104c2a9859d0f29 0x1dfc22a85c30b82)) (q (w 0xe142f648cf8ee6 0x141425a84ca8bdb 0x21f612f887c91a3 0x17aa469c1e91081) (w 0x23561f080f901fa 0x15441ce87990831 0x1e3426c44198ee6 0x1e661c287b28f1b))) (q (q (w 0xf0a46bc4b109e2 0x12c0b143c38ce2 0x1304227404b85a2 0x200619788008983) (w 0x130a46cc27d0ad1 0x162246dc4b109de 0x1dc3e448dd896a 0x237e3d482ac8f93)) (q (w 0x1382470c26102c5 0x2a40b148e38752 0xbac0d982c091cb 0x23a621684ac91cf) (w 0x58a04bc217012d 0x37c15648eb883e 0x23be11b81bc91db 0x46a297c52f117d))))) (q (q (q (q (w 0x960758153004a 0x1eea45fc6490d75 0x190415647bb82fa 0x1f408c48f18dbe) (w 0x5fc08e417d82fa 0x23d613b837491e7 0x12b247bc4b5099d 0x237c22748f98926)) (q (w 0x23ee2ef82ac91bf 0x15a247ec50f0b2d 0x20c35848ff84f2 0x240e037811a9203) (w 0xb5a482c2e90b2d 0xa7c16b4907852e 0x133c47784ca9213 0x110e22183d891df))) (q (q (w 0xb6a485c06f0241 0x17e431147a18f42 0x24360f082d68bf3 0x11742c685131209) (w 0x6cc07382bc88bb 0x11640418120921f 0x2406480811e9223 0x6f2489c62103ad)) (q (w 0xb7c15d4915846a 0xb7c0d987da922f 0xcfc06087d48fb7 0x157a0e7c2c9039e) (w 0xa6415c433f84aa 0x16443f342998366 0xde01b81bc8fcf 0x22da48cc4b50dc1)))) (q (q (q (w 0x17aa45bc21d064e 0x87248dc0d101c2 0xd841ae83310cce 0x4ce18581328ccf) (w 0xc2e21b843d0019 0x81a48ec3050439 0xab2013c033004e 0x4cc0ae46ad8d5a)) (q (w 0x246628489188267 0x1a0634086f70b81 0x81a44ec30d1139 0xd5c169491f845a) (w 0xb4412982089243 0x7641b082d09247 0x21360f3884c924b 0x2062493c05f0221))) (q (q (w 0x227c26d4929836e 0x24ae2018396913f 0x5f2496c6f508a1 0x1b408c492f85d6) (w 0x102411e85469263 0xce622c83389267 0x1c7639085d30e39 0x20f2390c58d1209)) (q (w 0x20c08d483d84fe 0x24d62cd867c920b 0x218a426c5911099 0x1ea42264937853a) (w 0x4ac29885888f53 0x2182063c311018e 0x162c46e45318b22 0x2376175890e90c3)))))))) (q (q (q (q (q (q (q (w 0x1e7a487c2e51261 0x13fc3cd479f89de 0x1b3629186cc8f37 0x1062374c5770dd1) (w 0x85c14544198916 0x15e427442898512 0xa6c46e428b89ca 0x13a6279872489cb)) (q (w 0x10621f9c3f507e5 0xd43d14419885e 0x20437f472587aa 0x24cc0a940818e56) (w 0x30419687d48f47 0xabc155824505fe 0x18bc32487e303ea 0x1c740e5828f0caa))) (q (q (w 0x7d411182aa848b 0xa3c3178649048a 0x17940fa42238396 0x72c27982470496) (w 0x3042f3424589d2 0xabc2628021065a 0xa3c31387a50d6e 0x1c7427981a30962)) (q (w 0x88c00b82ae848f 0x212a111c28f0c92 0x131426183fb0ac6 0x7dc0fa82230d76) (w 0x161c2f086cb048e 0x91425881cb09e6 0x13a429281a3051e 0x167c2ba42458e3a)))) (q (q (q (w 0x91c1fd8832848f 0x130c2b18225048a 0x137411186bb098a 0x7dc0fa84e90a4a) (w 0x88e25881cb09e6 0x112a112c1a9055d 0x92e1c282478fba 0x1312196c71d071d)) (q (w 0x136a1c7c2af117e 0xe7c26c44dd900a 0x137a292c4b109d3 0x74c1d0854d0082) (w 0x10641f0863b0bd6 0x231a2b1c71d0f7e 0xc07b457585d6 0xe8c3e9459f8012))) (q (q (w 0x179638e845501f2 0x1c742ee860101c5 0x1ce077807281c7 0x3fc081810901c5) (w 0x180624085b281c7 0x1aee12182490ad1 0x245a3e9c6b70d45 0x5cc13947d5852e)) (q (w 0x97411c891c84e7 0x57c381814b029a 0x18de31b85c284bb 0x1f76001806b1181) (w 0x20162cd84870b79 0xe9a419c18102b9 0x122c3ca484b8cde 0xdba45fc71d090e))))) (q (q (q (q (w 0xa443b848c18cc6 0x1abe38e86ae8ee3 0x1772379c71d0de5 0x1c7400045dd8e3a) (w 0x17ae38e85ea8003 0x179a2f1c71d0bc5 0x1c742c345e78e3a 0x18e638e86388b0f)) (q (w 0x178231ac71d0c69 0x1c7410a45e18e3a 0x1e5638e8794842b 0x2352463c71d119d) (w 0x1c740e748cf8e3a 0x1ab638e86ac839f 0x83a38ec71d1235 0x1cda46ac06d03be))) (q (q (w 0x3ac3a347378b16 0x188c0c748dd81ca 0xb9439d49178bce 0x1de416b491b8e16) (w 0x24ce06d87f2923b 0x12d40f0850909c5 0x24ee1cf879e9273 0xcc017813502a1)) (q (w 0x17742fb4135800a 0x6ac2f3861c927b 0x18d431081d08357 0x187624585c283a3) (w 0x1f243a3806d0241 0x24fe25887988f93 0x8224a0c5eb07c1 0x138a104c20f0052)))) (q (q (q (w 0x250e2c2857d0a22 0x251611e823b02a5 0x95a0eec19503b9 0x7c0d5494785c2) (w 0x180a4a4c2ab055a 0x86c19b46038002 0xb7c3fd494b842e 0x1b8c0ec87ee929b)) (q (w 0xb841b147ef85a2 0xd7c2e5436381de 0x23b618e88ec8b97 0x24324a7c3831281) (w 0x164449c490d8b22 0x254e02483b092a3 0xe9a4aac1a303f5 0x1f8a335c67f0cd6))) (q (q (w 0x8a412249578396 0xa3c4ab82ab069e 0x18943df87770f4a 0x68c31386b70986) (w 0x7ea122c4f30962 0x1f14155434f8f8a 0x1f160d1828f03f6 0x212a4acc39b0515)) (q (w 0x174c3af484b8bd6 0x133401b84ca8ebf 0x256e0758118806f 0x4724aec39b08a9) (w 0x3941bd495f81ce 0x60e0c1811b01d6 0x1e0a4b0c4570761 0xb424b1c08308b2)))))) (q (q (q (q (q (w 0x1e2c1b7496585ca 0xa4414986f28f17 0x25a60d081fa92cf 0xb2249ec93d00cd) (w 0x19543df884f909e 0x25b62be82b892d7 0x7d24b7c06303f5 0xd341b749718de6)) (q (w 0x7fc0fe84d292e7 0x7fe1cb84d083fb 0x1af63f586bd110d 0x1bba3f5c19b0561) (w 0x14d43ca497581b6 0x182c1bb49778a6e 0x25e63e6883e8c17 0x68c155497b873e))) (q (q (w 0x25fe3dc836e92fb 0x13424c0c0db1085 0xe1437749838336 0x67c13681fa930b) (w 0x6941c684c484db 0x261e1a188b4898b 0xfce29a83f30ad5 0xf12207c40f08a9)) (q (w 0x1114256498980c6 0x18d40e485e29317 0x3e407e85ea931b 0x26461fa856a931f) (w 0x264e1a583430b0d 0x1d6a412c0e51049 0xc40a9475b8ebe 0x1ac635881188ebf)))) (q (q (q (w 0x20fc4cac56f09b5 0x1dc4ad49978a9a 0x2666015839692b7 0x11d20e4c1c90bcd) (w 0x122c319c6330d42 0x67e0cf85868d43 0xe9c01f804503f1 0x105c2088568807f)) (q (w 0x4e609c836e808b 0x17aa208c3df08e9 0x105e1f081030212 0xccc30084c9057d) (w 0xf4e22283d28993 0x1bb619984810dd9 0x1c5c2c883590871 0xd663ab873b0e86))) (q (q (w 0x7dc0fd824303ad 0x5740a180b88873 0xee4196499b813a 0x6c088499d8036) (w 0x268618e82b0933f 0x268e18d81a70561 0x20141d384d70dbd 0xe9e3bf83df08ca)) (q (w 0x135e07682e108d9 0x26961c3839d1281 0x1e524d3c4590f75 0x1b7a4d4c3a3038e) (w 0x223446643018602 0x1d6c441488d932e 0x26ae0f484e69107 0x15dc2cc88b305a9))))) (q (q (q (q (w 0xd5c0ca821c9167 0x1d6c16a82d706aa 0x11c42398940935b 0x7c0fd49af81ba) (w 0xe0c1f0401f802e 0x99613286349363 0x26ce0ce831b0561 0xf821a8c59d06a1)) (q (w 0x170c2e084130b36 0x6324dac6390827 0x26de0d1828f033a 0xbfe2ce82ff0b81) (w 0x99e13882670c69 0x25c2132c26f04c9 0x7da137c31b062e 0x18d41328243127a))) (q (q (w 0xd2431a42658bc6 0xf6c20842718682 0x1bcc13281f48683 0x113c1fc832c84cb) (w 0x26c42254411889a 0xb1e163836e927b 0x25c61c183a11349 0xee020803b03ed)) (q (w 0x7de31983fd1321 0x180a4c8c02f1229 0x118c0fb49a58082 0xfec3664045808a) (w 0xfee15286de83ef 0xf02132c29104c9 0x26ba1d0c3a100aa 0x150c0de46df819e)))) (q (q (q (w 0x8763ad821c935f 0x17ba342c75b0d09 0x1d6c19345ef8eb6 0xc8e3ad8322864f) (w 0x1df23ebc75b0fad 0x1d6c1af477d8eb6 0xcc63ad833086bf 0x225243dc75b10f5)) (q (w 0x1d6c37148958eb6 0x1e3ad80068dc7 0x42006c75b0019 0x1d6c04540118eb6) (w 0x199e3ad86668117 0x22da185c75b0615 0x1d6c12e48b78eb6 0x172e3ad85ca84bb))) (q (q (w 0x1fba0eec75b03b9 0xa54180475b8eb6 0xc06113874a852b 0x15aa301c0c10c05) (w 0x21f42e5474b84f2 0x1fbe13c87628b97 0x21f614b82e11201 0x1ac2376c17b0dd9)) (q (w 0x195a358c2e1052e 0xc2c00389018022 0x67a4d8c43d086e 0x36c399419f8bce) (w 0x20c28c84429373 0x26e64dc870a8887 0x65e0cb81930579 0x58a15ec6d70acd))))))) (q (q (q (q (q (q (w 0x1cea053c0a70266 0x26ee385813381fe 0x1c2a47bc50911ed 0x3448049bd81fe) (w 0x11644824007800e 0x2524110836e801b 0xc6c2c342218556 0x116408f4901862e)) (q (w 0x20c37249058106 0x116422146e588b2 0x16842c785ca8887 0x23404785468b43) (w 0x1922a3c1530b66 0x1ec4292406584fa 0x203c2d083308b97 0x168614b87d5032e))) (q (q (w 0xb4a3d8c1b311ed 0x1f54197832306be 0xa04142821c85a7 0xcbe08185e28503) (w 0x25324a4c4591315 0x6b44d6498b8366 0x8724dfc2c10d1a 0x151a1aec36106ba)) (q (w 0xaec16085830366 0x102404a49c18666 0x6b42ea85470b66 0x239c0a982c10b06) (w 0xccc07681b10aea 0x384301440985d6 0x15d61af875a8a8f 0x2532301c12b04b9)))) (q (q (q (w 0x294027475b835a 0x25142d948e783b6 0x270e093825c928b 0xaaa4e2c0230821) (w 0x23624e3c31b034e 0x27260ba88d98866 0x43448d89110e9d 0x8c18d81aa9237)) (q (w 0xd561aa821c8357 0x24324e5c38d1281 0x219410e49cd852e 0x16143704865864e) (w 0x1c124e7c511121a 0x27040d680950b06 0x6c416081530576 0x249649283308e0b))) (q (q (w 0x2706198835d0f6d 0x83a4e8c3130439 0x17ac49e42818502 0x24f606e80cf0dbe) (w 0x63a1aac35706a9 0x424197418f8492 0xcbe2c889468493 0x240a1abc4591215)) (q (w 0x12044e1490388b2 0xe1c4a7494782fe 0x1f5440789c0929f 0x267e0b7899e8fab) (w 0xd724e0c35d12c9 0xcc43ce894d035a 0xcc4129820693a7 0x78c284820c93ab))))) (q (q (q (q (w 0x246e0bf891a93af 0x2e175800b13a5 0x24d248dc91b0e2d 0x166c31949d3896e) (w 0x24e24ecc3a3107e 0x24e62c8891906b6 0x24341e5829d0501 0xa0628c81e1139e)) (q (w 0xf2e1ae87c30439 0x159a28cc81706dd 0xc9c4a247c38aa6 0x161416d836106ba) (w 0xd8447048178afe 0x238637084e306b6 0x11524a2c3f90c65 0x19f23bac39f0eea))) (q (q (w 0x61400649db896e 0x1f8c0c785c293bb 0x253c2f589d2831f 0xcb24e9c387070a) (w 0xabc1fc8023097a 0x17ac4ed432d889e 0x1c64401871e897b 0xd7416c41938326)) (q (w 0xc8c16081ad0d1a 0x115c2cb42c19122 0x354384468d8a36 0xb043c347198e1e) (w 0x1c5a160c19302f6 0xb06160871308da 0x1d9438c88930661 0x152414b80cd0576)))) (q (q (q (w 0x33414b880f06ba 0x1c542e987168e27 0x3340c987870e26 0x1214066848d0582) (w 0x1d9c2c782d28583 0x116c08e42d3852e 0x17443b44713830a 0xb4e23682d31007)) (q (w 0x1cc439a85cd0e65 0x1d922e6c19305a6 0x168606687670b42 0x174c14b882d0a91) (w 0x16861b480cd0b42 0x168239ac0cd10f5 0xb042e68787090a 0x11b43b242c1819a))) (q (q (w 0x47a2e6c0cd0b43 0x1dd402881190952 0x1d54482874d070a 0x1c643ed8751139a) (w 0xb0606682c10b9a 0x21ea254c68d114d 0x3342c681930b6a 0xb063c382c106d2)) (q (w 0x250c168825f06b5 0x17360f089cf121a 0xa5c40788950ecd 0x225439a4775819a) (w 0xa5c3ba858d101e 0xb043c38369019a 0x1d92160c0cd0326 0x3343a082dd85ba)))))) (q (q (q (q (q (w 0x11b419587428e6b 0x21ea3bac2970576 0x224e14b880f135a 0x3340c987350b1a) (w 0x176c39747358b6a 0x1cd639a872f8e62 0xc3e3b3830f0e81 0xc823a2c8950e89)) (q (w 0x203c3a289219242 0xa5c187858d0576 0xb0439a872f019a 0x1d6a160c0cd0326) (w 0xc3e1b0835d0646 0xc3c397c0fb0e29 0x1d1c0ef871f05a2 0x3b407480f10e12))) (q (q (w 0x231449f45a18b42 0x1d4414b89050e9a 0x1cd64e687550fb6 0x1c7c14b87d50ec9) (w 0x1cd639a87090e5e 0x1d160d6891f12d9 0x233215bc2b713a9 0x17543b084c30d6a)) (q (w 0x129425885b30a66 0x66c49f874d1222 0xadc4c5894d0ea2 0xd7438a848d0eca) (w 0xcf416b85770e8a 0x1d54036879d03be 0x3bc07389cd0e8e 0x502252c71f052e)))) (q (q (q (w 0x21e2398389010e 0xd7444187b713a1 0x253407981ad0186 0x1c7c14b89250dd6) (w 0x1c243978765094a 0xb042d08735094a 0x1c7c1988764894b 0x15d412b81ad0572)) (q (w 0x1c7c25287670b1e 0x95c19144a5852e 0x15ec1bf87fc8987 0xc3c07480f106ce) (w 0xb5c0ca81df1126 0xa5c2da854904ae 0xc3e252858d06d2 0x22520c9c19305a5))) (q (q (w 0xc8c0098815035a 0x95c16b819503be 0xc3c0c980e901e2 0x64e252858d052e) (w 0xf941f485d3000d 0x17643b142d387da 0x3bc07382d2861f 0xd9e4a7844e85a7)) (q (w 0x137c35f878f01f2 0x153407e84870916 0x1d3c3b1839f0daa 0x1c2c3ab868d0bb2) (w 0x220c2c4437f8b1a 0x3cc0d683ef018a 0xcc429388151316 0x77c44982d306fe))))) (q (q (q (q (w 0xb5c19e81c3032a 0x16d44e6854904ae 0x12942c682970582 0x1a343a742c18326) (w 0xdfe198880285a7 0xf9615d83311059 0x95c16b819506fd 0x4a1bfc2970b1a)) (q (w 0xfbc2ba821d113a 0x149c40a898b035a 0x6540ef83e506fe 0x27342a4825705ae) (w 0x12942c681930582 0x26fa009c29706d2 0x6b41aa4193852e 0xb5c168896d0583))) (q (q (w 0x64c074874703be 0x1c7c3a0832b0362 0x1c3438d4193852e 0x2054160863c8363) (w 0x95c16b832303be 0x3a407881b10a92 0x4dc0c9858d0eea 0x1eda0c9c013052e)) (q (w 0x6c6194832106aa 0x77c18980c30e8d 0x15dc3db82d1043a 0x25340d689ad06aa) (w 0x1d0416e81b10dd6 0x24820d8c2970e3e 0x1ff410e42c1852e 0x18f40d683ef018a)))) (q (q (q (w 0x1cfc29388151316 0x95c2a489cd07ca 0x163416b81df032a 0x205216ec2970362) (w 0xb7416089ad035a 0x6c42c682d7032a 0x4e14b80130326 0x1a7436186fb132d)) (q (w 0x254c10741938d36 0x108c10e82850502 0x1b842cb825f06b6 0x1614168850f0ef2) (w 0x6c62c682d7053a 0x113a009c0130f0d 0x145c491420f8b96 0x262c19881d90366))) (q (q (w 0x1c7c3b287510e9a 0xb060d788188503 0x4c17382df0e61 0xae40d681dc8027) (w 0x6b62c185a50dd2 0x1aca0eec9630e99 0xe2431942dd8926 0x42449e844e8643)) (q (w 0x196432d84190f1e 0x2362191c34706e6 0x1b5c0578795049a 0x1a2434785ff0832) (w 0xc6409f844f0d26 0x9f4191813d063e 0x2be23884730866 0x4f613f849d0fc9))))))))) (q (q (q (q (q (q (q (q (w 0x126c22080970fc9 0x27409e80bd016e 0x173c07380ef0e8e 0x102403e892f0f06) (w 0x4c4465409782fe 0x173c0578766816f 0x1bfc0b8888f0ec2 0x1c3c3a68385012e)) (q (w 0x1c240bf840912c6 0x1d9439c846f01fe 0x173c3b340af86d2 0x4f624084088263) (w 0x39c07780a70e8d 0x1d540d685b2814f 0x153418a85330736 0x23641b9856b077e))) (q (q (w 0xd1c0b8827d0866 0x173c04b87670dfe 0x1c3c0ee83690e72 0x25e3b0817f027a) (w 0x46437f805110e5 0x1acc24980a702fa 0x1d8404b847708fa 0x19dc36b813d111e)) (q (w 0x1a2434786630efe 0x7741c287f70d26 0x25e057876502fe 0x25c057c0ff0e11) (w 0x9f437f40978e72 0x1ce40838714827b 0x175c3a04097812e 0x4c3b28097027f)))) (q (q (q (w 0x46403b8746812f 0xe741e141ad9262 0xccc42f41dd8832 0xebc2108162849b) (w 0x76c05288e7056e 0x94c0b1427f8662 0x8740ed80a5040e 0x76e2d98543093a)) (q (w 0x11f424b80a70d65 0xae42c181db08ee 0x275c3c1827f0532 0x6b4077874700da) (w 0x139438f896302fe 0x8720edc1b3049a 0x76c384424d9032 0x1d9408380ff0e2a))) (q (q (w 0x4c39c80970ea2 0x76e1f38494812f 0x9fe28883ab0e49 0xcc414c88710499) (w 0x836106821104a2 0x8460d980830a2e 0x1b408387830e2d 0x93607380ef0cae)) (q (w 0x1cec12688f30fb1 0x93604b801308b6 0x94603b806d0cad 0xa66267892b0999) (w 0x93604b85d30499 0x83204bc5d3012d 0x2202106c1b30f7a 0x4c4dd42b784fa))))) (q (q (q (q (w 0x162c47e424d849a 0x25e04b824c8633 0x133c26680351255 0xc2e18584ac849b) (w 0x230c1f183990ed5 0xeac1458255067e 0x1c603881e30966 0xc8e23c847f0021)) (q (w 0x1cc42e980970e65 0xbcc0574097812e 0xbb4009873903de 0x4ac3594013812e) (w 0xbb63af8396812f 0xbce2a589590ea9 0x1712009c0130f0d 0x1a6c34e86c30df6))) (q (q (w 0xe8c245855508aa 0xcae07387468653 0x1d1a1aac5090499 0xa1414f88d50412) (w 0x78438f89c1121a 0xa160d487ae8413 0x6a4356834b0a31 0x1a4c32482b11346)) (q (w 0x113c377865b0dea 0xdfe13587c286e7 0xe661c280fd06e5 0x33406f87130e21) (w 0x1c941cd8978875f 0x146c0418905091a 0x83a1e1c74f1236 0x1d5c2a683c3070a)))) (q (q (q (w 0x116c3b483af0632 0x90c1c68916841f 0x1dec227836f0082 0x1a4432d87c10206) (w 0x191c3d287770efe 0x23cc06682ad0c82 0xa3c1a381070e2e 0x116c3b481ef041e)) (q (w 0x21244ae83d4841f 0x229c28d89630106 0x1dcc348844f0702 0xebc15686410c8e) (w 0x4c107857108b6 0x1c4c0728250841f 0x90e0c2845b0242 0x83e009820f0d56))) (q (q (w 0xf541ec841b0765 0x1da41cc82d284a3 0x16342e8801301b6 0x1a44254844e85a7) (w 0xb4c2b882ad0c8e 0x83c385801301b6 0x16342e885d90ec6 0x152c14542d38eca)) (q (w 0x6c60f081b08733 0x113c3d983fb0d11 0xf0e2c6868c875f 0x12ec2f1837f0c69) (w 0x192436b82af044a 0x3f4349868f0ae6 0x229c22783af01f2 0x1c2c06d87690786)))))) (q (q (q (q (q (w 0x17442ec8763041e 0xb4c18b831b0eca 0x106446742d38026 0x130434481a90a6a) (w 0x1d3c453844f071e 0x15bc2cd868d01b6 0x1da42c682d30ae2 0x17643b1820f0e16)) (q (w 0x4cc00987650ba2 0x17643b1820f0e16 0x26ea107c7650ba2 0x1d9410782e705ee) (w 0x258c3ec420f8ea6 0xe3e17b870a85a7 0x1dc10189090e8d 0x1d1a101c119121e))) (q (q (w 0x10f435943c3824e 0x12744e143e5886e 0x1c7c08e81ad0942 0x122c4a743ed82f6) (w 0x36c1f6870887df 0x20141b343fb819a 0x1dfc34881090206 0xca43a786410c8e)) (q (w 0xb4c06f88ed0a9a 0x1c443ab828f068e 0x1c84121885d0e76 0x145400982f708b6) (w 0x16c21885628487 0x1a241e083bf09d2 0x25d422786730d7e 0x36c2458487129e)))) (q (q (q (w 0x23ea169c39f0a9a 0xb4c4bd84550ae2 0x742169c39f01b6 0x137c3bd81d18696) (w 0x113c34487bf0efe 0x25ec2458487129e 0x10261cf854d03de 0x1a7422783ef08a9)) (q (w 0x13a435f86c50f1e 0xc5c204856f0b36 0x3e407e82d30636 0x1d5c3a7854d073e) (w 0x163417381b1108a 0x36c39184b90586 0x4c3b482430e16 0x1d8c121870b0266))) (q (q (w 0x1d942e885d90ed2 0x27743874133841e 0x1d1a107c0cd01be 0x3ac0a2812b0616) (w 0x1d520a2c0c302fe 0x90e0e181e10b56 0x243416885c70ef1 0x1bba169c50f03c2)) (q (w 0x1e043b2430b8702 0xa7c3a341338266 0x10862a8884a8813 0x223223fc56f0f19) (w 0x1a6c34e86c30df6 0x1bfc36b88d8892b 0x15343bd82830df2 0x24e40d78755040e))))) (q (q (q (q (w 0x77c19e835d06c2 0x46407287470f3a 0xb944ad85b50e3e 0x1fe43aa41df8ec2) (w 0x1bfc14f827d121a 0x144036807d0e8e 0x126e1b082da892f 0x1492252c1e11272)) (q (w 0x61410144a98a9a 0x4c06680df0e1e 0x8dc08a82068967 0xcd430087c90462) (w 0x8c411685b28977 0x3dc42d80270942 0x80c2c1829f0976 0x1c7c0bf89c1121a))) (q (q (w 0x13aa013c1e10b22 0x152c48682038b0a 0xd3422a85c30736 0x1dfc0138715091a) (w 0x12cc22786890ee6 0xa8c28e859103c2 0x1d341c284b90026 0x175c3a085cf0ece)) (q (w 0x1c3a013c1330baa 0x1b82116c0df07f6 0x85c2c2877906b6 0x90c3aa89c1121a) (w 0x113c34487bf0952 0x1d9c1c2871f045a 0x1bc446643fb8ec2 0x102448644b38952)))) (q (q (q (w 0x1c3c0c2890f12b6 0xe62204c0cd01be 0x1dfc22a85c30736 0x102422786890ee6) (w 0xd34259875503c2 0x9c1fd8715091a 0x17543b387410ec2 0x4cc00985cf0bae)) (q (w 0x9e384874d070a 0x18541fdc9c906e9 0x245c2ee826b0aa6 0x1b5c3f881030212) (w 0x1a3c18e86630caa 0x113c46f81a90d26 0xd1c14783850f5e 0x8b438a4409820e))) (q (q (w 0x12a225dc013020e 0x113c20486890f7e 0x1d9c3a087610976 0x7bc2e785d70baa) (w 0x1ce41c281330026 0x77a013c74d004e 0x150c08a85b30b32 0x1c7c1e583ed064e)) (q (w 0x1d042e787670baa 0x127444884a10bae 0xcf44b2411582fe 0x137c2b781c30ef6) (w 0xe7c3df877f09d2 0xa0c10341df8a9a 0x6be03e89c1035e 0x16fc2a182391131))))))) (q (q (q (q (q (q (w 0x30c0af833d06ba 0x7f2016c02d01ee 0xb405f82631046 0x70c26f86c30df2) (w 0x1bfc03e817d035e 0x1b4422788d90702 0x153408a81df0d12 0x224449c8755073e)) (q (w 0x1c7c25384a1093a 0x175c3a085cf0ece 0xb60bf85d50ec2 0xb43c1885b092d) (w 0x1d9c151817f045a 0x1d842eb87410b9e 0x125422a402d8baa 0x97c16840bf873e))) (q (q (w 0x1d540f089511272 0x12343b08767017e 0x17543b3802d0e2a 0xb63a687090b9e) (w 0x19dc0c680190781 0x1a3c18d83170caa 0x1ebc22788df0d26 0x166c4bd40bf851e)) (q (w 0x2fc07bc94f090e 0xe7c19481090206 0x40c4a74115868e 0x66c3a387af0072) (w 0xfb44ad824d01ca 0x5f6116817f0e9a 0x237c1c38383082d 0x121c0be870f063a)))) (q (q (q (w 0x1c54116828f0916 0x63a0bec74d020e 0x1ddc3bf818d8c3e 0xabc1c386410002) (w 0x6be1a3828f0f5e 0x9341cb80050359 0x6bc0cd84cf0fc2 0x14240be81090206)) (q (w 0x8b408a8755096a 0x17543b0875103de 0x1d04083871502fe 0x1d3400981330bae) (w 0x1d4401687390e12 0x4c40098133004e 0xc7415b40278266 0x6243aa870f0dfe))) (q (q (w 0x24442e68167030a 0x16d400989630e2a 0x258c38a402d8ec2 0x1d040168739020e) (w 0xb609985d70baa 0x4561cd83810e51 0x1c541eb83d9091a 0x83c48889630956)) (q (w 0x5f628b808308b2 0xabc2088023089d 0x4c20d6c7a50f1e 0x1c240138133005a) (w 0xb62f9836e804f 0x9f437f80a30179 0x4ac359802d04c6 0x46c12e82a9094e))))) (q (q (q (q (w 0xfc41fe83f5110a 0x1fdc2278633019a 0x5fc38f878f0d6e 0xf820efc137070a) (w 0x20240fec71d0862 0x42425484530812 0x121c0ef86730d7e 0xd1c00984850916)) (q (w 0x1d843d381070e2a 0xbc42e787670baa 0x1204384802703de 0x154c1fd42078266) (w 0x245c33186d704d6 0x114432786fd0df2 0x8b62f18617068e 0x1e3c0ef83410fed))) (q (q (w 0x1bd40c741df826e 0x166c0ef82398c9a 0x1a9c24e861f045a 0x38438e811b0002) (w 0x4240818409019a 0x4c14782070966 0x41c38a817f068e 0x1d9c2ea87610f4e)) (q (w 0x9c0f782f10b9e 0x4cc24081370e12 0x254c1cc875483bf 0x121424987f90c6e) (w 0x1bfc4a3827d0866 0x1b403e82010e8e 0x14410280770226 0x17543b0871f03be)))) (q (q (q (w 0x1c540f782f1068e 0x4cc2e78767020e 0x1d3401387090f4e 0x37c18e88de80db) (w 0xbc41c2806d0e1e 0x9c3d3828f03de 0x1b63a680130e12 0x1de1df86750ac9)) (q (w 0x19f41fe83f50b6e 0x253c25b83e10896 0xa3c08484530e3a 0x3443c784870916) (w 0xfd403b407d8026 0x253c1f0844b07fa 0xe7c2a681090e3a 0x122c00980d100fa))) (q (q (w 0x18ca03bc78f090e 0x1dc227844d0706 0x1de243848b0f1e 0x253c1df81fd017d) (w 0x19cc081810908a6 0x4c245848700ee 0x1be436b86ba80ef 0xd1c3f8818f122e)) (q (w 0x15aa03ec0010c3e 0x19dc36b83c500ca 0xff41fa807d0ca2 0xa3c4e983e10896) (w 0x17742fb871d0f1e 0x17c403e406581c2 0x7bc032842f073a 0x4c07081030212)))))) (q (q (q (q (q (w 0xe7c3e688cc80cb 0x166c0328238817f 0x384000822d0c3e 0x41c009828f03de) (w 0xd1c05f81030212 0x133c2d882ec80cb 0x66c12684cd0fc2 0x12d42848065035e)) (q (w 0x42408180bf0eaa 0x4c09b848100ee 0xbc41a385d50ec2 0x41c38a817f03de) (w 0x9c3d385cf0ece 0x1b43a887090e9a 0x11c422640658266 0x1a440818109129e))) (q (q (w 0x237c32086470832 0x1c3c06f831d11da 0x17543b3876100ca 0x7bc17881330b9e) (w 0x1c2401387a7051e 0x1132032c74d0026 0x1e3c476844f0642 0x60c464406d8f4a)) (q (w 0x1de0bf871f028a 0x237c05fc3891395 0xea403b870f063a 0x1d54288827f0e4a) (w 0x104229800d0f3e 0x193435f87f10206 0x20c14784b900da 0x121c245848502fe)))) (q (q (q (w 0x10f411780948083 0x3ac4a484ad029e 0x1c3c1058481028a 0x1ebc18a831d0336) (w 0x5fc041828f11be 0x15ac18d81f680ef 0x111437f827d06de 0x1dc1c083d9085a)) (q (w 0x193436987f10386 0x40c00681ad0cb6 0x1043a885170212 0x12142458487041e) (w 0xed4009828f0266 0x41c38a817f0106 0x23340c64183868e 0x6a432a877f0002))) (q (q (w 0x113c3d786930d12 0x144434a418d868e 0x1f60f7875500fa 0x23341f089350de9) (w 0x25720c7c4b10652 0x144432987250d3a 0x17ac0c7875500fa 0x6341c08389071a)) (q (w 0x4c14781ef0972 0x1f61a381030212 0x23342e181c305e5 0x1a5c37a87f108aa) (w 0x1d440d685170c9a 0x40c107800d00fa 0x1c540bf81830212 0x1d9c3b08347020e))))) (q (q (q (q (w 0x4cc38385cf0baa 0x1e9c14781ef05e2 0x20c1da8013004e 0xa12013c70900ca) (w 0x180c3594065871a 0x15c41d7837280fb 0xa4c05f81838ae6 0x18d429a837e831b)) (q (w 0x8942f585e307c2 0x1a4c18d83170c92 0x2fe05f844f11be 0x63403686d301f2) (w 0x4fc07e801301b6 0x122c2ea8761004e 0x4cc2e78767090e 0x113c4a2844c831f))) (q (q (w 0x12040bd88e883bf 0xc7433b870f077e 0x117c22788df0d1e 0x43409983b5129e) (w 0xa820fbc01301b6 0x20f41e585430506 0x7bc37f8081088a 0x264a0fec17b0e3e)) (q (w 0xdd402b82018bce 0x7f40b9827d0222 0x192438788110336 0x1a4c18a831d0636) (w 0x81606d844f11be 0x36c15681ab1021 0x10444cf89448357 0x6ac3238691089a)))) (q (q (q (w 0x6b432d8609040a 0x36c0f781f70e9a 0x1d84009813f090a 0x1c54243848b0baa) (w 0x4cc2e78767091a 0x114c07c818f0ea2 0x7de01380ff0e72 0xf04218805b119d)) (q (w 0x113c3478677077e 0xc9a02dc0f9129e 0x2040fe8445107a 0x6408881730dfe) (w 0x5ec38f81ef0336 0x7f62c884a48033 0x10444a280231341 0x19243c7844f089a))) (q (q (w 0x153426c86c70d7e 0x15cc02d81fd0eaa 0x114c39c81f7051a 0x4fc06d80ff01f2) (w 0x17543b08013004e 0x123438a84870916 0x1d4409985cf0ece 0x16e01380fd031e)) (q (w 0x63403686d3017d 0x196c13a837680db 0x23b43f987a51326 0x1a9c23a831d02de) (w 0x11341c6898f0bce 0x3f407c80db089e 0x18741b58568817f 0x1dfc36b82ad081e)))))))) (q (q (q (q (q (q (q (w 0x1a2434786490ee6 0x15441ed80bf0d26 0x36c07c80fd00da 0x9ac12740bf8026) (w 0x161c4c9841503aa 0x187c4d184550bca 0x42f386490d32 0x16f41c686fd0dee)) (q (w 0x2fc2b882910306 0x7bc03683db0aa2 0x3e407f801301b6 0x264c340400181fa) (w 0xe1422689a3065a 0x1b6227838d0bce 0x19043b983a708a9 0xe344c7866f00da))) (q (q (w 0x36c227844d070a 0x1b62cd80fd01f2 0x268c11282010b81 0x1a4c34486490efe) (w 0x3f407c80db00da 0x5cc21a406d8b36 0x9ac2a9887f0c6e 0x1b9a05fc5871326)) (q (w 0x2fc4d181a70a6e 0xe344c785e70d0e 0x15cc1488183070a 0x41ef83dd00da) (w 0x4c06d80f901fa 0x23340e889968003 0x11541cd89190eaa 0x1a243b987bf0efe)))) (q (q (q (w 0xab4227831b062e 0x4c06d81ef0356 0x17543b080010ea2 0x173c3b385d70e82) (w 0x3f407c805b0266 0x1b601380ff0e72 0x2514334816f01ad 0xe8c3aa40bf87f2)) (q (w 0xfe448c899d017e 0x113c226839b12e2 0x1dcc307869108aa 0x1d4406d86410c8e) (w 0x104400d80be81af 0x18443c7844f089a 0x20fc1d186fd0dea 0x7f43aa897b12f2))) (q (q (w 0x35c036828d0ae2 0x3fc07c80fd0e72 0x4c06d80fb0e2a 0x17543b080010ea2) (w 0x173c3b385d70e82 0x1b6013805b0266 0x152c3aa89510e71 0x166c402883f08a2)) (q (w 0x145c04083d2817f 0x5cc4bd86ff0e9a 0x267448c81110eaa 0x3e407e839b0e72) (w 0x113c22a838101fe 0x1bdc308878f0d32 0x166c05f86fd0dea 0x43a8806d07ba))))) (q (q (q (q (w 0x17543b387410ec2 0x4cc0f785cf0bae 0x16c009802701b6 0x9e1d884ea8003) (w 0x24342c288b909d5 0xb443aa833d0b22 0x1154121839b073e 0x1a243b987bf0efe)) (q (w 0x16e3b38385089e 0x237c036c31502a5 0x60e1cb83810062 0x1c3c06f87a911d9) (w 0xdb20c7c46f0902 0x1dc44c9863904d2 0x183c3d286611346 0x5bc18e80db0c12))) (q (q (w 0x44402b898e834f 0x21c1f0863b034e 0x122c0b7831d01b6 0x27141584057890e) (w 0x21e3d2878f0dde 0x6c20d3c3770cb6 0x174c00041ab85ce 0x10c431941338266)) (q (w 0x11fc22a41b18896 0x7462a6839f12f2 0xe140eac5eb096d 0x7de46f88f1070e) (w 0x1eb20fec1a1136d 0x7f2102c1a3070a 0x1a4c3448655052a 0x81e3d5844c83fb)))) (q (q (q (w 0xabc0d081d503f9 0xa3c3498649055a 0x109c21487e483ab 0x1dfc44641fd8aba) (w 0x184439420f8f7e 0x1ecc2b98204844b 0x8b60f682d6840b 0x99a11cc5730f65)) (q (w 0x90e21c81fb0c42 0x8160d183850409 0x1a3c32486b90d45 0x22a4405424f8d26) (w 0x98e1c284c084bb 0x113a133c8630439 0x16bc0a94269897e 0x9f626784cb005e))) (q (q (w 0x9f213fc1e90e8d 0x133a13ec39301d6 0xe04142c4cb135e 0xe4c0dd84ce852b) (w 0x39c03887468543 0x6d447b407181de 0x1b0c11141b58726 0xa3c0d186510c56)) (q (w 0x1efc3bf89968447 0xbb612a884c856f 0x164416d81e704cd 0xbc632487ea84cf) (w 0x812179c6430561 0x12fc158420589fe 0x1a7c34b86490dde 0xcb61c887de8643)))))) (q (q (q (q (q (w 0x99a09fc5d3027d 0x164448e426786ba 0x4ac04986b286d7 0xdb623d814d02a6) (w 0x8721b9c55911c5 0x88c4ab437f926e 0x1ee440e4223868e 0x115407e83ee8733)) (q (w 0x9448a43a792e2 0x26cc35743af82a6 0x196c07c808687a7 0x5bc1edc37701fa) (w 0x236a1efc31d07bb 0x70c42843ed90ae 0xfee1ae868487eb 0x30c095808b01e9))) (q (q (w 0x1514118823d029e 0xba4090408b82f2 0x70c31787ec8187 0x160c45982d70dfa) (w 0x17c0b9881e87fb 0x22c42fa844e80bf 0x3f40c64409871a 0x103e243848b040e)) (q (w 0x18cc36986b71109 0x122c243840f008a 0x264c31b440f827e 0x7142f38900882b) (w 0x1fc4081803b06de 0x1e943bb862b0cb6 0xd1c15786410c8a 0x1960d1828f00ca)))) (q (q (q (w 0x1904157829304c9 0x192c3f142658c4a 0xd161a281c50fda 0x1f1c3d2865b058d) (w 0x4242f389010556 0xd1414781a304f2 0x105e313803a858f 0xee37e862f0075)) (q (w 0xdfa213c65b06dd 0xdfe2d9854306ba 0xd9604a821906c9 0x9e41ba80d90401) (w 0x1aba100c6110cc6 0x10a61b789b30696 0x7341d2819308a9 0xfd416d419389ee))) (q (q (w 0x159c1fb86cc874b 0x2b41ba43f591fe 0x18c432c81f30136 0x1fc432887770c56) (w 0x24042fd8553038a 0xd1c13c85e70bc6 0x2b632489b28137 0xfd20f9c1870179)) (q (w 0x1a3c32486d71366 0x126a1fac2790d26 0x5bc305443583ce 0x1e2c476443980c6) (w 0xec223dc28f068e 0x157c27184e103d2 0x121c1fa81de88ff 0x16ec1b744958916))))) (q (q (q (q (w 0x9e434983f50cc6 0x126e11984d0892f 0x14dc29a82710825 0x1a9438e85e30a8e) (w 0x1dfc35c841708aa 0x1a24347878f0ee6 0xb1c1c281a30a02 0x128606880db01c2)) (q (w 0xe742178419104d 0x1b344c9802c873b 0x20140ef402d8c76 0x1e3c3bf8419094b) (w 0x1b72253c6d30da2 0x9e42b4802d015a 0x14d442b8884805b 0x11541dd88fe815b))) (q (q (w 0x18bc34c86d703f6 0x201437e86f70df2 0x9e428080ad0c66 0x22143b6874a815b) (w 0xeee28085350862 0x10bc20c855110a5 0x1b3410f80368953 0x23fc2b384310a66)) (q (w 0xefa01bc2790a02 0x9ac48044b38862 0x10c44c98412896f 0x3e42f38453131e) (w 0x10243cd872704da 0x14041d0827900c6 0x244c13843a1870a 0x23c20542718692)))) (q (q (q (w 0xe44241843f0693 0x174c098443f8a82 0xc6c01e82708907 0xddc1ba87ed03f6) (w 0x68c13c86630c5e 0x674155403d89fa 0x196c3bb87a5039e 0x73e0e5828f0cb2)) (q (w 0x1802137c2a904dd 0xcd404681530116 0x120420783fb07fa 0x68c09f8279026e) (w 0x22e0c0859109fa 0x1c3c18e816f0f69 0xbf402f86ff0116 0x1d3438f83690e12))) (q (q (w 0x13f403287390346 0x120c395875904f2 0x4fc39885d50ec2 0x8f40a7408b8ba6) (w 0x29424f83cb028a 0x7a41c0804f07a2 0x2374227806f0756 0x1c7c29987a3049e)) (q (w 0x5fc3b084fd0972 0x55c05c8288849f 0x23740a7823f00de 0x1244359836d0126) (w 0x12040bf849f0926 0xd7445788b682af 0xf94256423f8b22 0x160c2d1823f02ae))))))) (q (q (q (q (q (q (w 0x940e0824f0c02 0x12e439587310e3e 0xfa0abc48102fe 0x188c332866d0682) (w 0x1140eb84550c3e 0x1b5c20b82070f8e 0x1e9414687730c56 0x8fc12086410c8a)) (q (w 0x16c419a83270562 0x4dc2408157062a 0x13543a6871f06d2 0x19439c87850346) (w 0x1d843ac827909fa 0x1cac09f84830116 0xfe2ea85d30e62 0xd2c03385f903ad))) (q (q (w 0x7ec227836f071a 0x1a4432d84170fda 0x191432387a50c56 0xc743da82b102e2) (w 0x22c086803f0e1e 0x13f403281a309aa 0x120c395875904f2 0x174c39885d50ec2)) (q (w 0xfcc4da403f827e 0x1bf432d855308aa 0xdd443f869f0dba 0x123427e8279007a) (w 0xf618b831b069a 0x13c3ee809f03b5 0x46c46e83ab03d2 0x1bfc222894900fe)))) (q (q (q (w 0x16d43ac803d02da 0x1c5439c84b909aa 0x1e2c158403d830a 0x1c3c240803c80cf) (w 0x1c243838067063a 0xfc38a80fb069a 0x1d640d184fd00ca 0x120c3b0874d04f2)) (q (w 0x1754398872b027e 0x49c07a403f8ba6 0x8d40a9814f0117 0xfec04fc8190372) (w 0x1c2417e80ff0e72 0x141c25a871f06d2 0xc543a6803f0ea2 0xc74387817b0902))) (q (q (w 0x3d62e98731027e 0x79c46188f90abd 0x55e2c884e109ce 0xeac1e488dd0235) (w 0x40c08481d48373 0x113c0dc81570e72 0x1e1413e82850702 0x1c3c240817b01ea)) (q (w 0x16d43ac8315063a 0x1cc4395813f0906 0x141c25a84d50baa 0x174c3a6803f0ea2) (w 0xfec19a809e81eb 0x59c0b7870f0902 0xbf407f83db0e72 0x9e438f83690e12))))) (q (q (q (q (w 0x1cc4395813f0ec2 0x1d4428384b50baa 0x3d42e9874d007e 0x133c2d883ae813f) (w 0xeac0dc88dd0996 0x5fc28384b502ae 0xa5446f41c18902 0x1ce417c828f1052)) (q (w 0x141c25a87310382 0xbc434941c182fe 0x11bc2d7844d099a 0x46c01984ce83af) (w 0x12b20edc0790726 0xe441e380110922 0xea40ed82850e8e 0x141c25a81570756))) (q (q (w 0x11ec39c415782fe 0x70438781d702ae 0xda407a809f0f0a 0x120c3b085b504f2) (w 0x1754398872b027e 0xfc3a88507096a 0x1a2204fc5d30e9a 0x6e422784e11176)) (q (w 0x141c25a82850702 0x1b403340f58b22 0x3ac267819b005e 0x12040c280f50726) (w 0xbe28384b50e62 0x5a41b783990fe5 0x1c1c017870f063a 0x3ec1a687390e12)))) (q (q (q (w 0x27c38a848d020e 0x1d3413c803f0ea2 0x1cac09f84830ec2 0xbe2e985d50e62) (w 0x19042f389010561 0x71c0e6820f01f2 0xe3413c854d0d7a 0x68c27b84b10f66)) (q (w 0x5bc1a18932807f 0x103c45f818d063a 0xbf401f848b090e 0x19439c83690e12) (w 0x1af40e381cd0eb2 0x68c1f685350a6e 0x1cc409f82790a9a 0x174c3b0872b09ee))) (q (q (w 0x261c4d4403f8baa 0x1efc3bf879f100a 0xe3401f810d04ca 0x1ecc0e685370a6a) (w 0x68c25886bd07da 0x1cc409f82790eb2 0x1d542a6872b09ee 0x17542e98761005e)) (q (w 0x125409f403f8906 0x104402c896880cb 0x3f410786250d12 0xf7c39c806501f2) (w 0xda438482fd01fe 0x1cc409f82790eb2 0x1d542a6872b09ee 0x17542e98761005e)))))) (q (q (q (q (w 0xfd202cc03f0906 0x1dfc22a88050746 0x153427b86890ee6 0xd8429983a480db) (w 0x1614257837f0c02 0x27e24085790afe 0x11d4296882f1009 0x264c2f086830d96)) (q (w 0x71c0fc40f58696 0xf4436580510bc2 0x11542b3839b0a5a 0x10b431786990dae) (w 0x18dc37e86f70df2 0xe041fc80f5119a 0x194036844f089a 0x9e418e831b062e))) (q (q (w 0x3d62a684f7027e 0x1dcc3bf89d908a9 0x19643208428831b 0x113c22683f9031a) (w 0x9e4032819300da 0x6362a684f7027e 0xca403381a10cd1 0xf4403f86fe8373)) (q (w 0xddc1cd842d02e2 0x1b5c32d845511fe 0x190432287a50ee6 0x11c40dc834b07a6) (w 0x113c226838107f2 0x9e43ac819300da 0x153427b813f0e9a 0x11bc474802c80db)))) (q (q (w 0x5fc227844d07f2 0x122c243871507ea 0x6340368485091a 0xfc02c878501ea) (w 0xbc3aa84f70a9a 0x1d34398872b0eb2 0x17542e987610906 0x943a3402f827e)) (w 0x53401e81271206 0x1d641638185062a 0x1c2406880e1019a 0xf606f870f01b6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136350784110696),(3,138553096519884),(5,626452974913154862321123926151),(6,905316444572688532),(8,119860593524883),(9,92915846938676),(12,1716584345501717933360130482720538597846232751818431168517),(15,10920940892388331790341),(18,66498889919009148548358277),(19,609138438938087854518983508102),(22,778592301447606794484837382531543877510414441539829047316),(23,1139509673046114324),(27,275391486826823672731069942729674849655040926194081833),(29,1724935834639302663),(30,22655851414183801642520804118746116007904332292117),(32,1520397225290036395090763403717452380190908607398272213012),(34,911158024979622165820656189468),(37,67102393580122876314640519),(43,2576128493480972763866085787377681),(45,5152346113204349808066740196286484),(47,257511174986999933356833144849),(50,2821217149834096432136770233890786476336316436),(51,19647332235247981995261972),(56,2832532240202920674503529600873082142208499861),(57,65288783476248604302254213),(59,12706374321622472060437164334340243701541739643411467440922644),(62,337596998525094192931888027249222463201428),(64,1117003217700716560),(67,1032472218566098906725455380486),(69,54407528654424116349280388),(75,9150512914244033552539),(77,95043005503163955276953404316356607682992896422756356),(79,23112548384627763884640640706404093578970800119856),(83,41210571104068828448885010119166992533),(86,11601929388159614658362449993576395038960874979356),(87,16644243511),(91,8080394567646203478150),(95,7748494556071662395017915429249089),(97,9187451426842921345160),(99,42208100642526010571310295726876237979),(101,945855437886095507),(107,28228015912472455082799159771915938411690993008646),(108,1261030437799796741),(113,247726568686919684),(123,2576145826152975240171193152716806),(138,109414628179988),(145,7969822189595405721735),(150,9224371956933029240979),(152,16980574334),(153,11342266472),(154,544759510679549850211432243333),(156,96716463925149483609071637),(158,1116971880008917041),(159,2072640),(160,27807802878564067291856908),(162,5030587292372467540447243021787285),(163,66800826099900788803485832),(164,56826191963905616159858828),(171,190088477691868671685091866214447164663393396565729433),(190,614087477905141426751894708277),(193,36557907990879892660054559939447111700),(199,9335169515505018380338),(200,218259904036963),(201,4685981958111276376071),(203,101167217795220),(207,2150185499406134381288769466712068),(211,16616810441753252281532829818958266374),(213,9372067512757542789282),(214,1032472218566067379878796345350),(215,1416236170932308039703269038367856703595233286),(216,6896299071730301438639589158322204),(218,1040457421494231173),(222,810742502202318980),(223,75264044833085625088704680),(228,14942110420226847948804),(231,436940173486678276739434799269110186295300),(232,4685981958661636603977),(233,222108194734179),(234,464166252124781137683791465915660848218118),(237,574473397570490594421332189317),(238,38387564205343481669427208),(239,12544263401166254342164),(245,819750800968704134),(246,1035923583082487942),(249,7674638254518985408648),(251,2474706533478628065271741046472710),(254,628945781798023266483953729695),(255,71335072983974559677186180),(256,589390163293673252405682493414611617988614),(257,9076870067983295602854),(258,454903698095939604),(259,414360306131959828),(260,5030634338930770580604913735426201),(262,76473118411300978417803400),(264,626466878297995236099029745817),(266,1769972931565568044),(270,102266259734690),(272,435612606965040863805064487948814198652934),(273,38387195256942960648298537),(274,99136086640974748669255697),(278,609136019352261012153051709574),(284,3837377668280769347604),(287,42041622587359222097037507720914395293),(289,402913099930024543022337191212044221743110),(290,89767428043307229095829545),(291,3837337142482669436936),(292,26642669572),(293,3837377681476855341064),(294,8560320698774136848533),(296,70126184012810432111771782),(299,1107986675685302447),(302,75868507742891839291818125),(305,3984965149814424150036),(307,5071174386037333283627667668852893),(308,1531281604444725268),(310,89464348029149190027550728),(311,3300654586388159897199520426408292891658174468),(313,11806208974138261053457),(317,4169450589554852831249),(318,42041541452770861386071528828487016581),(319,9150625492690382504068),(320,74960190042184382900109384),(322,626467786025566774630070681732),(325,1071984270166769830),(332,8560320698774136848516),(336,8560320698774204096645),(347,124826276857169123925016614),(350,15680241429891399876656),(352,9335097462319832473769),(360,104465954168998),(361,9408961000905029116073),(364,1107989974287311029),(366,1117015317765783711),(374,8560329707621518287023),(377,1265544484197007380),(381,614076294861681134167680811156),(383,1720444882952626235),(384,402943173672859393384863905456401867415558),(385,126035017979635242799349786),(387,9298023808193998979227),(388,9076816013242291151026),(389,27986010132),(391,16913473648),(392,1108009767241474203),(396,1121523315305283753),(400,12654939368054990479380),(401,121509860581523),(403,1139514621251829917),(404,572014334193557566),(405,9150400296215131504772),(406,9335097462319832735945),(407,1040432131384664217),(408,1139514621721690274),(412,7416419872882147139732),(413,9298023808193663434908),(415,1144046262788145329),(418,34155880939180379420876841),(420,71334740861516989099909265),(423,11400556238304780255240),(424,1720444882952609823),(426,69823915709454072105173141),(427,905324690909896839),(428,9297974220761556500510),(429,1144046262788087982),(430,860288145685758111),(431,1148522920622260386),(433,8449433044008532385925),(434,5152237176899039540323917461823620),(435,841831266569043628776705114118),(437,8781695141205239062694),(438,5132063710249974631010828966666388),(441,74357830281905344559571145),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,42041906536141913247771881717579899037),(455,1135044007711547416),(459,112163609419908),(462,572019281861664841),(464,4259888832568761281165426336432321258160594964),(467,846789374177087980236991307794),(471,36558151350079437897701099115312783508),(472,113263121064070),(473,126457663250566),(477,279804977686882426531684360228),(481,9150301219222755262596),(485,549700692219197857197966221469),(494,2028419243378082553898050313723924),(496,1837526928123871308),(500,932334193106534532),(502,279807698323500495343643394084),(503,314468810017993115605590491142),(505,126044094007427280969244720),(509,8523224525002107011231),(515,1040432681274720391),(516,31435797768478571651825669),(520,102762384340328391255310340),(521,1010274529158593929368744550462),(522,549917408730854306557948821050691099689004),(524,1860056472676327497),(528,2576145827664095594178631503495172),(531,1873533183275270192),(538,9076838516396282732703),(540,180758892994059742028555821076),(543,9335083938325132976273),(545,1085478024269602969),(548,14631461010),(552,14093884496543291547703),(558,1121522214787014809),(566,9334881264245931221140),(575,42207978933214922353554034464149397678),(577,2072702),(587,31149669896759886979471106083509357896891336302612),(589,8707894651363545030829),(592,464166252266767908733337832952086340640789),(594,945888953394666222463368790036),(595,913638136556843022248235466772),(596,4685981958660025819184),(601,99136086640976948028293188),(603,122105677222655503727239217),(606,1032478868765091573944182423556),(609,74355911604322505353085085),(610,13134550210374361489413),(612,626473226339342495603443867796),(619,1139511323186667673),(622,886458763938104537795170590758),(659,1121499673590669445),(660,210015244607582),(661,1135039063399170220),(663,70126110225837986101665990),(664,8523224525002509770911),(668,1639371844329504812),(669,136904701452472),(670,8892375604550803497161),(675,1992487067235167412230),(687,1144046262788145326),(707,1819512527466643500),(719,98966516703367),(723,1148555905367113890),(742,76775645023126360369324201),(751,2810165),(753,218254266122244),(755,222652312633348),(756,3318039),(757,224851335888900),(758,229254953140297),(759,74355727132377067843477652),(766,3481873),(768,1139548160517439645),(770,3023189),(775,3514649),(776,3547417),(777,2810177),(780,3318049),(781,124825649438156246720233486),(788,3449129),(789,3481897),(791,3547433),(793,3911128627875028762652),(794,1783483730447679532),(795,314470926191642825358326612016),(797,1824016129241759820),(799,216060880781411),(804,3547445),(810,3547447),(811,138548264091780),(817,3547457),(819,5132068668962635908014202881851551),(821,262474119257666047147497807878),(827,3481929),(828,3514697),(831,1783483732595425356),(837,12581188425508195205168),(838,1121531560635859113),(840,3514709),(844,3449175),(846,3514711),(848,38387305910401200653172764),(850,107598382910851808959569961),(852,126034354072493372836585513),(853,1134992872366907445),(854,6247244619348885847475056300572676),(856,68915524041608742923608212),(857,136354073264332),(859,3416421),(860,3481957),(862,272378244514577812723161440294),(864,3449191),(865,3481959),(870,4021840617514677665836),(875,3481969),(876,8560329705973257527462),(879,3911128621274670211078),(880,8560329705973257527465),(881,9408668240540568223906),(882,1085478024403820697),(885,846777897163571333),(886,42041865968838363126800991596039045268),(887,27984953364),(889,262474420308376188456381071364),(897,8191070527389791625358),(898,42041703689753284469790917725640695956),(899,14563213336),(905,1121497472822354068),(908,136349912072213),(910,224853684822022),(914,70126110225834137407889544),(919,16644292633),(923,1121532109115932726),(926,1657386792460812336),(931,136349240836228),(932,1117018059497611305),(933,111225344855152482161532969),(951,108313439240333),(953,3383639),(955,3383607),(957,14093884496544566927422),(958,918843738142531741),(959,3383679),(960,2039872),(961,972878685253345416),(962,14563876936),(963,1474612),(964,101716973527080),(965,1391648023146627120),(967,3416405),(968,111225344864159682825420845),(969,279807698323500495343442247728),(970,32039854985043497118449708),(971,846777897163399315),(972,3837377684774920159252),(974,855785096552456327),(976,792355980832859738604879347744),(977,594282856124500891624589729940),(978,3416373),(979,101716168220726),(982,306273915075067924),(983,306275014788022292),(984,1040457421158785193),(985,3837377684774584614932),(989,7969898750789071044753),(991,3383655),(992,11437553318590417354790),(994,257522055762161382530610438152),(997,11843278096073809510408),(998,25703465030),(999,11806488200064138477599),(1000,3449161),(1001,1032535084037082625523725967380),(1003,76171182117838041390874820),(1004,16912924830),(1005,1031424932129874068),(1008,9335097462319832735908),(1009,1396149973036736550),(1011,9224412492627606724791),(1012,66498705451568411452801171),(1014,89464680070542517336350758),(1015,1135039051855175721),(1016,11437553318590417379366),(1017,19647332235247982129446932),(1018,10957834394281592782856),(1019,186923755470921),(1020,38387564200836031670525960),(1021,846777897297813668),(1023,1950092727203282982),(1024,8449437548707872874653),(1025,16913473662),(1026,210015244632155),(1027,99135754459968184181399577),(1030,846777897297813541),(1031,828761849185280148),(1032,1387137825643986969),(1033,22079373332),(1034,1121499673590669476),(1035,344406633689511840148722944417902256955540),(1036,9335097462319832473764),(1037,12544830931145294381076),(1038,1720444882952634419),(1039,257506036793989633953746812936),(1040,1950087779065298969),(1042,66497856775239681491280019),(1045,8191075032088595030158),(1046,623979815286658158755778363540),(1048,1720444884831707167),(1049,999886538786611342),(1050,279796513545776008663348224020),(1051,89464347903039054343880729),(1052,89464679944432381115809817),(1053,99136086640974748803276808),(1055,14093884496544566927454),(1056,1121523316177813670),(1057,186923755315220),(1058,1121531562515046584),(1059,85772108734599),(1060,139654889455711),(1061,30830486416546749686530052),(1062,8781695141208258961583),(1063,886458763716739087169086742566),(1064,279807698323500495343442067494),(1066,7969822193993922060423),(1068,552178688360620756272785014926),(1069,972878685320454277),(1070,1121523316177961144),(1072,9224493560170953719986),(1074,5131994375935777747448446611333268),(1075,10957861432924001845286),(1076,62870636653088118829883528),(1077,9076843046387410083975),(1078,855771900802089055),(1079,27919114310),(1082,99135754491495030840434705),(1083,9076838516946374115463),(1084,8191210148874247463057),(1085,628947895979257966596365500564),(1086,68916741616797848047919252),(1087,38387453479834795660148768),(1090,13134550210374026240036),(1091,13208364209916567396390),(1092,1040435979876753589),(1093,3837251568591855321096),(1096,8191183131675536392351),(1099,106115557138460),(1101,6494006103054195196039),(1103,314470019275912684102266372134),(1104,99135754491495030974652441),(1105,9076838540037124833391),(1106,188023401332809),(1107,138553767559237),(1109,108312969494662),(1110,10330505466592283009044),(1113,115461676867485037075882078),(1114,1720444884026376251),(1118,609136625549358428175966994566),(1119,38387305910391852656607276),(1120,1950094376940568624),(1121,1144046262788169902),(1123,8376949637234183908924787865927724),(1124,67102983767833649421090950),(1126,14093884491596093440062),(1128,1121526065091354820),(1129,9187519006128649724039),(1131,463926291855605780),(1134,1116979029519540358),(1135,306277763567206420),(1136,2832529517943985306995218205725156272378216607),(1138,8191286718315256610975),(1139,7305698876043176247431),(1140,999920078052130897),(1141,8191295734861366821023),(1142,1387144422915194909),(1143,70126147164355531113824388),(1144,4501446939737518915604),(1145,972878685253345428),(1146,11806208975237504303121),(1147,1040457421158686884),(1148,8117540284314816872607),(1151,111225344864159681416273961),(1152,14905446628856040955950),(1153,905311496300560519),(1154,905324691513876628),(1155,1107986675685302438),(1157,7969898764533436194951),(1159,6752269527285920596103),(1163,30829305680793252013326340),(1164,1040457421293019305),(1171,10330361346455935025169),(1172,9335097462319832539309),(1174,15348263093555541057591),(1180,76775645023141753464930473),(1181,13208440776058035019849),(1182,841831266569043628777309118470),(1184,32039854985043494433767428),(1188,8191345271156719689873),(1189,864795044384989340),(1191,32039854985041848588976134),(1192,1071983720276615337),(1193,113263121064073),(1194,89464348029142593159110664),(1195,11437445230550093045801),(1198,22952861790),(1199,7969822201690503454867),(1200,1121515618052923526),(1201,905324691513925785),(1203,262474420123940274566078980100),(1205,1072180899449401205105204060198),(1207,89464347903039054343864345),(1209,11806488200064943915039),(1211,279807396018245097444260397102),(1214,11363649245956354228265),(1215,1724914395572043824),(1216,1531279403542552601),(1217,1062975421309026341),(1218,229254952984596),(1220,99135754491495030840434713),(1221,1031427681043259561),(1222,2150079035656061487387155575750660),(1223,27447730180),(1224,98967322140813),(1225,14905541226988472623148),(1226,13208422760010325221414),(1228,112163609419913),(1229,4503209963429913108658319292170375),(1233,11363649248705133256724),(1234,1992424016840384200708),(1235,905310946544746641),(1237,74357498236005667501957255),(1240,138553096544457),(1241,11363487112520941248532),(1244,138550545940501),(1246,16912678967),(1251,11363649248705133297709),(1253,262473817026211143490002370566),(1254,1040432681274745001),(1257,69288585408782522452176451848590475270),(1262,905316444371361940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc03f88190edd 0x9f414281530236 0xf43a884b50a0e 0x17543b0872b062a) (w 0x334241874d027e 0x1c240c284810e0e 0xbc06f870f01b6 0x151a01ec5d30e62)) (q (w 0x18943b984550086 0x55408d805103f6 0xfe16180db019a 0x1dfc3d2881d0555) (w 0xd341b786590cb6 0x36c384803f0e2a 0x10f421b807c807f 0x121424684ad0e2a))) (q (q (w 0x33438f803f0087 0x1c3c06d8709030a 0xbe408e405981be 0x13f402c406d86d2) (w 0x170a03ec2790346 0x1dfc08284550842 0xd341b786590ee6 0x1d440ab8715091a)) (q (w 0x135401e806d00fa 0x16d43a6872b04f2 0x4fc2ea87610906 0x1c1c06880e1019a) (w 0x36c38481850902 0x1cc401780df0e1e 0x23a447f403d8ba6 0x18bc15b86dd090a)))) (q (q (q (w 0xc5c13786f30c4a 0x153427b82790636 0x264c4bf88cc80fb 0x10c13c81930bce) (w 0x1f40368059033a 0x61401e875509ee 0x1c2438787070902 0x36c06f80e101a2)) (q (w 0x1d34241802f019a 0x9e4398871f0eb2 0x1cac09f85d50ec2 0x18bc41c402f8ba6) (w 0x22cc16b86fd0386 0xfec10b837f0b06 0x1c7c1b4870905fa 0x120c24083150ea2))) (q (q (w 0x1cac13c802f040a 0xc7438785d50ec2 0x16442e98731027e 0x152c2538566807b) (w 0xd840f3877d09d6 0x18041bf85330a82 0x10e2c884b50902 0x53c0f4815905b5)) (q (w 0x8fc1b6809311ba 0x1c7c24986b30a82 0x1660bd85910902 0x21da036c5910869) (w 0x1f62c888dd022e 0x24c11a809103fd 0x17041cd87cc8127 0xb6c461833d09d6))))) (q (q (q (q (w 0x237403e81e9095a 0x8742d6809302a6 0x168c2d2805900da 0xf402185830b32) (w 0x16d41da871f02f6 0x14042418481062a 0x1d642ea876104f2 0x1d4425a831d0e1e)) (q (w 0x4fc398872b040a 0xf62c885d3005e 0x119c22480e50fd1 0x324097844880b3) (w 0x77c302874a81eb 0x11242568461085a 0x3d40a680e500fa 0x1d6409f829d0fce))) (q (q (w 0x180429981850902 0x11a4224407d8e1e 0x1b5c3a540c98192 0x77c3ca868f0862) (w 0x1a644ae40f58a02 0x20c42ae86f709d6 0x3d4230859b0d66 0x12a43ac824103ce)) (q (w 0x164409f82790a02 0x1f9c02c807c81eb 0x150c2a080f5043a 0x12a438f86010a66) (w 0x120409f82790a02 0x1663878185096a 0xee44e982a50485 0x113c22a81050202)))) (q (q (q (w 0x1bdc317878f0d32 0x166441886fd0dea 0x1c5407d870900b2 0xc542548751007a) (w 0x120c18b831b063a 0x9e40178501040a 0x17543b0872b027e 0x13542e987590e62)) (q (w 0x26240ba403d8586 0xe0c218837510ea 0x22fc33186770c32 0x16ec349868f1202) (w 0x121c03281df0aa6 0xc6c18e84a9091a 0x9e42808205062e 0x166c4964059827e))) (q (q (w 0x75422781df13a6 0x1ce414781090206 0xc7425484d5007a 0x16413c8501040a) (w 0x1d8409f802f0906 0x1d64398872b0baa 0x7443aa403d8ba6 0x1cc43ac8059007a)) (q (w 0x120c395802f0a02 0xf62ea85d30ec2 0xb5437e833d1181 0xcd41bf85831166) (w 0x3ec38a83fb042e 0x1c7c1b4870905fa 0x1d84102875104f2 0x120c01e84810b22)))))) (q (q (q (q (q (w 0x1cc4395813f005e 0x201202cc5d30baa 0x11540ef839b1146 0x191c3b9877f0d22) (w 0x1b414682ad0c82 0x12a4021832703ce 0xab2021c591096a 0x196c3bf87a5103a)) (q (w 0x54a032c36f0cb2 0x7a42d6809311ba 0x1b416d8327043a 0x1c5402185830b4a) (w 0x614032833d069a 0x9e438f875900b2 0x12d43b08501076a 0x12042c882050ea2))) (q (q (w 0xbc241803d0e1e 0x1754398872b027e 0x125c0ef40438ba6 0x8143ac8043090e) (w 0x1d8413c85010952 0x4fc0178483007a 0x17542e987310e56 0x124c064815e8087)) (q (w 0x11f414686b30b12 0x16609f818f08ee 0xa743f380c90625 0x11541db874a80fb) (w 0x190432287730dae 0x1b414688ed11be 0x14cc2a1807d043a 0x12d4280813f0b66)))) (q (q (q (w 0x102c185862681eb 0x46c02880b303f2 0x150422080c5093a 0x124405586b30892) (w 0x7a40af815b0926 0x162416d80c90386 0x2ce0bf8591096a 0xcdc1c085430935)) (q (w 0x2cc146829d11be 0xda402c80f51296 0x1d4425a85010e3e 0xcf409b8591040a) (w 0x1941a6871502fe 0x9e402184390e12 0xbc241803d0ec2 0x1754398872b027e))) (q (q (w 0x1540fc40598ba6 0x1134349810b0c5e 0x11c4239863a8167 0x64447882930166) (w 0x87c4c986350bd2 0x1b416d821d0386 0x1642c185990b4a 0xd0c1a6834b0e2a)) (q (w 0x1c7c3ac8065067a 0x135428084a9040a 0x10c21c85910586 0x1d84241803d04f2) (w 0xbc398872b0baa 0x260a02cc5d3027e 0xcf41ae80670a86 0x1e942dc84268167))))) (q (q (q (q (w 0x186a07ac8ed11e2 0x264c45f86250aa6 0x70c02a821f03f2 0x1b416d894f043a) (w 0xc4414682930522 0x57c04c80c901ea 0x18ec0e980b302c6 0x5fc22783810706)) (q (w 0x12342438715092e 0x10e43848059090a 0x1c7c3ac85910086 0x1d8413c85010952) (w 0x8143a884b509aa 0x4fc0178483007a 0x174c2ea87310e56 0xd1c3c582ac8087))) (q (q (w 0x1b3415e4055851e 0x19c1b7819d0cbe 0xd3c4d9405984f2 0xef402c8993033a) (w 0x113c1c1863b005a 0x15340e88487092e 0x15439c80430eaa 0x81424184a9007a)) (q (w 0x4fc13c87310eb2 0x1d84395802f0a02 0x139a016c5d50ba6 0x2443a381e9075a) (w 0x160c036823f08fe 0x120438f86010afe 0x179a01ec1270b22 0x166c48088310076)))) (q (q (q (w 0xeec05686330aa6 0x1c5424684a10fee 0x14843a887a3007a 0x34407083b50eb2) (w 0x140425485b50552 0x6140a6815304f2 0x120418a80db0e12 0x33409f872b0ec2)) (q (w 0x1aca021c0df0e1e 0x150424e836111ca 0x120438f85b306fe 0x8742d6809280b3) (w 0x19e25a858300da 0x46c04a80690e8d 0x1642a18541004a 0x49c09580670b66))) (q (q (w 0x6140a681530e3e 0x4142f340598902 0x150c10e82411202 0xc4409f83150b66) (w 0xec25e40918192 0x2442cc88310dea 0x12d418880590e2a 0x1d642c880430972)) (q (w 0x34407083b50e3e 0x32428082a9054e 0x36c3848185029a 0x1cac3b08481062a) (w 0x37c38780cd027e 0x42404d403b89aa 0x9e428084a9020e 0x9bc37988668087))))))) (q (q (q (q (q (q (w 0xec3aa839f0a9a 0xc5c24180430e72 0x9e43ac82a90636 0x1cac0178501027e) (w 0x34407085d50ec2 0xee2e98731005a 0x1aa438a865b12e5 0x1d443d18385007a)) (q (w 0x14041da82790a42 0x54c3b085b50e56 0xf60c28481029a 0x154c155819d0b0d) (w 0xd442e1881d0bce 0x196c3bf87a5020a 0x12341a6836f0cb2 0x4a402c404384f2))) (q (q (w 0x12041da814d007a 0x21bc0b1403d830a 0xe141cd82610d52 0x14843a884e709c6) (w 0x1d843958501076a 0x179c219841480b3 0xde405d80390dfe 0x98412a8405072a)) (q (w 0x67427584d10a96 0x46c01f89530336 0x1acc2a0849f093a 0xed413c84910926) (w 0x16440f388170a02 0x37c3878481030a 0x1b414f80cd0e3e 0x10c38a80db0e12)))) (q (q (q (w 0x4fc3ac80e101a2 0x2941308026807f 0x121401f40278152 0x205c02c802702c6) (w 0xcd4193835d03ce 0xed438f8591007a 0x1c3c0c28481019a 0x1c5406d870901be)) (q (w 0x1d8407080d10086 0xf609f87590e56 0xf1402284310825 0x1b5c028844b0782) (w 0x274c3bf878f0fa2 0x197432f81190e3a 0xdbc08486590cb6 0x1ce417c828f068e))) (q (q (w 0x1d641b484d5007a 0x12a401d80d1019a 0x1d840c282790a02 0x120c395802f0baa) (w 0x1c2406f870f027e 0x174c398802d01b6 0xfe14b8362807b 0x273202cc2e50f39)) (q (w 0x6244a4409185be 0x26617289628127 0x2da04dc50b06e5 0xb9c16940ad8012) (w 0x2de17582108167 0x17ba07ac5010449 0xb7c140410b832e 0x4662ad81fc822f))))) (q (q (q (q (w 0x9a097c52312ed 0x65c43d402784b2 0x56e27986bc82af 0x1c120c6c5831165) (w 0x13d40e841918666 0x67621781dc8327 0x29a0dcc4ef07d9 0x11640a240a787d6)) (q (w 0x11639e8044828b 0x104a0e0c579102d 0x3b405341cd8a52 0x746193837e814f) (w 0x8b20ccc1990381 0x6fc07982170012 0x163417185270576 0xfe433540f3852e))) (q (q (w 0x1bf42b987fe8383 0x74e2a688cd113e 0x1dfc33b85290741 0x1a2434784530c5e) (w 0xe14421888b0d26 0x257427041d780c6 0x10c402e894083bb 0x1ecc0e2819e83fb)) (q (w 0x15bc2ce87c1098a 0x7c43e0419f8ae2 0xfdc13184c70ae6 0xefc02e85eb07c2) (w 0x195427f83851116 0x1a3c35c86770d26 0xb0410e41f19086 0x7fe0e8857f0b4a)))) (q (q (q (w 0x1e3c0d68269055d 0x81634f86970c92 0x2382107c487129d 0x22a108c1e10b22) (w 0x8f4105814f00f6 0x18041338231046e 0x8442bf85850332 0x1ee0bd848103c2)) (q (w 0x1154036828d0409 0x1b84271839b0abe 0x22e0f0859109da 0x1614300854504cd) (w 0x124c359808b0afe 0x3e407e807b0922 0x1d6400084ed0e3e 0x1ce42ea802d076a))) (q (q (w 0xc5407d871501fe 0x1c2409f831d0e1e 0x1ea045c5d30e62 0xc74387808b090a) (w 0x4276871f062a 0x1ce42ea802d0eb2 0x4fc07d871501fe 0x22e2e987090e62)) (q (w 0x212c37a838d0ddd 0x157c19e840d0b86 0x16142a5806d05b6 0x3f41cd86e10516) (w 0x164426a845501f2 0x1614036421f83c2 0x5ec03d8211064e 0xa0c434820a80f7)))))) (q (q (q (q (q (w 0x8442c282db06ba 0x20437f84450302 0x1c7c03d870f00ae 0x427681ef0e62) (w 0x1d9c3ac8709027e 0x87c24281e10b22 0x4276808b0642 0x175401683b50eb2)) (q (w 0x3ec38a80ff0e72 0x174c38487310ece 0x1b414f837a80af 0x24640da89390756) (w 0x1ce438a80570ea2 0xb438f80ff01f6 0x173c2ea85d30e12 0x15dc2c182da80af))) (q (q (w 0x20624882dc80f7 0x58c0af80a9012d 0x1ec30085410102 0x5ec0ff81d906c2) (w 0xc5418e870f0902 0x35c156408b8e3e 0x1bd441f80bf0ae2 0x3e407e808b010e)) (q (w 0x4277875109da 0x1c5407f87390eb2 0x25e2e9813f01f6 0x1d6400084ed0115) (w 0x1c5407f87390ea2 0x2fe2e9813f01f6 0x6437f82730d59 0x19240b182b10142)))) (q (q (q (w 0x7fc349824106c2 0x4dc240817b03be 0x50200cc71f0eb2 0x179c239838b0112) (w 0x9ac1a18993117e 0x5bc0d3837104ea 0x196c30480190e1e 0x427680fd010e)) (q (w 0x1ce43a883b50eb2 0x4fc07d871501fe 0x122c24384850ba6 0x1d9c04b80bf01f2) (w 0x1d6400084ef076a 0x1d542e785d30ec2 0x1cc4384802d00ae 0x1d8200cc5d30baa))) (q (q (w 0x21e27d80578baa 0x2262e987590002 0xab42cd85df074d 0x3e414681f711be) (w 0xd7401c808b05b6 0x12d421182c10762 0x16440f0891912a2 0x4276871f09aa)) (q (w 0x1d9c3a68759027e 0x22e2e987510b9e 0x25e3aa84f500ad 0x439880890116) (w 0x1d343ac8709005a 0x1ce439785d30032 0x662e9870901fe 0x13ec3aa82090ec1))))) (q (q (q (q (w 0x22617284ed09e2 0x25c25a82c107f5 0x2643a680890ea2 0x13b400c871f05ca) (w 0x174c3ac802d0002 0x8144ae87248113 0x1040848103001a 0x20c22c85d50ec2)) (q (w 0xb400084ed076a 0xa3c00c817f0eb2 0x1ce409f84b90e62 0x1d32020c5d30112) (w 0xb40008041010e 0x174c09885d30eb2 0xa2c20f855e8083 0x78c02788e707ae))) (q (q (w 0x9ac10a404f8756 0x23c402a859d04ea 0x13c46e870f063a 0x140c364800d0c7e) (w 0x13b40f7875909aa 0x1d9c3b0817f051e 0x13e22c8083076a 0x1c0c1c0804d07a9)) (q (w 0x70c242814500ee 0x193437a87f1119a 0x237422c8083068e 0x152006c17f001a) (w 0x121418e8093027a 0x1bd400688cd0e1e 0x13c3aa8109035a 0xd1c00084ed076a)))) (q (q (q (w 0x1042ea87610206 0xb400c828f031e 0x1d64398813f0ece 0x362e980890e72) (w 0x23dc3f0824d0305 0x121c350404f896a 0x1ebc10381af0706 0x7bc09b804f0336)) (q (w 0x4fc0848103051e 0x167420c8794809f 0xe0c13a826b0b36 0x237c02a81f70c82) (w 0x13c387831d11da 0x4243a684f50eaa 0x13b43b38103001a 0x17543b087590002))) (q (q (w 0x4fc0c780410ea2 0x1cc40448739051e 0x174c016801902fe 0x454221400d8b9e) (w 0x17343aa40418dca 0x1d34020876109de 0x6439c87a700b6 0x12343ac802d0002)) (q (w 0x174c00687150ece 0x41c3d3817c8083 0x97c02c404f8ece 0x246449c855d0762) (w 0x1d340c9875512a2 0x1d442ea8761009e 0x123408387390082 0x6401687310ece)))))))) (q (q (q (q (q (q (q (w 0x173c2e9800d0e2a 0x66456872a801b 0xb5c37580e704fd 0xcbc2c8833102ae) (w 0xa5c38f88a50eaa 0x84c180402d85c2 0x198c317820106ee 0x15340dc404184f2)) (q (w 0x1041bb8537044e 0x13f413c86630402 0x15442a6884a8083 0x7344c98791009f) (w 0x1bf422784550712 0x104349869f0dba 0x3e44c785e70c46 0x3f427e82790812))) (q (q (w 0xd74040816480b3 0x2e4046808f0286 0x3c43a3806b013a 0x1bfc37680e9088a) (w 0x59c0b781730e1e 0xda438f875900b2 0x17543b08739001a 0x1c5439583b50972)) (q (w 0x1c243b3813f01f6 0x1a4c22740598ba6 0xf8431183890082 0x3e407e898f0bce) (w 0x10627e82790812 0x3c43a3806b1335 0x1bfc37680e9088a 0x59c0b781730e1e)))) (q (q (q (w 0x121424584870082 0x1cac07d871500b2 0x3409f83690eb2 0x1c242ea87610ece) (w 0x1d52020c4b90ba6 0x10400084ef0122 0x1d8400687390eb2 0x1caa020c5d30baa)) (q (w 0x1d3427d801303ae 0x3415187590082 0x1d9c09f85d50ec2 0x1f2020c5d30e12) (w 0xcc41ae821d0b4a 0xa5c25a806d1252 0x8a4345841080b3 0x1844100837701b2))) (q (q (w 0x13dc2a682790cc6 0x8c00d881e80b7 0x16c349844f0822 0x162011c27909ee) (w 0x8c3aa40598a0e 0x1c7c3ac80f900b2 0x1c542ea87610ea2 0x3f43b3813f01f6)) (q (w 0x1041da81170e56 0x174c384800d0e72 0xd7443c83ca8047 0x24a41e684d080b7) (w 0x27c02d81b70a86 0x1643aa854d09ee 0x20425683330e3e 0x1662408445087e))))) (q (q (q (q (w 0x5bc0b9870f0dfe 0x1c54011827902ce 0xed408b872b01f6 0x1ce43b3800d027e) (w 0x1d4438485d50ec2 0x1e82011c5d30082 0x20d433080778386 0x1cac00c82790c1e)) (q (w 0x6cc1aa87da810f 0x1d5425a8591010e 0x1d343b382970326 0x23fc21888be810f) (w 0xd0c1a585bb044e 0x1b5c330837506ee 0x1404306860f103e 0x1cac00c827900c6))) (q (q (w 0x14c43aa40198eb2 0xb7c4c584f50662 0x123438a80190002 0x4fc38f8759010e) (w 0x3439c82970ece 0x1d4438485d50ec2 0x174c011874d0082 0xb6c0ac84ac8033)) (q (w 0x1d1c1cb81e907fe 0x53c0db80f109a2 0x19c10e814902a6 0x1b40e885a50b5a) (w 0x64c3aa84b50b22 0x17543b082970e3e 0x1c540b3845f0ece 0x1c3c199848102d6)))) (q (q (q (w 0x1ce409f801902de 0x1d3400680410ea2 0x19e2e987090046 0x199c0e880a102c1) (w 0x110435985a30256 0x19c24284ad0876 0x1c5438786ff0902 0x59c0b5816f02e6)) (q (w 0x1d44011845f0032 0x4fc38f87090082 0x662e98739001a 0x23cc42d890b0655) (w 0x8e22c82e102fe 0x1154227838d009d 0x404020c7730f1e 0xdd432c865b020a))) (q (q (w 0xd34395827910fe 0x1d52027c1690ece 0x13b4277811f00e2 0x12e402780010106) (w 0x17543b0813f0eb2 0xed426b870f05c2 0x64011871508b2 0x13e2e9800d0e72)) (q (w 0x12d4283859103b9 0x153432c87550ee6 0x9e443f83750a96 0x13c3a881170e56) (w 0xd341da85d50ec2 0x8c38a81690ece 0x1ce400c84d70e1e 0x123409f85d3001a)))))) (q (q (q (q (q (w 0x1d9c00680230e2a 0x13e00c85d30e72 0x162407381e906f9 0x12d40c6815705ae) (w 0x16444218751007e 0x1a743aa878f0df6 0x1c7c01681930d2e 0x17543b0829706d2)) (q (w 0x641708767027e 0x13c3a6800d0e72 0x7a41b5403f8ba6 0x12e446b85210eaa) (w 0xd7402540678e9a 0x2c0338751036e 0x39c05387470abe 0xae415d86eb0336))) (q (q (w 0x1c540bf88910662 0x13c01f8485091a 0xa5c2ea801905c2 0x1d9c006871f0e72) (w 0x174c057800b8ba6 0xfe2e980568033 0x1dfc35c819f08a1 0x10432d404b8caa)) (q (w 0xd1c1ba887f0cb2 0x532020c1090206 0xccc01289030786 0x5fc22c80ed0902) (w 0x86c1298858804b 0x2e411782870126 0x1d1c04e80bd028e 0x1eec22280e701de)))) (q (q (q (w 0x13e0bf845900fe 0x1b5c22783f31395 0x197c24584870f1e 0x5c41ba80410cb6) (w 0x94387804f0dfe 0x343ac81030212 0x158400c83b5068e 0x41c38a84fd04f2)) (q (w 0x1d9c09f803f06d2 0x1062e9872b0016 0x13bc3aa80711209 0x10400082eb09da) (w 0x1d6425c803f0ac2 0x10600c85d3001a 0x113c22684650381 0x1dfc3c7845508a2))) (q (q (w 0x196c2a8854d0ee6 0x5c41ba887f0cb2 0x1d64084804f0dfe 0x1c5413c83b5068e) (w 0xda43958761020e 0x23a405840578e1e 0x104400d846f003a 0x1e3c2fe844f089a)) (q (w 0x5c41ba865b0cbe 0x40c084804f0dfe 0x1d8413c8369076a 0x1c3c0bf84590e56) (w 0x1c541a38057090a 0x41c38a8025020e 0x1043a880b70baa 0x2c006871f0032))))) (q (q (q (q (w 0x6e2e98767027e 0x1a4c344804b0d1d 0x761c2884309fe 0x1ec410687e11331) (w 0x1a22020c4b50366 0x7c2025c69312d6 0x42400e848708a6 0xe74009872b0206)) (q (w 0x1d34151875909f6 0x11541dc81f88027 0x18bc4e98699058a 0x114437e86f50dee) (w 0x424081894f0b36 0x13e07684c8803b 0x10c42f1805d048d 0x4ec18f88c70c6a))) (q (q (w 0xa2c2be804f0e1e 0x152c2a981c309d6 0xe6c2cc859b0592 0x114440e85c305fe) (w 0x1dfc1ba836f08aa 0x1a2433186550ee6 0x42400e844f0d26 0x12a41a387590206)) (q (w 0x643a6850104f2 0x4c3a88755096a 0x1d9c005801b007e 0x762e9813f001a) (w 0x17ac33b84b307c1 0x222c227805d0d1e 0x40c0848453129e 0x74027c4870a02)))) (q (q (q (w 0x9e4254800b0eb2 0x1d3401f8501027e 0x762e987670036 0x1d6400e804f0325) (w 0x4fc13c84a90016 0x6c3a6803f0a02 0xf0200ec5d30ece 0x13e28083bf03fa)) (q (w 0xac10687890031 0x12d43d887e1072e 0x6cc27684f50eaa 0x1d4400e872b0002) (w 0x343ac803f0026 0x1d343b3813f0016 0x2e2e785d30036 0x13d43a880410ea9))) (q (q (w 0x361da84ed09f6 0x2402009c12b02bd 0x661a287ed0392 0xdd200dc13906e9) (w 0x17b432d401d8c26 0x13a01fc01b0dbe 0x1afc49d4041929e 0xe143b087550d52)) (q (w 0x120c2ea803d09fe 0x1cc4395802f0076 0x13e2e987510ba6 0x1e8c0a9825d0c01) (w 0x15e2ea83330902 0x61438a80fb0e11 0x2c066805702f6 0xfa02bc04f0ba6))))))) (q (q (q (q (q (q (w 0x1ac201fc3470212 0x74016405d82fe 0x1c542468169069a 0xe7401f873900ba) (w 0x13c3a88759019a 0x2c02b87190e1e 0x1cac13c876706d2 0x1ce200ec13f0ba6)) (q (w 0x743c2402d90fa 0x173c00580570e32 0xfe2e985d50ec2 0xc0c2a881250cfd) (w 0x18d418a88b50b3a 0x714162829b057e 0x9b40fc87470336 0x178c028807903f6))) (q (q (w 0x4241f989030236 0x197c3bf86290dae 0x6c32c865b0cba 0x8c0bf8739068e) (w 0x33c06e8759019a 0xb202ec74d04f2 0x1d3402e8715020e 0x13c3a880cd003a)) (q (w 0x2c02b870f0e32 0x175c3a085cf0ece 0x1cac2ea87610e92 0x213a00ec03f0ba6) (w 0x1a7c34d86550d86 0x1efc4d284de805b 0x13e2428192807f 0xfec19887551122)))) (q (q (q (w 0xb8414b880f0576 0x166c49e40578e3e 0x121c229804080bb 0x1f44084805d0b82) (w 0x196c32e877f0f1e 0x1ce41a3801b0cb2 0x10c3b0404180ae 0x4fc01d84830baa)) (q (w 0x384068872b0eb2 0x10e2e987310016 0x6640b1825903a1 0xdbc01b833d0afe) (w 0x1ce401f86590da2 0x140413c84b90e3e 0xde1cf87150e56 0xd1c08481cf06dd))) (q (q (w 0x64c2428487006e 0x12a43aa851f0a9a 0xf402183b50a02 0x1d64066802f0076) (w 0x9e42e78767003a 0x1d8439585d70e82 0x120407080d10baa 0x1c2406f870f030a)) (q (w 0x174c005873101b6 0x2542a08600805f 0xd740f2805900f6 0xde0bd83330e3e) (w 0xdc01dc0ff0e71 0x49c0948747043a 0x1c7c0bd814d02a6 0xde199848104f2))))) (q (q (q (q (w 0x1b40b1804f0ea9 0xec38f829706ba 0x4a43a3821d014a 0xdc0a6874d024e) (w 0x6ec07d871502f6 0x120419982fb036e 0x2c06687090e32 0x173c3b3801d0e3e)) (q (w 0x1d8439585d70e82 0xde01785d30baa 0x17041e2859b0361 0x18b43c7877f0cf2) (w 0x5c00f86270c4a 0x140425480e30042 0xa8c00a80e28043 0x1fd400f4015826e))) (q (q (w 0x38c229894f002e 0x543a380390182 0xccc0c2814d024e 0x14042548481019a) (w 0x943a68021090e 0x1ce41a381070e2a 0xa8c09b803709ae 0x175c3a08279005e)) (q (w 0x1d6439585d50ec2 0x174c2e787670016 0xa2c05481ea802b 0x10dc08c83a90856) (w 0x240c3a380ad0022 0xa841968081134e 0x8c0bf84b50a0e 0x72c4ca877a802f)))) (q (q (q (w 0x5c3aa854d09ee 0x6c32c87bf0efe 0x3340118739068e 0x5e395874104f2) (w 0x1d3428084a90081 0x1d64066817f002e 0x9e42e78767003a 0x1d8439585d70e82)) (q (w 0x33c01b802f0baa 0x2c2e980150e1e 0x1d542c88156802f 0x21fc39c854d05c2) (w 0x12341a6810702d2 0x5438780170e2a 0x1d9c00580cd006e 0x175c3a082790b9e))) (q (q (w 0x174c2ea87610e56 0x27743a64015805e 0x5406f870f019a 0x174c00580db0e12) (w 0x1e9432c8220802f 0x24043f8864d0eee 0x179c1a3828f122e 0x6e43282410212)) (q (w 0x1d443aa84b50582 0x17543b084fb09ea 0x7bc06681070e2a 0x4276813f0e3e) (w 0x61407080d10eb2 0x1e9c06f870f0902 0x2c06d8709002a 0x174c09880170ba6)))))) (q (q (q (q (q (w 0x24e42ae83b0802f 0x173c487891912a2 0x1d5427d87510e72 0x763a6876109ea) (w 0x7bc083801b0e29 0x120407080d10e3e 0x13d43aa84b50582 0x1d343b084fb0ea2)) (q (w 0xce42ea801d09da 0x37c3878185002e 0x1d6400080db0e12 0x4fc00580cd002a) (w 0x174c09885d30e62 0xb7c01d8708802f 0x174c00a81ef0f12 0x5ec0c8401b802e))) (q (q (w 0x1ce408385d50e2a 0x2c066848108da 0x6c00b85d3002a 0x34482874c803b) (w 0x7438c85d50ec2 0x33400080170036 0x174c3ac80150016 0x2e21b88f88003)) (q (w 0x268c15881a90d59 0x563d287d2801b 0x264c1b884b706e9 0x124c0518162802f) (w 0x230c20d84ea8037 0x7e13a8992803b 0xdda006c9010019 0x240200fc371003e)))) (q (q (q (w 0x5e00b801f0426 0x2e200fc12d0021 0x1f8a010c0310056 0x2e2011c353038a) (w 0xbdc18c4025813a 0xbe3c5897c8057 0x442018c58d0e6d 0xde18e80d305e6)) (q (w 0x201a01cc16f0346 0x1dc41c403b873e 0x1834307862b0cc2 0x13fc3cc403d84f2) (w 0x13dc3c9403f8346 0xbbc399404184f2 0x13e0e2898c8087 0x170c12f826110d9))) (q (q (w 0x2104271854b06b6 0x5fc3b487f10386 0x1c5c3ab84b50ba2 0x15842ca85930ea6) (w 0x255c3bf828f005e 0x9e41b786590eee 0xc3c08380430d56 0x200a021c2f70e5a)) (q (w 0x12b2021c043068e 0x1cea02bc49311d6 0x1fca021c2e90086 0x12bc266405981be) (w 0x1b0c0fa84db0336 0xe1c3d6405d8c56 0x141427040678342 0x133a036c58b096a))))) (q (q (q (q (w 0x2cc0d540718a0a 0x1ee000872280ef 0x210427185d106b5 0x249a03fc58b0a0a) (w 0x96c2af408182e6 0x22f2041c4e709c2 0x432b40878a1a 0x22e28987d68113)) (q (w 0x92043c58b010d 0xea4297402580d6 0x5bc01b408f8a1a 0x52c1838152806f) (w 0x1c625a80708123 0x1c4435580df00c9 0x24e0b688f480cb 0x1c4a04ac0eb0235))) (q (q (w 0x71c097409781ca 0x1b5c44388b50ace 0x122424787bf0efe 0xdd443f86590cbe) (w 0x26613c816b069a 0x13dc1a381cb03a5 0x195436084dc813b 0x2860b587ce813f)) (q (w 0x16fc37e809f0ded 0x29e06480c6813f 0x153404f856f10a1 0x97c2af409f868e) (w 0x2be1c7872c8153 0x2e0058491000d 0x2c62c883ab1355 0x133411d88150ec9)))) (q (q (q (w 0x2ce28384b5036e 0xb3c1af80a909c5 0xa5c2c8807d0576 0x6dc0598298816f) (w 0x97c16d40b3896a 0x2e62c881e7109a 0x441d8853d016d 0x1b6416d8423060a)) (q (w 0x2414b84b50b22 0x3142c08219001e 0xb3c15d4009888e 0x4205bc297060a) (w 0xe5c008c52b0136 0xacc26784cd0806 0x164403e8889064a 0x160410c8005096a))) (q (q (w 0x24271407d888e 0x1644062807d016e 0x100c0084009896a 0xad412684cf099a) (w 0x16a418680cb1112 0x242c483110b4a 0xa5c25a85910432 0x87449480b28013)) (q (w 0x3c00284b503ce 0x14fc05440058012 0x87415a85c9099a 0x2e416d82d70b12) (w 0x240078297018a 0x1427186d90846 0xafa002c591096a 0x460db84cd0476))))))))) (q (q (q (q (q (q (q (w 0x1400880b90439 0xa5c25a800f0012 0x8742248308800b 0x93429f83eb057e) (w 0x6ec15084cd0762 0xc9410e40098006 0xe5400882bf0a56 0x2426784cd049a)) (q (w 0x7a41bd81bb0542 0x138c270884d032a 0x1414b84b50b22 0x22ac05883968013) (w 0x14ac3eb84cd0376 0x169c2c4844907ce 0x1414b84b50b22 0x3e00485570002))) (q (q (w 0xd412680b106f1 0x12d40db8011099e 0x132a008c005052e 0x11241f383970ada) (w 0xd6c16d830d0b12 0x164405881e90db2 0x240028297096a 0x87400080050cae)) (q (w 0x14aa002c011001e 0x133c26683950ada 0x2425a80050376 0xa5c05c80110002) (w 0x11040f9400580f6 0x4ac24888328013 0x4601e8110801f 0x55a01ac48d10fd)))) (q (q (q (w 0xf614b880f0dc6 0x1600285050ec9 0x12008c0630021 0x60400d40058002) (w 0xee27c803a8037 0x1fa02dc17900b5 0xf8c047407b896a 0xf60cb803c80fb)) (q (w 0x19a02fc27700bd 0x8cc0a9406781c2 0x1f6203fc9910122 0x2c256408f82fe) (w 0x24608387168017 0x23d204dc2170675 0xd3401a40a982e2 0x4e0bb8012806b))) (q (q (w 0x1d8a058c4eb0ead 0x21742ec8757013a 0x9140e587ec813b 0x14343a9872d0eae) (w 0x162059c5130a36 0x6143a187110d56 0x16614781670316 0x1d5c05bc4f50265)) (q (w 0x258c01587630e9e 0x1cb43ae845b0bb2 0xc3c05b874e8057 0x163403b868d0eae) (w 0xac38580ff0e76 0xae39687230eba 0x1d3c3b488490325 0x1a343ab87630ba2))))) (q (q (q (q (w 0x1f642c680770bb2 0xae39687230056 0xb9c39d80ff015d 0xc3a015c72d0056) (w 0x1a433b870101ea 0x39c22786570d1e 0x1e0c42d811d019a 0x1e1c177809d114e)) (q (w 0x1da424283b50056 0x2440bf845b0ba2 0x1d4c27f87c480ef 0x24040e1839b1082) (w 0x1dcc01187f108aa 0x9dc030875d0eee 0x2be27f8954813b 0xc3c1cd85011075))) (q (q (w 0x141425a85d90106 0x189433880af0ea6 0xac0308277013a 0x124c2e88769090a) (w 0x2762c580770122 0x23b40ba8017061d 0x2be3ae86590c82 0x1dcc3bf81cd08a9)) (q (w 0xd1c3ab809d015e 0x55408685d10ed2 0x1244249800707e2 0x40c2f585e70122) (w 0x92430b84850212 0xac03b828f00ce 0xe7c01688a480ef 0x1dc016c1cb09f2)))) (q (q (q (w 0x1da41a384850056 0x9e401740778ba2 0xd1c01585d90ec6 0x1dc4de409d851e) (w 0x12b40bf809080ef 0x48c4af80888123 0x62403981070e2e 0xbfc0d2804e80e7)) (q (w 0x40c0fd81f9008a 0x1dfc36d836f0152 0x19e429b86630c5e 0xf1413d867b0ce2) (w 0x21743a988a70496 0x140421987f90eae 0x1841a383b50eba 0x116c015830f04ee))) (q (q (w 0x13c0398700809f 0x116c17785d10ed2 0x22f421283b080e7 0x1414053886b0e06) (w 0xf02044c58b096a 0x19442438677129e 0xe7c4ab802d0652 0x144044875709f2)) (q (w 0x33406f811b0e22 0xed416181ef0eba 0x40c39981090b6a 0x12c24383668113) (w 0x13e41cf802d0652 0x1004048402d8396 0xe0423788d10fae 0x1764282844f089a)))))) (q (q (q (q (q (w 0xb43ab81d5096a 0x4243ae81030112 0x1d4c0bf802b0e66 0x41c38b834700ee) (w 0xb607f870b00e6 0x1a9400c88850a71 0x1aa42f6862b138e 0x193432887a50d6e)) (q (w 0x68c27f828f0eba 0x240404e4019870a 0x179c36780190046 0xe143d680d10e3a) (w 0x424033802d0346 0x1c2c0398733051e 0x66015875d01fe 0x6600c845b1379))) (q (q (w 0x1eb2011c1850d55 0x1d0a016c03f0ae6 0xba417a873b0032 0x19e05a80aa8097) (w 0x152c0238203080d 0x16343ab89530cae 0x48404b885b0c6e 0x12c28087d90326)) (q (w 0x17443b4845b0e9e 0xac3c0830f04f2 0x195a039c4ab085a 0xd5c00f807790b6) (w 0x20c439d859905d2 0x24c32c877f020e 0x1cc21e84450e02 0x128c3c0845b0056)))) (q (q (q (w 0x12340aa84ab093e 0x1d4a00fc5d10ed2 0x1e3c066806d1086 0x64c32d811d0eae) (w 0x1c043a780930096 0x10ec20d841d086e 0x194255845b003e 0x9e42e88769091a)) (q (w 0x7e0158781061e 0x116c174835700ed 0x53c052836480db 0x4ac00983150e06) (w 0x240c066859f00aa 0x2b415187690cae 0x4ac02140138e76 0x4c001885b1192))) (q (q (w 0x10f422280ad00da 0x176c2e8845b1362 0xac3c0830f04f2 0x4e255849f0946) (w 0x195c04280b51055 0x1fe42c280b080ab 0x1a4023870105ae 0x163444888c300aa)) (q (w 0x216c39d805112a6 0x12c00c8121023a 0x116c0f780130e9e 0x9e42e887690bb2) (w 0x127c0158781061e 0x161400e40138956 0xfa44488047080e 0x47442d873b1056))))) (q (q (q (q (w 0x643ab80310242 0x1d3c03087f90096 0x107c21d84370e02 0x1c8c00f87170026) (w 0x17443b485d908b6 0xac3c0830f04f2 0x19a009c4ab093e 0xb440b1805710aa)) (q (w 0x1c5c17480c31122 0xcf41a3834d0e76 0x17443b4878108b6 0x76255849f0946) (w 0x1fe439d8031120d 0x11c3a78701009e 0x39c32b806f00d2 0x48408e885b00a2))) (q (q (w 0x9e42e8876908b6 0xbbc0158781061e 0x74009801f8f0e 0x212403240138956) (w 0x27c299805c803b 0x13dc2a681cb04f2 0x12e03c80948063 0xf5c07283ab0cad)) (q (w 0x1c5a027c04b0236 0x195c1918107104a 0x1aac025804f00de 0x1d4c03e802f062a) (w 0x4c015827908b6 0x2cc1a38059051e 0x17443b480190e9e 0x1fa025c30f0f02)))) (q (q (q (w 0xf241d480710646 0x1bc0898657010e 0x12d402181db009e 0x7bc2c5804b108a) (w 0x4c2ed845b0056 0xd1c02c82c30546 0x1da400c874f0166 0x4e18787810ba2)) (q (w 0x88c32880310ea5 0x2cc009875712ae 0xac1a380190e9e 0x17443b4830f0f02) (w 0xbc011806c8027 0xb5c19e828d053e 0x1e04187827905a2 0x1d4c174858d0056))) (q (q (w 0x25c036401988ba 0xdbc1ba86ab02ce 0x18ac32f82e904f2 0xac00c81c30fda) (w 0xc3c3c0845d0ea6 0xa7c0bf806c8033 0xcf41a682d50e2e 0x17443b487810032)) (q (w 0x195a00cc2e90b1a 0xa7c0bf885b10aa 0xd3416a82d10e2e 0x68c3d64023867a) (w 0x1d5c4698753114e 0x1c0416b828d0ff2 0x163403480470092 0x33409080510e9e))))))) (q (q (q (q (q (q (w 0xdba017c2e9023a 0xb5c35581c30f96 0xbc32b829f01ca 0x48408e885b00a2) (w 0x1404174858d04f2 0x5fc00e402f8e9e 0x64011802f030a 0x4c39d858d05d2)) (q (w 0x9e42e8876908b6 0x4e0158781061e 0x1d5c38b854d0069 0x21540f4878302ce) (w 0x39c0778657008e 0x163414b803d05ae 0x17443b485db08b6 0xac3c0830f04f2))) (q (q (w 0x23c009878705de 0x26f4009c013003e 0xaec44b803c8033 0x163438580cd01aa) (w 0x763c3829705c6 0x17640e187ef106d 0xec07d82d706b2 0x1a4c347862f0cee)) (q (w 0x229c27f801d1086 0xac3a7858d0ea6 0xa5c17180130e16 0x7e00c873b0f0e) (w 0x42c1ae8801108d 0x95c16b871703da 0x1c2c39180fb05b2 0xb8c00f8005052e)))) (q (q (q (w 0x1cec2c681ef0f0e 0x16009802b0032 0xfba00fc8130075 0x1dcc22688a508c6) (w 0x8e33986710f1e 0x2284187842f01ed 0x13e42e887690046 0x1c2c00f875d073e)) (q (w 0x3e407e802b0026 0x4c38580db0eae 0x66c3c7881a8047 0xbe088881f0c12) (w 0x3c19f8009000d 0x254c0f4804d09c6 0x1cec2c6808312c2 0x174425a85050032))) (q (q (w 0x17643a780050046 0x1f5c0108396801f 0xf8c21d80a30bb2 0x1c043888717001e) (w 0x1c2c0b9816f02d6 0x8c25a85050026 0x3e0b3874f000a 0x5ec430846b0269)) (q (w 0x54403f80c90622 0xa3438883150066 0xabc01b82b1037a 0x23440cd8991046e) (w 0x11341c0846f00e2 0x18243d2878f089e 0x1e041b4800f0222 0x16340f78023096a))))) (q (q (q (q (w 0x1d3c03180190e76 0x1c2c06d82a30056 0xb2007c0050026 0x3c3a988a70346) (w 0x1c2c015800501b6 0x2082002c74f0026 0x260401f86930ae6 0x189a007c0db0346)) (q (w 0x8627f896f130a 0xc5421c84c30e21 0x1c8c010819b0ff6 0x3c3c382e30b1a) (w 0x6439d80130e16 0xc3c00e802b04f2 0x6439d800f0f02 0x4c385802b0e9e))) (q (q (w 0x34c21c400f8ea6 0x1ea00ec7110d56 0x8628280b903d2 0x207c18a82e31019) (w 0x5bc06a84390f0e 0x760318711003a 0x26e4011c2e30079 0x1d5a016c58d019a)) (q (w 0xbc0228505114a 0x16340088585089a 0x18243c782790a02 0x183436b86070ee6) (w 0xac008c0630222 0xda4016870b0e9e 0x6439d800f0f02 0x3f4107402f8026)))) (q (q (q (w 0x6740c9801f01f2 0x1df200fc0630a02 0xbb401389530012 0xb2c03d88410036) (w 0x1d5c282885d059a 0x16142e88769003e 0x1d3c2c6802b0eba 0x1c041b4802d0ac2)) (q (w 0x1e0409b802f02e6 0x6439d8005001e 0x20a004c0130e16 0x1ec167801b0762) (w 0x12d442e80b90042 0x1d5a00dc58d0a0a 0x1d743b4801b003e 0xb42b0874f0056))) (q (q (w 0xbc0b9870106d2 0x140078781026e 0x4c38580190e76 0x72002c5d10012) (w 0x42004c2790a02 0x4dc002871702d6 0xda4015802d0012 0x6439d800f0f02)) (q (w 0xc3c009870b0e9e 0x2611c87ac800b 0x1b74226804508a9 0x1894317878f0ee6) (w 0xe6c01c81fb0c4e 0xe041ec83cf00a2 0x9e427e81a30012 0x11bc1a4800a801f)))))) (q (q (q (q (q (w 0x1e3c00a844d0a66 0x68c004838108ae 0x1114015830f09fa 0x43c0fd4011800a) (w 0x1c4438b80110c4e 0x9e40b3816f02d6 0x68c27e805f0e02 0xac009870b061e)) (q (w 0x196c00b88028023 0x56a00ac30f0eba 0x268c00689670a9e 0xa4c2f380150f4a) (w 0x1d5c004838d0eba 0x1c04222800f0a1a 0x14c002845700be 0x13f413c8011103e))) (q (q (w 0x4c38581a3061e 0x1e9400a400d8056 0x3407c85e71022 0x9e4008881f00a6) (w 0x4c3858009071a 0xac18784fd0346 0x1c41d940098f02 0x10f41ec83cf0052)) (q (w 0xc289845707c6 0x14cc15e860c801b 0xa438084d30102 0x94427b854d00ea) (w 0x3404584b50eae 0x1e0413c85610006 0x17443b4802b061e 0x1d4c00284570a26)))) (q (q (q (w 0xe009870b0012 0xe8c3c7877f0949 0x159c02086d30da2 0x153427b82790eba) (w 0x109403583b2801b 0x61c05d83d9079e 0x8ac02f8701088a 0x134c0cd8991037a)) (q (w 0x1d5c27b800d0a66 0xac0f784af096a 0x1da43c082a3061e 0x1422b85130ba2) (w 0x243a980130e16 0xc4778003026e 0x144c151802b03de 0xe00280090ea6))) (q (q (w 0x57401281270cad 0x1c02d80a3011a 0x111400584790932 0x20438b87010302) (w 0x1a4c33186110142 0xe041c98391089e 0x1e0413c87230006 0xac18780190e76)) (q (w 0x1422b85d10ed2 0x243a980130e16 0x1c4435583dc8007 0x243c082790006) (w 0xed4009870b0056 0x7b2001c30f000a 0xb5441682d7108e 0xb8c2c680f30136))))) (q (q (q (w 0x14ec2ed81ef052e 0x1e1c2c682e3108a 0x1400180130056 0x130a003c0190e76) (w 0x1cec2c682e30e46 0xc3c380070032 0x226c02f87008013 0x66c11a822b05ae)) (q (w 0x1fec0df87970cae 0x1c0bd80090a4e 0x1d4c2a680990e2e 0x14ec42284ed0eae) (w 0xa5c3c087690b2e 0xc3c385d105c6 0x4c385802b03de 0x115c00c873b0b1a))) (q (w 0x26e2001c30f000a 0x8a002c0030026 0x1cec2c680050bb6 0x1d9400180cd0032) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h44 h58 h59 h62 h112 h122 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1023,(R u101 Z1934 101),Z3412⟩,⟨Z186,Z1215,(R u112 Z2371 112),Z3668⟩,⟨(R u43 (R u11 Z525 11) 43),(R u21 Z1456 21),Z2666,(R Z3916 u62 62)⟩,⟨(R u112 Z812 112),Z1712,(R u121 Z2940 121),(R u112 Z812 112)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R u101 Z1995 101),Z3501⟩,⟨Z334,Z1282,(R u128 (R u112 Z2473 112) 128),Z3742⟩,⟨(R Z616 u75 75),Z1527,Z2699,(R Z4013 u62 62)⟩,⟨Z897,(R u43 Z1774 43),(R u121 Z3132 121),Z897⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1129,(R u112 Z2052 112),Z3563⟩,⟨(R u11 (R u1 Z408 1) 11),(R Z1340 u122 122),(R Z2562 u58 58),Z3787⟩,⟨Z697,Z1556,Z2796,(R Z4076 u60 60)⟩,⟨Z933,(R Z1842 u44 44),(R (R Z3234 u59 59) u64 64),Z933⟩⟩,⟨⟨Z160,(R u85 Z1171 85),Z2276,Z3618⟩,⟨(R u42 Z479 42),Z1423,Z2641,Z3835⟩,⟨Z774,Z1596,Z2859,(R Z4162 u60 60)⟩,⟨Z971,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3319,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1037,(R u101 Z1941 101),Z3433⟩,⟨Z265,Z1233,Z2398,Z3707⟩,⟨(R u43 (R u11 Z532 11) 43),(R u85 Z1482 85),Z2677,(R Z3937 u60 60)⟩,⟨(R u112 Z821 112),(R u42 Z1729 42),(R (R u121 Z2945 121) u122 122),(R u112 Z821 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R u101 Z2000 101),Z3510⟩,⟨Z346,Z1305,(R u128 (R u112 Z2480 112) 128),Z3756⟩,⟨Z647,Z1537,(R u37 (R u21 Z2720 21) 37),Z4019⟩,⟨Z903,Z1797,(R u121 Z3150 121),Z903⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R (R Z2112 u106 106) u107 107),Z3570⟩,⟨(R u65 Z450 65),(R (R Z1363 u28 28) u59 59),Z2580,Z3794⟩,⟨Z718,Z1561,Z2803,(R Z4100 u62 62)⟩,⟨Z944,Z1848,Z3252,Z944⟩⟩,⟨⟨Z172,Z1190,(R u101 Z2320 101),Z3635⟩,⟨Z491,Z1430,Z2645,Z3861⟩,⟨Z780,Z1606,(R Z2884 u64 64),(R Z4167 u62 62)⟩,⟨Z982,(R u101 Z1894 101),Z3326,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,(R u37 Z1960 37),Z3439⟩,⟨Z290,(R u57 Z1242 57),(R u112 Z2412 112),Z3713⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1493 85),Z2683,(R Z3959 u62 62)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1750,(R u121 Z3040 121),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1106 85),Z2023,Z3517⟩,⟨Z379,(R (R Z1314 u28 28) u58 58),(R u57 Z2490 57),Z3773⟩,⟨Z657,Z1544,(R u101 (R u85 Z2746 85) 101),(R Z4047 u60 60)⟩,⟨Z923,(R Z1813 u107 107),(R u128 Z3199 128),Z923⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3577⟩,⟨(R u42 Z469 42),(R Z1388 u75 75),(R Z2592 u122 122),Z3826⟩,⟨Z722,Z1569,Z2814,(R Z4145 u60 60)⟩,⟨Z957,Z1866,(R u128 (R u112 Z3296 112) 128),Z957⟩⟩,⟨⟨Z177,Z1195,(R u42 Z2336 42),Z3652⟩,⟨Z502,Z1437,Z2650,Z3880⟩,⟨Z791,(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z791⟩,⟨Z992,Z1905,Z3337,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),Z1983,Z3473⟩,⟨Z300,(R u121 Z1268 121),(R u128 (R u112 Z2464 112) 128),Z3719⟩,⟨(R Z612 u75 75),Z1503,Z2692,Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1763 u106 106),Z3105,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z88,(R u85 Z1110 85),Z2044,Z3525⟩,⟨Z401,(R Z1336 u122 122),Z2541,Z3780⟩,⟨Z683,Z1548,(R Z2777 u62 62),(R Z4062 u60 60)⟩,⟨Z928,Z1822,Z3227,Z928⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R u112 Z2267 112),Z3614⟩,⟨(R u42 Z474 42),(R Z1392 u75 75),(R Z2615 u59 59),Z3830⟩,⟨Z766,Z1585,Z2838,(R Z4156 u60 60)⟩,⟨Z967,Z1870,(R u128 (R u112 Z3307 112) 128),Z967⟩⟩,⟨⟨Z182,Z1200,(R u112 Z2359 112),Z3658⟩,⟨(R u43 (R u11 Z516 11) 43),Z1442,Z2657,Z3884⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R u121 Z2936 121),Z805⟩,⟨(R Z1014 u28 28),(R u37 Z1910 37),Z3357,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1025,(R u101 Z1937 101),Z3424⟩,⟨Z187,Z1220,Z2375,Z3670⟩,⟨(R u43 (R u11 Z528 11) 43),Z1470,(R Z2671 u60 60),Z3922⟩,⟨Z814,(R u42 Z1723 42),(R u121 Z2941 121),Z814⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R u101 Z1996 101),Z3505⟩,⟨Z335,Z1288,(R u128 (R u112 Z2475 112) 128),Z3743⟩,⟨Z617,Z1532,(R u37 (R u21 Z2710 21) 37),(R Z4014 u62 62)⟩,⟨Z898,(R u43 Z1782 43),(R u121 Z3137 121),Z898⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u21 Z1130 21),(R u112 Z2054 112),Z3564⟩,⟨(R u65 Z437 65),Z1341,(R Z2563 u58 58),Z3789⟩,⟨Z702,Z1557,Z2797,(R Z4077 u62 62)⟩,⟨Z936,(R Z1843 u44 44),(R (R Z3236 u59 59) u64 64),Z936⟩⟩,⟨⟨Z161,Z1182,(R u37 Z2278 37),Z3619⟩,⟨Z480,Z1424,Z2642,Z3837⟩,⟨(R Z775 u75 75),Z1597,Z2863,(R Z4163 u62 62)⟩,⟨Z972,(R u101 Z1889 101),Z3321,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1038,Z1957,Z3434⟩,⟨Z284,Z1234,(R u43 Z2399 43),Z3708⟩,⟨(R u11 Z533 11),(R u85 Z1487 85),Z2679,(R Z3938 u62 62)⟩,⟨(R u112 Z822 112),(R u42 Z1730 42),(R u121 Z3027 121),(R u112 Z822 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),Z2009,Z3512⟩,⟨(R Z349 u69 69),(R (R Z1310 u28 28) u58 58),(R u128 (R u112 Z2481 112) 128),Z3763⟩,⟨Z648,Z1538,(R u101 (R u85 Z2736 85) 101),(R Z4031 u60 60)⟩,⟨Z906,Z1801,Z3155,Z906⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3572⟩,⟨(R Z455 u75 75),Z1368,(R Z2588 u122 122),Z3810⟩,⟨Z719,Z1562,Z2806,Z4102⟩,⟨Z945,Z1853,Z3263,Z945⟩⟩,⟨⟨Z174,Z1191,(R u101 Z2322 101),Z3645⟩,⟨Z496,Z1434,Z2646,Z3866⟩,⟨Z783,Z1608,(R Z2885 u64 64),Z783⟩,⟨Z983,(R u101 Z1895 101),Z3327,Z983⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1044 21),(R u37 Z1970 37),Z3454⟩,⟨Z293,(R u57 Z1245 57),(R u112 Z2417 112),Z3715⟩,⟨Z605,Z1496,Z2687,Z3964⟩,⟨(R u85 (R u65 Z862 65) 85),Z1754,(R u128 Z3085 128),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),Z2030,Z3519⟩,⟨Z380,Z1325,(R Z2511 u33 33),Z3774⟩,⟨(R Z669 u69 69),Z1545,Z2753,(R Z4048 u62 62)⟩,⟨Z924,(R Z1817 u107 107),(R Z3209 u122 122),Z924⟩⟩,⟨⟨Z149,(R u85 Z1157 85),(R u43 (R u11 Z2188 11) 43),Z3578⟩,⟨Z471,Z1389,(R Z2593 u122 122),Z3827⟩,⟨Z723,Z1571,Z2815,(R Z4146 u62 62)⟩,⟨Z959,Z1867,(R u128 (R u112 Z3302 112) 128),Z959⟩⟩,⟨⟨Z178,Z1196,(R u42 Z2347 42),Z3653⟩,⟨(R Z507 u106 106),Z1438,Z2651,Z3881⟩,⟨Z794,(R Z1630 u64 64),(R u57 Z2927 57),Z794⟩,⟨(R Z1010 u28 28),(R u37 Z1906 37),Z3339,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),(R u101 Z1985 101),Z3488⟩,⟨(R Z322 u5 5),(R u121 Z1271 121),(R u112 Z2466 112),Z3721⟩,⟨(R Z613 u75 75),Z1511,Z2693,Z3988⟩,⟨Z883,Z1765,(R u57 Z3117 57),Z883⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u85 Z1111 85),(R u112 Z2046 112),Z3536⟩,⟨Z403,(R Z1337 u122 122),Z2548,Z3783⟩,⟨Z687,Z1550,(R Z2778 u62 62),(R Z4063 u62 62)⟩,⟨Z929,Z1825,Z3231,Z929⟩⟩,⟨⟨Z156,(R u85 Z1168 85),(R u112 Z2268 112),Z3615⟩,⟨(R u42 Z475 42),(R Z1393 u75 75),(R Z2616 u59 59),Z3831⟩,⟨(R Z771 u75 75),Z1586,Z2849,(R Z4157 u60 60)⟩,⟨Z968,(R u37 Z1873 37),(R u128 (R u112 Z3309 112) 128),Z968⟩⟩,⟨⟨Z183,Z1201,Z2365,Z3660⟩,⟨(R u43 (R u11 Z519 11) 43),Z1445,Z2659,Z3885⟩,⟨(R u112 Z807 112),(R u101 (R u65 Z1698 65) 101),(R u121 Z2937 121),(R u112 Z807 112)⟩,⟨(R Z1015 u28 28),(R u37 Z1911 37),Z3385,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1035,(R u101 Z1938 101),Z3428⟩,⟨Z190,Z1221,Z2382,Z3680⟩,⟨(R u43 (R u11 Z530 11) 43),(R u85 Z1475 85),Z2675,Z3925⟩,⟨(R u112 Z816 112),(R u42 Z1726 42),(R u121 Z2943 121),(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1080 21),(R u101 Z1997 101),Z3508⟩,⟨Z343,Z1293,(R u128 (R u112 Z2477 112) 128),Z3747⟩,⟨Z628,Z1533,(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨Z899,(R u43 Z1785 43),(R u121 Z3138 121),Z899⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u112 Z2055 112),Z3568⟩,⟨(R u65 Z441 65),(R u11 Z1355 11),(R Z2565 u58 58),Z3791⟩,⟨Z704,Z1558,Z2799,Z4078⟩,⟨Z941,(R Z1844 u44 44),(R Z3237 u59 59),Z941⟩⟩,⟨⟨Z162,Z1188,(R u37 Z2284 37),Z3620⟩,⟨Z486,Z1428,Z2643,Z3841⟩,⟨(R Z776 u75 75),Z1601,(R Z2880 u64 64),(R (R Z4165 u60 60) u62 62)⟩,⟨Z979,(R u101 Z1890 101),Z3322,Z979⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,Z1958,Z3436⟩,⟨Z287,Z1235,(R u43 Z2401 43),Z3710⟩,⟨Z565,(R u85 Z1488 85),Z2681,Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 Z1732 42),(R u121 Z3029 121),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1104 85),Z2011,Z3514⟩,⟨Z358,(R (R Z1311 u28 28) u58 58),(R u112 Z2483 112),Z3767⟩,⟨Z651,Z1539,(R u101 (R u85 Z2742 85) 101),(R Z4032 u62 62)⟩,⟨Z920,Z1810,(R u128 Z3186 128),Z920⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1145 21),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3574⟩,⟨Z459,Z1369,(R Z2589 u122 122),Z3816⟩,⟨Z720,Z1563,Z2811,(R Z4111 u60 60)⟩,⟨Z946,Z1858,(R u128 Z3291 128),Z946⟩⟩,⟨⟨Z175,Z1193,Z2325,Z3649⟩,⟨Z497,Z1435,Z2647,Z3868⟩,⟨Z785,(R Z1627 u28 28),(R u128 Z2887 128),Z785⟩,⟨Z985,(R u101 Z1898 101),Z3328,Z985⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),Z3469⟩,⟨(R Z296 u69 69),(R u57 Z1248 57),(R Z2434 u107 107),Z3716⟩,⟨Z606,Z1500,Z2688,(R Z3978 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,(R u128 Z3096 128),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R Z2033 u48 48),Z3521⟩,⟨Z386,Z1328,(R u121 Z2516 121),Z3775⟩,⟨(R Z670 u69 69),Z1546,Z2765,Z4049⟩,⟨Z925,Z1818,Z3211,Z925⟩⟩,⟨⟨Z151,(R u85 Z1159 85),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3579⟩,⟨(R u42 Z472 42),(R Z1390 u75 75),Z2594,Z3828⟩,⟨Z724,Z1580,Z2823,(R Z4151 u60 60)⟩,⟨Z960,Z1868,(R u128 (R u112 Z3304 112) 128),Z960⟩⟩,⟨⟨Z180,Z1197,(R (R Z2353 u48 48) u62 62),Z3654⟩,⟨(R Z509 u106 106),Z1439,Z2653,Z3882⟩,⟨(R Z799 u48 48),(R (R Z1631 u28 28) u64 64),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z799 u48 48)⟩,⟨(R Z1011 u28 28),(R u37 Z1907 37),Z3341,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3495⟩,⟨Z331,(R u121 Z1274 121),(R u128 (R u112 Z2467 112) 128),Z3722⟩,⟨(R Z614 u75 75),Z1512,Z2694,(R Z4011 u60 60)⟩,⟨Z894,(R u43 Z1770 43),(R u57 Z3118 57),Z894⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),(R u112 Z2048 112),Z3540⟩,⟨Z404,(R Z1338 u122 122),Z2551,Z3784⟩,⟨Z690,Z1553,Z2791,Z4066⟩,⟨Z930,Z1831,(R (R Z3232 u59 59) u64 64),Z930⟩⟩,⟨⟨Z157,(R u85 Z1169 85),Z2269,Z3616⟩,⟨(R u42 Z477 42),Z1421,(R Z2618 u59 59),Z3832⟩,⟨(R Z772 u75 75),Z1591,Z2851,(R Z4158 u62 62)⟩,⟨Z969,(R u37 Z1875 37),Z3317,Z969⟩⟩,⟨⟨Z184,Z1202,(R u112 Z2369 112),Z3661⟩,⟨(R u43 (R u11 Z521 11) 43),Z1446,Z2660,Z3886⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121),Z808⟩,⟨Z1016,(R u37 Z1913 37),Z3395,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1036,(R u101 Z1940 101),Z3432⟩,⟨Z262,Z1230,(R u43 Z2394 43),Z3696⟩,⟨(R u43 (R u11 Z531 11) 43),(R u85 Z1481 85),Z2676,Z3928⟩,⟨(R u112 Z818 112),(R u42 Z1727 42),(R u121 Z2944 121),(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R u101 Z1998 101),Z3509⟩,⟨Z344,Z1294,(R u128 (R u112 Z2478 112) 128),Z3749⟩,⟨Z645,Z1536,(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨Z901,(R Z1788 u33 33),(R u121 Z3144 121),Z901⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R u121 Z2109 121),Z3569⟩,⟨(R u65 Z449 65),(R u11 Z1358 11),(R Z2567 u58 58),Z3792⟩,⟨Z715,Z1560,Z2802,(R Z4098 u60 60)⟩,⟨Z943,Z1845,(R u128 Z3246 128),Z943⟩⟩,⟨⟨Z163,Z1189,(R u101 Z2313 101),Z3632⟩,⟨Z488,Z1429,Z2644,Z3854⟩,⟨Z777,Z1603,(R Z2881 u64 64),(R Z4166 u60 60)⟩,⟨Z980,(R u101 Z1891 101),Z3325,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,(R u37 Z1959 37),Z3437⟩,⟨Z288,(R u57 Z1239 57),Z2402,Z3712⟩,⟨(R u11 Z570 11),(R u85 Z1490 85),Z2682,(R Z3958 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1735 u33 33),(R u121 Z3038 121),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1105 85),Z2017,Z3515⟩,⟨Z377,(R (R Z1312 u28 28) u58 58),Z2488,Z3769⟩,⟨Z654,Z1543,(R u101 (R u85 Z2745 85) 101),Z4035⟩,⟨Z922,(R Z1812 u107 107),(R u128 Z3198 128),Z922⟩⟩,⟨⟨(R Z139 u75 75),Z1154,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3575⟩,⟨(R u42 Z466 42),Z1372,(R Z2591 u122 122),Z3817⟩,⟨Z721,Z1566,Z2813,(R Z4112 u62 62)⟩,⟨Z954,Z1865,(R u128 (R u112 Z3293 112) 128),Z954⟩⟩,⟨⟨Z176,Z1194,Z2329,Z3651⟩,⟨Z499,Z1436,Z2648,Z3875⟩,⟨Z789,(R (R Z1628 u28 28) u64 64),(R u57 Z2923 57),Z789⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),Z3331,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),(R u37 Z1972 37),Z3471⟩,⟨(R Z298 u69 69),(R u121 Z1265 121),(R u112 Z2462 112),Z3718⟩,⟨Z607,Z1501,Z2689,(R Z3979 u62 62)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1760 u106 106),(R Z3102 u122 122),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R u112 Z2042 112),Z3524⟩,⟨Z400,Z1331,Z2537,Z3776⟩,⟨Z671,Z1547,Z2766,Z4058⟩,⟨Z927,Z1819,Z3225,Z927⟩⟩,⟨⟨Z152,(R u85 Z1166 85),(R u112 Z2266 112),Z3591⟩,⟨Z473,(R Z1391 u75 75),Z2606,Z3829⟩,⟨Z765,Z1584,Z2837,(R Z4152 u62 62)⟩,⟨Z962,Z1869,(R u128 (R u112 Z3306 112) 128),Z962⟩⟩,⟨⟨Z181,Z1199,(R u112 Z2358 112),Z3656⟩,⟨(R Z510 u106 106),Z1440,Z2654,Z3883⟩,⟨Z804,(R (R Z1632 u28 28) u64 64),(R u121 Z2935 121),Z804⟩,⟨(R Z1013 u28 28),(R u37 Z1908 37),Z3351,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1076,(R u101 Z1988 101),Z3500⟩,⟨Z333,(R u121 Z1277 121),(R u128 (R u112 Z2469 112) 128),Z3724⟩,⟨(R Z615 u75 75),Z1514,Z2698,(R Z4012 u60 60)⟩,⟨Z896,(R u43 Z1773 43),(R u57 Z3124 57),Z896⟩⟩,⟨⟨(R u1 Z92 1),Z1128,Z2050,Z3543⟩,⟨Z405,(R Z1339 u122 122),Z2557,Z3786⟩,⟨Z691,Z1554,Z2792,Z4074⟩,⟨Z932,(R Z1839 u44 44),(R (R Z3233 u59 59) u64 64),Z932⟩⟩,⟨⟨Z158,(R u85 Z1170 85),(R (R Z2273 u106 106) u107 107),Z3617⟩,⟨(R u42 Z478 42),Z1422,(R Z2619 u59 59),Z3833⟩,⟨(R Z773 u75 75),Z1592,Z2856,(R Z4159 u62 62)⟩,⟨Z970,(R u37 Z1879 37),Z3318,Z970⟩⟩,⟨⟨Z185,Z1214,(R u112 Z2370 112),Z3665⟩,⟨(R u43 (R u11 Z522 11) 43),(R u21 Z1449 21),Z2663,(R Z3915 u60 60)⟩,⟨(R u112 Z810 112),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),(R u112 Z810 112)⟩,⟨Z1022,(R u101 Z1932 101),Z3399,Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
