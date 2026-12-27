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
private def s1652298 : Store4 := (node (node (node (node (node (lf 141839281733636) (lf 12684992653) (lf 62127843434569) (lf 3244337)) (node (lf 113810124972175) (lf 4094074931) (lf 495453140528414790) (lf 125354526933016)) (node (lf 2214846491) (lf 35738221977629) (lf 139104127590605) (lf 109962437656616)) (node (lf 56628540203047) (lf 918844288368394372) (lf 16980484285) (lf 131956831289446))) (node (node (lf 11074117765) (lf 16040468655) (lf 778311) (lf 3162443)) (node (lf 7674638247921714299016) (lf 105015777091751) (lf 66527500755017) (lf 125354795368476)) (node (lf 88521357631641) (lf 9298023808194401697964) (lf 140203773452495) (lf 15772057652)) (node (lf 1384489) (lf 44535120453641) (lf 2089201) (lf 139654620758136))) (node (node (lf 40134926016521) (lf 62126769446957) (lf 6376087583) (lf 3178861)) (node (lf 450585) (lf 106115288703145) (lf 128108608659625) (lf 131951999451166)) (node (lf 319523) (lf 96114251527134608856891438) (lf 8892402629997261095088) (lf 13087801408)) (node (lf 8560118009301034123428) (lf 876623) (lf 3326211) (lf 8560118009301034123428))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 59930162520101) (lf 105562780467216)) (node (lf 1270064576834273307) (lf 4228341811) (lf 909419) (lf 15435874339)) (node (lf 88255274414894044026257412) (lf 1581121) (lf 17114783975) (lf 125357748158536)) (node (lf 1925295) (lf 13758931085) (lf 3211553) (lf 1925295)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 12396576851988690042896) (lf 3178813)) (node (lf 927837190414786694) (lf 103916265447589) (lf 9076870068535266394310) (lf 131951596797976)) (node (lf 4228112399) (lf 11658630518499183001628) (lf 1957999) (lf 15771959336)) (node (lf 100617059377319) (lf 6912811079) (lf 69826438225983) (lf 16107044971))) (node (node (lf 73735) (lf 12819226767) (lf 16711884953) (lf 3342667)) (node (lf 12013756563) (lf 1107986675685277862) (lf 62129454227497) (lf 136349911810076)) (node (lf 88521357598865) (lf 35738356244511) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 26940786647049) (lf 57179973951496) (lf 2072769) (lf 26940786647049))) (node (node (lf 79791760605869319544422404) (lf 62126769446929) (lf 12913288357382577569822) (lf 3285391)) (node (lf 1252030385236410374) (lf 136901614280857) (lf 136904835915945) (lf 11274616867)) (node (lf 1368227) (lf 106115691372719) (lf 8188084274) (lf 12885778496)) (node (lf 8560118009301034107016) (lf 1925325) (lf 3244301) (lf 8560118009301034107016))) (node (node (lf 95118293082253) (lf 1466419) (lf 59380608049188) (lf 136349106503696)) (node (lf 102814874558611) (lf 12819341499) (lf 1958123) (lf 16107044899)) (node (lf 125906229469349) (lf 292768064666468384) (lf 1121531562716496056) (lf 131954818023496)) (node (lf 3288703013) (lf 6376005711) (lf 3309861) (lf 3288703013)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 14027432137) (lf 3326269)) (node (lf 18143082815497) (lf 103366241173668) (lf 9076870068535266164902) (lf 86871887822876)) (node (lf 999903581619609742) (lf 139100906021021) (lf 69826438291535) (lf 139649252048936)) (node (lf 127005875314855) (lf 12027736546106405347334) (lf 69826371108926) (lf 2064491))) (node (node (lf 581639) (lf 35737416622121) (lf 745499) (lf 3342685)) (node (lf 204805) (lf 101717107974313) (lf 66528037642313) (lf 92369580261406)) (node (lf 88521223381137) (lf 35738356146207) (lf 62129722499121) (lf 125356540198966)) (node (lf 468400752277356552) (lf 128107668906181) (lf 3162371) (lf 468400752277356552))) (node (node (lf 110511187370119) (lf 132503030849705) (lf 1827033) (lf 3219847)) (node (lf 101165808427144) (lf 136901614182553) (lf 136904835899593) (lf 12214255651)) (node (lf 29140078370853) (lf 105015911309471) (lf 2023603) (lf 16913006656)) (node (lf 483375) (lf 1925339) (lf 3211543) (lf 483375))) (node (node (lf 918828891648401540) (lf 12282405043) (lf 1044961022799544484) (lf 10200834072)) (node (lf 4093911069) (lf 16845889723) (lf 62129722662989) (lf 2064419)) (node (lf 6641602578041397330052) (lf 1614019) (lf 8255135803) (lf 126459138850916)) (node (lf 4094009357) (lf 7449862223) (lf 3260711) (lf 4094009357)))) (node (node (node (lf 303109) (lf 7449600047) (lf 132505178546321) (lf 3350935)) (node (lf 2951695233922430500872) (lf 3691405351) (lf 57731273498697) (lf 98966515908636)) (node (lf 35736342732817) (lf 103915996946589) (lf 110621361574202983892762670) (lf 109963242962996)) (node (lf 127005875298439) (lf 127007486173319) (lf 17114833137) (lf 136355548954736))) (node (node (lf 13356032135) (lf 35737416605737) (lf 630813) (lf 3228003)) (node (lf 434181) (lf 106115288719513) (lf 108807456308923179341512744) (lf 109961766567966)) (node (lf 10805780625) (lf 69823216705567) (lf 508966138500743216) (lf 131953610063926)) (node (lf 128104984289447) (lf 647245) (lf 3252619) (lf 128104984289447))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 6913040483) (lf 9663963152)) (node (lf 972878685320454280) (lf 4228358203) (lf 9150666052579047833768) (lf 13422362659)) (node (lf 55528088969221) (lf 140200551833759) (lf 1859763) (lf 16107724912)) (node (lf 1433773) (lf 7315529805) (lf 3244315) (lf 1433773))) (node (node (lf 9961593105864873598982) (lf 12282388627) (lf 61029808365639) (lf 100065759117336)) (node (lf 87971467575436) (lf 1548349) (lf 13429720636300764741676) (lf 98967321215016)) (node (lf 30239724216359) (lf 125907840344261) (lf 17114816699) (lf 16913301604)) (node (lf 11879686285) (lf 13893165199) (lf 3244331) (lf 11879686285))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 62127843418185) (lf 3195187)) (node (lf 96217938911367) (lf 3557187621) (lf 495453140528414758) (lf 126454038577176)) (node (lf 2214846479) (lf 35738221912093) (lf 139104127590573) (lf 125355600674856)) (node (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 139105000063164) (lf 136354877866086))) (node (node (lf 13221601413) (lf 12819226791) (lf 770118) (lf 3195211)) (node (lf 7674638256168252850316) (lf 855785096552530086) (lf 66527500754985) (lf 126454307012636)) (node (lf 88521357631633) (lf 9298023808194401632412) (lf 140203773452463) (lf 131953475846196)) (node (lf 26940786663461) (lf 57179973951558) (lf 2089153) (lf 17047715966))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 8523604047) (lf 3342701)) (node (lf 253959) (lf 106115288703129) (lf 132506789404873) (lf 136350046027806)) (node (lf 417827) (lf 96114251522628260181950494) (lf 1007715) (lf 109964048269376)) (node (lf 8560081976655523119240) (lf 876635) (lf 3350935) (lf 8560081976655523119240))) (node (node (lf 110512261243017) (lf 7084346957107568115856) (lf 59380608049250) (lf 109960827043856)) (node (lf 87421711769747) (lf 8254906427) (lf 876643) (lf 15436374118)) (node (lf 99517413531813) (lf 292768064666468384) (lf 17114783927) (lf 126457259802696)) (node (lf 1925307) (lf 15906480269) (lf 3244321) (lf 1925307)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 12396716465226540220432) (lf 3244349)) (node (lf 9346855575561) (lf 846777897163571364) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 3468267126628559306766) (lf 106115557187765) (lf 69826572574823) (lf 131952670539816)) (node (lf 96218610196615) (lf 4899528711) (lf 69827176546398) (lf 16108052592))) (node (node (lf 2617319431) (lf 16040583343) (lf 136354006106264) (lf 3293521)) (node (lf 14161240211) (lf 1107989974287311014) (lf 66527500738633) (lf 16912711708)) (node (lf 106113677910169) (lf 69823350956091) (lf 1974385) (lf 105565330604086)) (node (lf 468400752277372964) (lf 114912455614661) (lf 2040049) (lf 468400752277372964))) (node (node (lf 84122371432583) (lf 91882494649641645491191824) (lf 14967070879) (lf 3342703)) (node (lf 1253401) (lf 106115288604825) (lf 128108608430249) (lf 11275624488)) (node (lf 1466531) (lf 106115691372703) (lf 2056439) (lf 15772155968)) (node (lf 385069) (lf 1695939) (lf 3211535) (lf 385069))) (node (node (lf 112710479126669) (lf 3691421747) (lf 130307497435301) (lf 16912613392)) (node (lf 1286173) (lf 12685107355) (lf 1925347) (lf 16107462768)) (node (lf 125905424130181) (lf 35738289045536) (lf 2056315) (lf 136352864600136)) (node (lf 4094042157) (lf 6375989319) (lf 3326245) (lf 4094042157)))) (node (node (node (lf 873787397950718084) (lf 3154436111) (lf 114912724066449) (lf 3162431)) (node (lf 26940249612297) (lf 103366442524836) (lf 9076870067985174806694) (lf 10469269532)) (node (lf 1318945) (lf 106115557138605) (lf 69826438291503) (lf 100067638165556)) (node (lf 127004935774343) (lf 127007486189767) (lf 572024230268092478) (lf 2064619))) (node (node (lf 11208302727) (lf 26941189333009) (lf 8255168603) (lf 3211615)) (node (lf 434201) (lf 101717107974297) (lf 66528037642281) (lf 98966650126366)) (node (lf 106113677893785) (lf 69823350956079) (lf 508967238281003088) (lf 126456051843126)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 3187075) (lf 97318121824421))) (node (node (lf 110512261111943) (lf 106114751783057) (lf 1777873) (lf 3309947)) (node (lf 118757994471560) (lf 9150449853405433594024) (lf 128108474212521) (lf 12215148598)) (node (lf 55528357437477) (lf 140200551866551) (lf 2056419) (lf 139650862661696)) (node (lf 876591) (lf 1053962173398220994) (lf 3277079) (lf 876591))) (node (node (lf 918828892453707908) (lf 12550840499) (lf 1062975421309026468) (lf 10939990040)) (node (lf 270365) (lf 12550824091) (lf 62129722662957) (lf 2064547)) (node (lf 8412490009117514285188) (lf 1630403) (lf 13946306040904549089338) (lf 15772450916)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 3309863) (lf 7315365933)))) (node (node (node (lf 9463472261) (lf 4058562945784431820814) (lf 16174948497) (lf 3211591)) (node (lf 2951695242168969052172) (lf 4228309031) (lf 66528037642343) (lf 100066027552796)) (node (lf 10625473221738958618640) (lf 139100905971885) (lf 140203907735783) (lf 125356405981236)) (node (lf 6715398561535624495238) (lf 927851487757353094) (lf 2089213) (lf 16913399920))) (node (node (lf 891803995215036551) (lf 26941055115281) (lf 191321063653404) (lf 3309923)) (node (lf 1243022086335823876) (lf 101717107875993) (lf 132506789404901) (lf 125354929586206)) (node (lf 12953329817) (lf 69823216672815) (lf 16175194349) (lf 136351656640566)) (node (lf 97318121808009) (lf 745549) (lf 3260675) (lf 97318121808009))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 13060772241828668530722) (lf 92368640737296)) (node (lf 972878685320454280) (lf 4094124083) (lf 9150666052578913616040) (lf 13423108168)) (node (lf 55528894341157) (lf 140200551768223) (lf 1126035161941164210) (lf 16644595832)) (node (lf 1532077) (lf 893005) (lf 3277083) (lf 1532077))) (node (node (lf 87420906365063) (lf 12550824083) (lf 61029808365607) (lf 105563317338136)) (node (lf 103364831715482) (lf 35738222026805) (lf 139104396091621) (lf 100066832859176)) (node (lf 56628003282983) (lf 125907571875973) (lf 16846119099) (lf 139653278580836)) (node (lf 12684992677) (lf 16040714383) (lf 3260715) (lf 12684992677))))) (node (node (node (node (lf 1204357) (lf 15906218125) (lf 62127843385361) (lf 3277107)) (node (lf 113810124955783) (lf 4094074917) (lf 468430992672604198) (lf 10201423896)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 8855504637150434525356) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 2089087) (lf 16913317990))) (node (node (lf 13221798021) (lf 11745419407) (lf 16711885001) (lf 3244363)) (node (lf 7674638256168252850312) (lf 9076653869361651925158) (lf 66528037642341) (lf 15771861020)) (node (lf 106113677910173) (lf 1564735) (lf 131407143362735) (lf 136351522422836)) (node (lf 22542605918217) (lf 57179504164872) (lf 2072825) (lf 22542605918217))) (node (node (lf 79790579942186610048679940) (lf 62126769446953) (lf 6375989279) (lf 3244399)) (node (lf 450591) (lf 101716973658265) (lf 132506789404841) (lf 16912728094)) (node (lf 811043) (lf 106115691405495) (lf 1007667) (lf 125357211287616)) (node (lf 8560118005452542083208) (lf 1486246157188972620) (lf 3178761) (lf 8560118005452542083208))) (node (node (lf 9887797121271134789636) (lf 8855301943827497320616) (lf 486445941139456036) (lf 15771762704)) (node (lf 102815008792731) (lf 8254873627) (lf 1007723) (lf 1925155)) (node (lf 125905692598437) (lf 35738289143856) (lf 16577781943) (lf 13422649416)) (node (lf 1053944579064430754) (lf 1062963875027648652) (lf 3277089) (lf 1053944579064430754)))) (node (node (node (lf 1597575) (lf 3288719375) (lf 14027448521) (lf 3277117)) (node (lf 26939175854089) (lf 103366442524850) (lf 8781695141208057757862) (lf 16912678936)) (node (lf 999887088878043278) (lf 103916399665309) (lf 69826572574799) (lf 136350717116456)) (node (lf 127005338443943) (lf 6912860231) (lf 69827176546366) (lf 16643981419))) (node (node (lf 4764803079) (lf 16040452239) (lf 778331) (lf 3342673)) (node (lf 115460667555987) (lf 1107989974220161190) (lf 66527500738601) (lf 139648446742556)) (node (lf 10805829785) (lf 35738356211759) (lf 62129856946257) (lf 13087719478)) (node (lf 468396903785332744) (lf 110514274869385) (lf 2040001) (lf 468396903785332744))) (node (node (lf 110510650499207) (lf 106114751783081) (lf 14966972575) (lf 3252619)) (node (lf 270361) (lf 136902151184553) (lf 132506789388489) (lf 12080021539)) (node (lf 1859747) (lf 140200686117047) (lf 2023651) (lf 131954281152576)) (node (lf 483373) (lf 1794255) (lf 3244303) (lf 483373))) (node (node (lf 95118293049477) (lf 3959857203) (lf 1062977070778040516) (lf 85772107743256)) (node (lf 4093878299) (lf 16845873339) (lf 2056427) (lf 16643981347)) (node (lf 125906229502117) (lf 35738154827808) (lf 8523833435) (lf 16913072200)) (node (lf 7315267629) (lf 7449731143) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 16174948553) (lf 3211583)) (node (lf 44532435656713) (lf 1499191) (lf 1908841) (lf 10940022812)) (node (lf 35736342749213) (lf 106115557138589) (lf 110620845065368920025317422) (lf 105565196386356)) (node (lf 100617059360903) (lf 113812943986823) (lf 17114718399) (lf 17046683755))) (node (node (lf 13355786375) (lf 35737416622097) (lf 14698569883) (lf 3318163)) (node (lf 237573) (lf 136901614297269) (lf 62129453998121) (lf 100066161770526)) (node (lf 10805813401) (lf 69823350956063) (lf 508967238281003056) (lf 12214689846)) (node (lf 128104447402149) (lf 8560226109437932765320) (lf 3195139) (lf 128104447402149))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 122060287901856) (lf 3342715)) (node (lf 118759605141657) (lf 9150449853405433495704) (lf 132506789159081) (lf 12885426211)) (node (lf 29139809902597) (lf 105015642808479) (lf 2056403) (lf 13423370312)) (node (lf 876603) (lf 1679437) (lf 3293463) (lf 876603))) (node (node (lf 25840603766799) (lf 12148170899) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 237581) (lf 16845856923) (lf 13429734148749317144652) (lf 17046683683)) (node (lf 8412526040113556504708) (lf 1728707) (lf 17114833147) (lf 131956697071716)) (node (lf 3984766962290204639244) (lf 16040730831) (lf 3326247) (lf 3984766962290204639244)))) (node (node (node (lf 11074084997) (lf 11879702695) (lf 14698569875) (lf 3293511)) (node (lf 2951695242168969035784) (lf 34088551858214) (lf 62129454243913) (lf 105563585773596)) (node (lf 10625612834976808796184) (lf 139100905971869) (lf 132507192058063) (lf 126455917625396)) (node (lf 8486285992611741450374) (lf 1035941177349128326) (lf 17114833089) (lf 139654083887216))) (node (node (lf 1122313) (lf 62125695672361) (lf 1826911) (lf 3342691)) (node (lf 253977) (lf 136901614297257) (lf 136904835916005) (lf 10604077086)) (node (lf 1335331) (lf 69823216607263) (lf 132507192107185) (lf 16912924726)) (node (lf 128105521225897) (lf 876621) (lf 3293443) (lf 128105521225897))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 15504023779) (lf 98965710602256)) (node (lf 50031738740763) (lf 4094124059) (lf 1925227) (lf 15301640227)) (node (lf 88253503491431971867082756) (lf 9371810785588751548590) (lf 16712130791) (lf 2064579)) (node (lf 1925293) (lf 630797) (lf 3293467) (lf 1925293))) (node (node (lf 96216999387271) (lf 6863008549520194945170) (lf 56631493189671) (lf 13087473688)) (node (lf 103364831715468) (lf 35738222026781) (lf 132507057823949) (lf 105564391079976)) (node (lf 56628540153895) (lf 125907840311429) (lf 9372081034554964132026) (lf 15435915366)) (node (lf 11611185293) (lf 8781650092566125265038) (lf 3309867) (lf 11611185293))))) (node (node (node (node (lf 1597573) (lf 1433647) (lf 12396716465226540220488) (lf 3309875)) (node (lf 113811198828687) (lf 32988906012708) (lf 495453140528185382) (lf 15771828248)) (node (lf 2080595983) (lf 11658617006051033448476) (lf 9298240007368015970476) (lf 11275165736)) (node (lf 88859811120685952352403462) (lf 5302198343) (lf 69827243663455) (lf 139653412798566))) (node (node (lf 1105927) (lf 16040452263) (lf 14564270233) (lf 3293515)) (node (lf 7674638256168252833928) (lf 1107989974287311026) (lf 62129454227529) (lf 131951865233436)) (node (lf 10805829789) (lf 35738356244535) (lf 8855513644349823500462) (lf 16912908340)) (node (lf 26940786663433) (lf 468418346611163144) (lf 2072817) (lf 26940786663433))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 8523603999) (lf 3260783)) (node (lf 450567) (lf 136901614280873) (lf 136904835915977) (lf 139648580960286)) (node (lf 1351843) (lf 106115691405471) (lf 811059) (lf 126456722931776)) (node (lf 8560118009301034123400) (lf 1794253) (lf 3211529) (lf 8560118009301034123400))) (node (node (lf 86321394720901) (lf 8855301943827497320592) (lf 57181383442468) (lf 131951059927056)) (node (lf 120407194837147) (lf 4501284810151336230938) (lf 1941739) (lf 1925283)) (node (lf 99517145063557) (lf 35738289143840) (lf 2039929) (lf 15772221512)) (node (lf 1417261) (lf 5436465223) (lf 3178789) (lf 1417261)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 14027448465) (lf 3309885)) (node (lf 44531361898505) (lf 101167217918116) (lf 9076843046387410583718) (lf 139648178307096)) (node (lf 999903581619609754) (lf 139100906021045) (lf 69826572574767) (lf 16912810024)) (node (lf 100616656707719) (lf 6912794631) (lf 69827176415294) (lf 16644923512))) (node (node (lf 319495) (lf 1450033) (lf 1007707) (lf 3178845)) (node (lf 237593) (lf 106115288719541) (lf 57731139051561) (lf 10603487262)) (node (lf 12953329823) (lf 69823350956087) (lf 62129856716849) (lf 109963377180726)) (node (lf 468400752277372936) (lf 119310502125705) (lf 1974465) (lf 468400752277372936))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 17114587295) (lf 3187075)) (node (lf 204809) (lf 136902151184537) (lf 132506789388457) (lf 12080930868)) (node (lf 1351717) (lf 106115691307167) (lf 2023635) (lf 136352327729216)) (node (lf 876589) (lf 1925327) (lf 3178773) (lf 876589))) (node (node (lf 112711552966797) (lf 11289668611578937106466) (lf 1062977070778040484) (lf 86871619387416)) (node (lf 237595) (lf 12819325083) (lf 1941613) (lf 16644333688)) (node (lf 125906229436549) (lf 7121298999747529801888) (lf 8523833403) (lf 139651399532616)) (node (lf 4094009381) (lf 5302181903) (lf 3227943) (lf 4094009381)))) (node (node (node (lf 73733) (lf 4228243471) (lf 14027399313) (lf 3244351)) (node (lf 2951623176328392572936) (lf 4228309043) (lf 66527500755045) (lf 92369446043676)) (node (lf 35736342749201) (lf 139101174472885) (lf 110621361578709332567638062) (lf 13087703092)) (node (lf 127005875364007) (lf 127007083520135) (lf 9408965512754617893054) (lf 17047576702))) (node (node (lf 11208351879) (lf 62126769446959) (lf 745501) (lf 3342687)) (node (lf 434205) (lf 106115288719529) (lf 66527500509225) (lf 105563719991326)) (node (lf 12953329821) (lf 69823216705591) (lf 508967238012370992) (lf 15772074038)) (node (lf 97318121824393) (lf 8560262142083443769480) (lf 3227907) (lf 97318121824393))) (node (node (lf 110510650499205) (lf 97318390276241) (lf 1859683) (lf 85771570872336)) (node (lf 118759605084296) (lf 9150449853405299277976) (lf 136904835670185) (lf 12886237248)) (node (lf 55528894308389) (lf 140200551833775) (lf 2056371) (lf 1925315)) (node (lf 10994736881380318609442) (lf 663629) (lf 3326231) (lf 10994736881380318609442))) (node (node (lf 9961593105863934074886) (lf 12550856883) (lf 1892455) (lf 98966247473176)) (node (lf 499741) (lf 9224227824150620029082) (lf 13429734148749316948012) (lf 17046986878)) (node (lf 1368103) (lf 1859779) (lf 16980598971) (lf 136354743648356)) (node (lf 11879686309) (lf 16040714439) (lf 3195179) (lf 11879686309)))) (node (node (node (lf 13221568645) (lf 12819243183) (lf 119860928987282) (lf 3342663)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 62129454243881) (lf 109961632350236)) (node (lf 10625612834976674545680) (lf 139100905906333) (lf 132507192058031) (lf 12080472116)) (node (lf 8486322024707295297670) (lf 1646665) (lf 2089209) (lf 16913465464))) (node (node (lf 40134925950983) (lf 35737416605713) (lf 8523604059) (lf 3342697)) (node (lf 204807) (lf 136901614297241) (lf 128108608659657) (lf 15771877406)) (node (lf 303139) (lf 96111964126363120197550110) (lf 16175145137) (lf 139650191573046)) (node (lf 6789194545579406164104) (lf 745551) (lf 3318163) (lf 6789194545579406164104))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 1876069) (lf 100065222246416)) (node (lf 1270064574955225115) (lf 8254890043) (lf 893035) (lf 15302156388)) (node (lf 88255274378863047984037892) (lf 9371810785588751483038) (lf 16712130743) (lf 17047249022)) (node (lf 1532079) (lf 15906480325) (lf 3178785) (lf 1532079))) (node (node (lf 96217938927759) (lf 1482805) (lf 61029808136231) (lf 109961363914776)) (node (lf 1302559) (lf 35738221977645) (lf 132507057823917) (lf 13087604776)) (node (lf 56627600613383) (lf 1026932878649893058) (lf 16980599021) (lf 15772467302)) (node (lf 15906218149) (lf 1712209) (lf 3326251) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce22b9c4e50ae5 0xaaa399c7330936 0xa9a151c2a30aa2 0x59c14942ab84e2) (w 0x1e9e1f080708f4b 0x75c19d81790539 0x16e42f385f902be 0x42d885b70b66)) (q (w 0x22611680888f53 0x1eae2a885590915 0x17c23d6c50b0b19 0xb4437e45f18c92) (w 0x16b43a847af8e9e 0x4bc36247b18b4a 0x4b406c47b38ea2 0xb1416186fc8f6b))) (q (q (w 0xd1c1a781e48f6f 0xd3e22c8480868f 0x1ee621484270ed5 0x1ee434584250cfd) (w 0x1c942d287268f77 0xb3e16787ae8f7b 0x1ebc16782cb0e19 0xb14164870c859f)) (q (w 0x158c1ac82a68f5f 0x1bf415d872a8f7f 0xae416586fa8f83 0xb3434547c18f82) (w 0xb3616786750cf6 0x1edc33a82c10cf5 0x1f0e2138742859f 0x1c923e2c4270edd)))) (q (q (q (w 0x1f1e3d786f905a2 0x58c0b4877303c9 0xcbc2c747c9828e 0x1f362e880c88f97) (w 0x7923e7c5510519 0x84c14e425584aa 0x48408647d1842e 0x1f561f185828fa7)) (q (w 0x1be22dfc5bf0ba9 0x17563db87150596 0xf142fe86350c4d 0xfbc21147b783ae) (w 0x75c2e185fe8faf 0x1f662b182a68bff 0x119a3edc18f0545 0xaec38947dd8a8e))) (q (q (w 0xacc37d47df8df2 0x1a6a3efc7df058a 0x175a3f0c6970576 0x7dc0f245d78b86) (w 0x1bbc3ad80128fc7 0x1c1c15d87348eb7 0xaec168873a8fcb 0x1a2425286808fcf)) (q (w 0x1fae18e828c8fd3 0x7923f6c1890545 0x5240e2435386a6 0x158c15447ef828e) (w 0x17f62fe81d68fe3 0x34a3f5c2710fd5 0xcbc14e47f380be 0x1fde32685b68feb))))) (q (q (q (q (w 0x141a3fcc0010bf2 0x7fe236847103fe 0xc6e187831b03c9 0xf1400087f70c49) (w 0x1fee138828e8fef 0x11ba3fec50108d9 0x9ac14e47ff8a02 0xc4418f81e49003)) (q (w 0x200e0ab84668623 0x44408682ef06b9 0xbbe2e185c0821b 0x7921aec2750159) (w 0xa3c146835103f6 0x156a2e0c2710556 0x55c0d545c384ee 0x9dc0f248058952))) (q (q (w 0x20261978800900f 0x1a622bcc57903c9 0x16dc000480b815e 0x12bc1d245b78b72) (w 0x2036072810e8b73 0xa9a2dcc0430b71 0x203e0a48197100e 0x792408c2710515)) (q (w 0x1fe40eb4813831a 0x205615a87fa8ff3 0xa722fcc5f903ad 0x18941e248178a8e) (w 0x206618581e48c4b 0xc3618c830d03c9 0x201240dc5570521 0x2bc353481d848a)))) (q (q (q (w 0x20860fd828c903f 0x9f2405c0b31015 0x9a414840a98152 0x208e15a881084fb) (w 0x11ba412c2b50555 0x15142c748278a06 0x16cc2d880009053 0x15e627685788b63)) (q (w 0x29a2d9c0e301f5 0x1bf212bc06904ae 0x156a415c72b0322 0x34217ac2f505e6) (w 0xbac190482d807a 0x36e03180da85d7 0xc8a189c3131031 0xcd42c7432183f6))) (q (q (w 0x2bc34d4819888e 0x20c60b68346905f 0x792419c50b0b15 0x1e4c18948358a46) (w 0x13442b44313862e 0xe415444d1884a 0x20e61fb8528906f 0x36241dc45d0915)) (q (w 0x150c240483d8066 0x21061d08536907f 0x210e3d184470d89 0xa3c14682e90641) (w 0x21160cb82a48643 0x1222423c0e505ed 0x39407d48498a12 0x87e10f87e29097)))))) (q (q (q (q (q (w 0xa2a3f1c035091d 0x1584247484d8ab2 0x214620283a8909f 0x1ca429c559051d) (w 0xbbc000407387c6 0x215602083a885df 0x215e25984ad0ee9 0x1b0242cc4170149)) (q (w 0x44242dc739018a 0x1ec052485d80fe 0xd7e174835e90bf 0xa3a1a9c35706a5) (w 0x88c154486182de 0x14da111c2710556 0x120a431c4050a16 0x1594155486588b2))) (q (q (w 0xaac111835e90cf 0x2086410828e86bf 0xa8a434c33506d1 0x16440bb886b864a) (w 0x21be2d3879e90db 0x21c612282430ccd 0x442176c2ed0ab5 0x21ce1aa82a3044a)) (q (w 0x121243ac3530555 0x21e61c4887788b2 0xa3411185c106bd 0x158c43a435f84e2) (w 0xd342b182aa90eb 0x21f61c483a490f7 0x21fe33582470f35 0x220620a84c3076d)))) (q (q (q (w 0x11b2441c50b090d 0x2122442c4fd06f2 0xe242114849870a 0x22261a582a2910f) (w 0x1da2440c3971101 0x1efa445c4b70966 0x31439e488d84e2 0x7f40b9488f8d8a)) (q (w 0xfec04448918042 0x1e9e01187a68113 0x15f2448c1471121 0xdcc1ce457d89da) (w 0x149e2748526873b 0xdfa1cdc3730735 0xdd420f437f86e2 0xe0e1b8838286eb))) (q (q (w 0x66a1c0c3710701 0x5240cf419b8292 0x6760a4819c833f 0x141220fc4e90a51) (w 0x139c283450589ce 0x5ce0a381728a0f 0x5d20b8c14702e1 0x157c4124175828e)) (q (w 0x2a617980a88a53 0x2232179c2af10f5 0x51c10f48258566 0x20e62748838843f) (w 0x13e227ac4df09e9 0x137c27b44f989be 0x60e0a0818289ef 0x6120c3c141030d))))) (q (q (q (q (w 0x50c13741858282 0x57609f815c84df 0x146228bc4e10a2d 0x138428a451989c2) (w 0x116e271845a8a2b 0x5820afc13f02bd 0x126443c4161827e 0x203e2b2880e8933)) (q (w 0x17023ebc4430fad 0x127443145c18446 0x1ea609f87a890c7 0x22dec5bd0001) (w 0x16ec00045b58b6a 0x16ee2fb81d68003 0x9ba0ebc5fb03ad 0x180c13745f78c0a))) (q (q (w 0x9be303826e8bf7 0xf12301c6210789 0x189c1e246058c46 0xf1631483c48c0f) (w 0x116a310c63908b5 0x18ec22d46238c7a 0x189e32a857288b7 0x184a2b9c6530ae5)) (q (w 0x193c30146138c9e 0x16d632885b48c07 0x17ea2ddc6510b75 0x194430245fb8ca2) (w 0x17be32685ee8c0b 0x191a310c64d0c41 0x192400046298c92 0x75e32481d68003)))) (q (q (q (w 0x18722eec6350bb9 0x18d4315461d8c6a 0x16f631a85bc8c57 0x17aa303c6350c0d) (w 0x18642fa45eb8c32 0x184630c86108beb 0x4a30cc7570025 0xdc400943cb8796)) (q (w 0xdce1b9801286e3 0x4a1bbc3770025 0x1d5400946358dfe 0x18ee3a080128c73) (w 0x4a31ec75d0025 0x1d6400946478ebe 0x193639680128c93 0x4a327c67d0025))) (q (q (w 0x441e940138e2e 0x1e00383d28023 0x1862006c00d07a5 0x52c05443d38dce) (w 0xdde0a683768153 0x116a30cc1450c45 0x514310445b828a 0x188e36586348c43)) (q (w 0x18ea31ac6db0c71 0x1bcc31e46398dae 0x18f637b86468c77 0x1932323c6eb0c91) (w 0x19cc32746498da6 0x4e36780128c9b 0x11a2327c80f0545 0x1f74143465182ae))))))) (q (q (q (q (q (q (w 0xcd41b5465382ae 0x19f602888808cab 0x5ca37fc3010d55 0x5ce1478821003a) (w 0x1c00680110eb5 0x159424747178f1e 0xc8a3a0c1910e5b 0xa3c237827309fe)) (q (w 0x133c0b488530526 0x142c43688648647 0x1d5e1a987d88eab 0xeda3acc33506cd) (w 0x1d623aec41509aa 0xe2438e475f8602 0x142c38e47d98e32 0x31439c47dd8e46))) (q (q (w 0x214e124836a901f 0x21b61388167051d 0x21e639184a50e35 0x21ee39884a50e71) (w 0x220625284b10ec1 0x22363bc84a50f35 0x224e24b84a50f01 0x22563bc84ab0ed9)) (q (w 0x225e25884050a71 0x3f244cc1910915 0x2276149889b9122 0x5ee0bd817f0ff1) (w 0x94e12d825303c9 0x96e26f84e10a69 0x227e0a0813f0355 0x1832450c03d0361)))) (q (q (q (w 0x18e2306c30703ae 0x228e003800d0022 0xea2452c5450539 0x15c05348a78086) (w 0x13bc299405780ce 0x22ae157836e9153 0x22aa456c2af054d 0xce42c748ab8696)) (q (w 0x22be28585328673 0x22c6105820f0b19 0xa4c148827105a9 0x180c32084f69167) (w 0x22c2320c1ed09be 0x22961058209114a 0xa320f6c1ed09ed 0x9f2458c271055e))) (q (q (w 0x138c232427d829e 0x151e2a38484916b 0x219245bc0310909 0x119245cc20f0412) (w 0xfc424048bb88b2 0xc5435548bd87d6 0xc5c45848bf862e 0x22de01788b69183)) (q (w 0x6b21ecc3d903d9 0x56423448c38086 0x231e1ed8468918b 0x190219fc33f0b19) (w 0x13842c5464187b6 0x15bc2c748c989ca 0x1e52466c32b1197 0x233e3c887490b3a))))) (q (q (q (q (w 0x22da468c3db08c5 0x137c45a48b788b2 0x22b613888ac916b 0xab2469c02506e1) (w 0x640d648d5832e 0xc5c379831291af 0x226e44d88b291b3 0x228a469c14711a5)) (q (w 0xcc41b548a38e96 0x137c271846291b7 0x237e2b7858c91bb 0x238611882390bf9) (w 0x238e28f81970915 0x160a472c1770359 0x54c23348e78aee 0x23ae284859091d3))) (q (q (w 0x23b60a581470515 0x191a477c695062a 0x23c63c58011001a 0x123c24482270335) (w 0xece1c183b28337 0xa42422c3551089 0xfd420f48f384ea 0x8d611a88da87eb)) (q (w 0x60619681810539 0x29c03d80670c71 0x53c14748db814a 0x29400d80a291eb) (w 0x23de0c482a48147 0x225a47cc5a90e1d 0xcc3f148978492 0x1c0c252870a8fc7)))) (q (q (q (w 0x23f6285859091f7 0x2262ab80890b2d 0x23fe27f816d08dd 0xea2480c4b10e15) (w 0x2fc1774903905a 0x1f5c1f94905878a 0x14da1f9c50d070e 0x8b4088450d8492)) (q (w 0x241e1c984888faf 0x442290c5610a42 0x5a41494909810e 0x103422a490b858a) (w 0x243e2808582921b 0x6e07e801b01a5 0x1fca297c52f0b21 0x17406849118252))) (q (q (w 0x4b406a41298252 0x245627d846e9227 0xdaa48bc34706dd 0x246e12489198232) (w 0xe5c22e8193109d 0x24761358548909f 0x11c248fc5670855 0x113422a492188ba)) (q (w 0x249619783649247 0x14da493c4c90ad1 0x18c0b94929848a 0x24b602880d29257) (w 0x712497c13301f5 0x5dc0d741938326 0x24ce20a84549263 0xa8a49ac05101b1)))))) (q (q (q (q (q (w 0x644154434d869a 0x1d7e08a875e926f 0x24e624583f70735 0x36a49dc169051d) (w 0x24ac06b493d884e 0x24fe2f781869257 0x17ca4a0c1fd02e1 0xab2315c40b0c56)) (q (w 0xa324a1c56306b2 0x5a43fd49458562 0xc9c3fc49478562 0xa2a0c0c29d0302) (w 0x952145c16904e6 0x1594152424d849a 0x1fe62b0848884ab 0xf124a4c39b0919))) (q (q (w 0x170a4a5c3db085a 0x158424845c38aca 0x940b8494d8a36 0x254618e869c929f) (w 0x120424282150305 0x255622e874092a7 0x255e0f2831111cd 0x19324acc0b905dd)) (q (w 0x1a1c003800d0022 0x1034208800c92b7 0x1284258878092bb 0x258617481e492bf) (w 0x23c63c5800711e1 0x16f24aac4c112a9 0x149a4b1c5fd018e 0xe42293c22d07f6)))) (q (q (q (w 0x251c36e496587ce 0x259e25184970d92 0x12124b4c34911ed 0x25ae0a281410712) (w 0x120a4b6c5a50de1 0x119a4b7c6e10a16 0x230a4b8c145027e 0xa92461c13f0282)) (q (w 0xa3c41081b506a6 0x158c13886e5027a 0x16a437841b58562 0x25d62d386f092e7) (w 0x1ba44bbc245113d 0x25cc36a849512ea 0x133c4b886dc92f3 0x5044b7497b892a))) (q (q (w 0x1bd43748495028a 0x25be4bc86c9036a 0x1d62436c2b110d9 0x159442286af022a) (w 0xbe418d897b12de 0x1bd43f5828d0d26 0x25e436482b1036a 0x1bc413886e5027a)) (q (w 0x24aa0dac9730daa 0x9c44b586d9084e 0x159437089670562 0x21164b686ed128e) (w 0x1b544b7c8c10de1 0x25ee15887fa92f3 0x21d40f2834506bd 0x1b9409e897b02c6))))) (q (q (q (q (w 0xac442282ab0446 0x25ee27d86f0908b 0x1bc24bec4150a81 0x25fe372813d0636) (w 0xa8a4c0c0bd0d5d 0x25fc4c1c18906aa 0x26041588271051a 0x2242422c8450ce2)) (q (w 0x2842a083b508d6 0xe1437486590832 0x914121803d0db2 0x227c0d688c3090a) (w 0x1b240a2813f0282 0x259c42281b512f2 0x1ca235c96d0dda 0x4c405085410042))) (q (q (w 0x1ba432c80d10832 0x914121803d0db2 0x1b5444f81ad12d6 0x874235867112de) (w 0x4fc0a08227044a 0x76442286c9036a 0x1b844b38271051e 0x1ce4b686ed0aca)) (q (w 0x1fac349811506cd 0xd5436a86af0de2 0x1cc15183250692 0x1ce138828d05f2) (w 0x88a050c1971075 0x13bc232407380e6 0x106405085410dba 0x1b6437486590a3e)))) (q (q (q (w 0x230c11782450486 0x15940a2813f113e 0x1b7428f80a08263 0x4c425984ad0dd2) (w 0x1b72098c6e10aca 0x150427788bb12f6 0x142437486590832 0x120c11782450486)) (q (w 0x51409f8141113e 0x6d44b388c30db2 0xacc33888450d92 0x1bb403982af0daa) (w 0x1b54338813112da 0x1bb403982af0566 0x211436481b512da 0x5b447381e480e7))) (q (q (w 0x1bc418d84fb08de 0x6d403986e5027a 0x1b8425686dd08ba 0x1b2425986e90946) (w 0x1ce4b686ed108a 0x1b5412289750dd1 0x1b24039889f12e6 0x12cc4bb4073908a)) (q (w 0x1b543fa86f48263 0x50c0a085a90b36 0x209a039c0730da2 0x183c183413d82da) (w 0x6d61ef8380828b 0x245a0ecc2c50251 0xc2c14544198256 0x1cc378430b8582)))))))) (q (q (q (q (q (q (q (w 0x11ae02780d080e7 0x1d02242c4a112d5 0xe5c247451f9272 0x1cc05986cc8a83) (w 0x196625589708c1f 0x1b543498301050d 0x4fc0a1813b026a 0x141209fc0730d9a)) (q (w 0x24e20a1c3e3040a 0x15944aa845d0982 0x196437086dd0322 0x11ac49e86d9090a) (w 0x1b4409886c90576 0x166c36a86f51012 0x4fc2d386e90b52 0x1cc36686f10282))) (q (q (w 0x1694376860f0ce2 0x18c06940738de2 0x4fe1aa81108263 0x1594050407d80fa) (w 0x50613b88468143 0x156a012c0250701 0xbd405480e70afa 0xf6629883d88153)) (q (w 0x21da242c4270cf9 0x125c45b457d892e 0x196618a892e8c1f 0x24ea26fc4df1295) (w 0xaec2354671858a 0x1a4e24b88ba8cfb 0x229a11ac1170469 0x48c46d46af895e)))) (q (q (q (w 0xfce22183f28247 0x1236246854d0921 0xfca248c2750ce1 0x116440143f38802) (w 0x50e0a180fc8803 0x19c616c82db0539 0x83c10588170905 0x1b361c484808d93)) (q (w 0x158c2ad46d188b2 0x209436246d58aea 0x1c9c346873d0f46 0x1b76162828c8db3) (w 0x15c406e810905cd 0x13c0c781c481bb 0x108c1c687f6831f 0x18cc224457180e6))) (q (q (w 0x85428c46e18c0a 0x16c42e780ba8dcb 0xfa41d340bb80e6 0x5821d3c3870846) (w 0x12ac3b445cf83d2 0x165a374c8810eea 0x13a441a46ed8a46 0x2ea378c5610926)) (q (w 0xa8a37ac0c1018e 0x14da3fbc34b056e 0x2512401c209042a 0x8044b0481784e2) (w 0x1f4c07c80fb0452 0x1341d94201821e 0x10fc2c5404d8006 0x187c1c842298ada))))) (q (q (q (q (w 0x10fc22187b68767 0x1cc0bd47b780e6 0x16c603985b082f7 0x16d2000c0730001) (w 0x1cc17745b580e6 0x16de03985b685df 0x17f22dec0730b79 0x1cc2ff45fd80e6)) (q (w 0x17e603985f88bff 0x75a2ddc0730b75 0x1cc47041d780e6 0x1836039860c904b) (w 0x60241ac0731209 0x1cc4ac418180e6 0x1ce03989629077 0x21162de85f30309))) (q (q (w 0x211e34682bb0e79 0x122a43bc0770215 0x220622e81910982 0x17a244fc5b10b89) (w 0x16420afc15f0b7a 0x116423348a78886 0x22ee17783c4916f 0xd9c1b683271049)) (q (w 0x1544265848a9187 0x80c07e48db8ab2 0x5244094205840a 0xa1c00c815e9027) (w 0x110c1c3842282bf 0xe2c41d861891c3 0x16d43e648e78712 0x204615888108f9b)))) (q (q (q (w 0x201a107c20f0a29 0x201e15187570312 0x24da482c2b310c1 0x64424949178aca) (w 0x11b4012846e925f 0x9627584e70792 0xe6a49bc5651101 0x159444c4939806a)) (q (w 0x122c01c84889133 0x200249dc4eb09d2 0x16a43c9494582fa 0xece17783b29297) (w 0x11b24acc5a50f25 0x7744a7c46f129e 0x11ba4b0c4eb09ce 0x169c3c949638366))) (q (q (w 0x7840ee826512cf 0xa3a4b6c94b12d7 0x11ba4b7c2710566 0x78c0f087730f92) (w 0x22623e4c4eb09ce 0xa7244cc4eb09d2 0x166c3c9429d9052 0x25ce162893c92e3)) (q (w 0xbe44bac5830f25 0x13b44bcc36512ef 0x252c3a5822f09ce 0x1e5c2b0859692f7) (w 0x13a42768325065e 0x252c3a5897b12ff 0x26164ac878e9303 0x6f4151832512f1)))))) (q (q (q (q (q (w 0x260439b81911132 0x1d2c11784e709da 0x108a0dec96d1296 0x25e60de8385087a) (w 0x119c2f681ef0b75 0xbc2878543030a 0x249446685910f96 0x8bc26e832f053a)) (q (w 0x6f421e81a108ee 0x1e2c2608773092a 0x25b44a5874b098a 0x13a42b2892e8b77) (w 0x16ec3cb492f89d6 0x13a40ee848d0de2 0x1cdc27581e30dce 0xa720f1c96d125e))) (q (q (w 0x6e43fc8797065e 0x24bc39b81e302ee 0x252c3a584eb09d2 0x25e40de843d12da) (w 0x18c21387b4837b 0x16ee059868683c7 0xa8c15882bb0e42 0x2492373c97b064a)) (q (w 0x8bc27384ed12ee 0x25d23fcc94b0e96 0x25b617c84e709da 0x1cda4bac2bb0545) (w 0x1b72373c7f90dce 0x25c43cb47f985f2 0x1192373c6e712e3 0x1dca232c1ef03e6)))) (q (q (q (w 0x15f43b94025804a 0x139c0a781a508ea 0x5f42a387f492ef 0xf2423783828a8f) (w 0x25aa3fac4eb09ce 0x1dca373c94b0dce 0x227c023496b82ae 0x25e60bd81aa913f)) (q (w 0xcbc2a384210539 0xe41ce454782fa 0xcc0db819c873b 0x139c0dc89628067) (w 0x192a0dbc6e709d6 0x1340ce49638bfe 0x15f41c2875d04c6 0x252c1e481dd08be))) (q (q (w 0x1b9c01981770efe 0x13620a81e1037a 0x1dcc266839d076d 0xcc1e78415009a) (w 0xe760de81e10dce 0x25ee0dc81b308e9 0x6ac0a7853f08e9 0xc1c0897b0e12)) (q (w 0x5dc11784e70792 0x6dc0ce49818dce 0x1b9c0f087731302 0x1d9c24c839d037a) (w 0x5dc0de877f073a 0x6dc3b9439d8dce 0x99428588650933 0x7840ee839d0f16))))) (q (q (q (q (w 0x6f43bf86e702ee 0x1264384439d9296 0x1dfc1ce84a3092e 0xdec3fa439d837a) (w 0x1d9c0d9c1b312f6 0x125c25087090ee6 0x1dfc27384950946 0x16ea4bdc6e7037a)) (q (w 0xdfe1e4837f084e 0x109c2ddc3890ecd 0x261e4b3878a9303 0x5dc24c88650a16) (w 0x6f43bf897b0dce 0xe0c29f83b48933 0x10c3b3803908be 0x8bc0bb8709035e))) (q (q (w 0xcc132841b12f6 0x7741e4894b04c6 0x78424c819d0006 0x11d201cc1bd0dce) (w 0xe43b984cd0fea 0x99427380430ece 0x67400181af03ba 0x6ac0a781bd03c2)) (q (w 0x8bc37381770e12 0xe64bd894b0932 0x26041c0853f12ed 0xc01c8687084e) (w 0x9940ce81af0356 0xe744bd84990e12 0x8bc1e481e103ba 0x1dfc37381771296)))) (q (q (q (w 0x16841324039837a 0x7840ee81a10087 0x98e01c87971296 0x1dcc13181b70e11) (w 0x105c0dc83b6836f 0x774026826704ca 0xe140f080331296 0x5dc0de877f0afa)) (q (w 0x26042dd804d8dce 0x1b9c0bb81b70afa 0x6de48f81bd0efe 0x10c37384e70365) (w 0x252c0f081dd0367 0x98e0db80390f2e 0x7740dc84cd04c9 0x98c373894b03c2))) (q (q (w 0x6e40214263836e 0x1b9c0f081dd0087 0x6e64a580390f2e 0xc390886d033d) (w 0x105c1da838306fe 0x6e42d0826704ca 0x98c3b9857d070a 0x5dc1e481dd036e)) (q (w 0x1dfc0f086e70066 0x252c01c8797037a 0x1342dd857c8067 0x6f43bf86e702ee) (w 0x6cc01280338066 0x1e5c4a581e103ba 0x10c01987730072 0x7840ee80390f2e))))))) (q (q (q (q (q (q (w 0x11ca012c6e71296 0x944c240338702 0xe602e8664804b 0xa1a021c2f906c9) (w 0x1f24384404d82ae 0x54c11c81b0833f 0x108406089528367 0x119a0dbc4590c1e)) (q (w 0xe3c2be41b982b2 0x169c3c541bd82fe 0x98e00c846683c3 0x13c4133c3d70a71) (w 0x13b418e858286ff 0x105c22a438389ce 0x1a941c18720873b 0xede1228364876b))) (q (q (w 0xed224cc0bf05dd 0xed2278c2ff0606 0x1e4c34380b3015e 0x13ac2738472876b) (w 0x16ee1eb85328a7f 0x1a1e199832b0bf9 0xed4159898101a9 0x1b9c44181e08dcf)) (q (w 0xa8c2b281770efe 0xcd435f812d0556 0xaae1da82b3064a 0x1c2414682450085) (w 0x9c41da82b30322 0x1dfc37388828087 0xacc15481770086 0x10e1da812d04e2)))) (q (q (q (w 0x1b9c285883f0f59 0x4b402185650efe 0x1fe43ac4043876a 0xed41b582450e12) (w 0x1a9402186bf022a 0x78415582710706 0x3c41b240438e96 0x7641da40f186d6)) (q (w 0x91412487090cca 0x1e4c1c186a501e2 0x1afa155c94b0e96 0x1cdc19782ab018a) (w 0x252c3a587930086 0x1dfa021c79303c2 0x201420081771292 0xf3c274877309b6))) (q (q (w 0x14ac384895909d6 0x14fc002838083c3 0x6ac2ad814f06ea 0x15942498177053e) (w 0xe6c0f0896109b2 0xf2427484ed084e 0x256427583d1079e 0xed415d87090e42)) (q (w 0xf406941e18a56 0xab40bb81af053f 0xaae13c8245076a 0x6bc0aa815102f5) (w 0x1dfc14f84dd0362 0x1c841da82ab0aca 0x25aa14fc74b048a 0x7400f81b10a7e))))) (q (q (q (q (w 0xa7c1e980d3007a 0x1d2c390824503c2 0x761da82bb0e12 0x5dc3bf85650915) (w 0x1dcc26d88050802 0x13a421383810a7e 0xed44ac84eb0792 0x34a0f0c78b0e12)) (q (w 0x15940cc8493006a 0xa7e1da84eb09d2 0x14433284050ecd 0x142c29b80d30096) (w 0x5c40f0829f0efe 0xc94195801d0006 0x169c3c5824503ba 0x1d2c02187210f26))) (q (q (w 0x761da82bb0e12 0xd9414fc2f90b05 0x169c3c58245003a 0x139c27682bb0e12) (w 0x763c9874b076a 0x684122817103c1 0x786295872103ba 0x150c0bb886b0f59)) (q (w 0x142c4c086cd090e 0xaae1da84270ece 0x1c24122882d035d 0x1594249892f02ee) (w 0x109c1cd82ab0efe 0xed427583cf09d2 0xe0e3a583b501aa 0x13040278175037d)))) (q (q (q (w 0x1c242b281991276 0x77415581e10efe 0xc02183b5004a 0x1dfc2b28492837f) (w 0x1994384824310c6 0x1d9c01a804b009e 0x6fc49a80d9107a 0xed427584e90706)) (q (w 0x259c3c5801d0e96 0x19941248654803b 0x44c09681390d7e 0x10144014035876a) (w 0x13c417d811b0bf2 0x32c26e892506d6 0x109c3b38809065e 0x10c39083b5016e))) (q (q (w 0x17e42b787ac81b3 0x36411b8241030a 0x16d42db85df0bda 0x202419784dd0b62) (w 0x31405c80430e42 0x3660218721018e 0x2494124803901a5 0x68406c829f076a)) (q (w 0xd43c984e709da 0x1ea201cc9670f16 0x13c417d815502ae 0x91441689250362) (w 0x31c01c870905a6 0xd400e873704d6 0xed426e89670f16 0x256402187210e96)))))) (q (q (q (q (q (w 0x764b8894b0f26 0x1e3c25b84ab033d 0x25f201ac49512b2 0x125401284e709d2) (w 0x12cc0cf4039803a 0x1d9c01c878b094a 0x12544ac878f006a 0x25f43b34035803a)) (q (w 0x12cc25b80398f16 0x1e3c01284e709d2 0x10e00e849512b2 0x13a424d84a10071) (w 0x25643c7802509ce 0xa1a012c01d092a 0x24940af803983d2 0x9ac25280c712da))) (q (q (w 0x25643c780350e42 0x943bf88990e6e 0x7424a80430e12 0x3664a5874b130e) (w 0x1afc227897f1001 0x1d2c01a8721018a 0x1c2444c87371296 0x158424581770086)) (q (w 0x1dfc27580d90f2e 0x7424a84e9004a 0x960b980d0803b 0x20cc01ac5430905) (w 0x16406840438a16 0x55600f838081b3 0x5ce301862f0875 0x67e1f883e90a6d)))) (q (q (q (w 0x1c3a0dfc59b0d19 0x2f435841dd8b36 0xdb4181868683c3 0x108c01880ba853f) (w 0xf5c27987b68557 0xccc2c485370a6a 0x6c2199c25b0656 0x1a3a1c1c01702b2)) (q (w 0xd4417b43b5837e 0x79400880e30af6 0x1fc0408623061a 0x74365827100f6) (w 0xf3e1df843a8793 0x1a221e8c59b0e79 0x7bc2fe43d38182 0x6c42de821105b2))) (q (q (w 0x2fc1b5836d035e 0x2c426cc0cd019e 0x139e122825b09bb 0x5fe0bf8029035d) (w 0x13a601b82250339 0x9bc17082db06c9 0x152427284dc89d7 0x5fc05885bd09d6)) (q (w 0x11940a2417f88b2 0xdac1b685bd05b2 0x51622c80cd0c1e 0x13940ea85f70a91) (w 0x15f41f6851688cb 0x7b434981a310ca 0x137645c86430c96 0x17f41e2843f1199))))) (q (q (q (q (w 0x68c43284e10a22 0x190c26e81ed0d26 0x8c411c84990b7a 0x22f42b841bd837a) (w 0x12640008465078a 0x1376318843a83db 0x1c42275c22902e5 0x9140de44ed83ba)) (q (w 0x9fc22c88d102fe 0xc1c1b1417f8162 0x6bc0c381d10422 0x6f606680cf0366) (w 0x16dc2da860b0bda 0x9fc05f80b1015e 0x169c2d087a2860f 0xf042fc88cd09e3))) (q (q (w 0x237a1e0c4230722 0x1a1c2218511841e 0x11922bdc5f90a7f 0x15ec278446589c6) (w 0x187c32583c108ca 0xbbc2db85bd0002 0x8e429580b104fe 0x14442fc43c18462)) (q (w 0x2fc1e045118c8a 0x18b420543c1860e 0x16e41c5838705de 0x2c41e086af07ae) (w 0xc1e18382430a56 0xf063ce859b0f35 0x13644128245119a 0x2fc2de800108ca)))) (q (q (q (w 0x14fc1e0440b8162 0x11940de8825048a 0x4325860b0bda 0x6cc2db85b50b7a) (w 0x2c406780bf0932 0x5fc18380af0816 0xc7444d417f84fe 0x6cc09381e08367)) (q (w 0x1c3c1b080cb0ace 0x5fc057869708be 0x8bc498417f8182 0x22fc455834b0546) (w 0x1cf43a886c5055e 0x78618b8950837b 0x10bc233827d0a91 0x166c2d4875284fb))) (q (q (w 0x53c4728942860f 0x1adc459875304e2 0x78413e43c18e56 0x1aac09281bc84fb) (w 0x9f4092c7510d8a 0x23440f680af019e 0x5fc13f84590372 0x1d4a0dcc0bd017e)) (q (w 0xb8413741bd8b36 0x9f62d3874c83db 0x1b142b2834b1159 0xb863c2873d0ea2) (w 0x6b40d88209030d 0x7842d488b28817 0x2bc0bf80cb0ace 0x16d42f6840b029e))))))))) (q (q (q (q (q (q (q (q (w 0x2fc0dc80cf0162 0x5fc05e81b905c2 0x1d442d187a28373 0x784459453f860e) (w 0x6e606081b88afb 0x6e42dcc8f90df9 0x1d24275417f82fe 0x160c2b5858a8373)) (q (w 0x166c2d3879c89d7 0x1e8c13889428bef 0x6e2301c73d0d8a 0x13bc27d874d0b76) (w 0x102c23f838d09d6 0x7840a783c1035a 0x16d42f685670afa 0x61a0dcc7450846))) (q (q (w 0x173c0b081af0396 0x6e43a843c18816 0x233441284d88373 0xd8a277c0bf0b7a) (w 0x7340e581ef0686 0x180a0f7c5cf02c2 0x7bc0d681770bee 0x11940dc84e709de)) (q (w 0x16f400086150bd2 0x2c406680cf0b6a 0x5fc13f80cb015e 0x6e605e80bf0182) (w 0x1cf436282af1111 0xabe2fa840a83df 0x33c092c5a90249 0x2f40dc8361015e)))) (q (q (q (w 0x11ec2a441b98182 0x10ea1a1c2db11be 0x2c42d8862f015e 0x1c223dc42d017e) (w 0x39431c81e500fa 0x3ec01081fd01c6 0x49c18e80fd0afa 0x1cac35b869d0ea2)) (q (w 0xd9a03ec01d0dae 0x6b4195856f0686 0x1f426c85cf104a 0x11ec1dc83d50892) (w 0x10f40658567085a 0x33405e80af0372 0xf0400084650c66 0x16d42f685bd0bd2))) (q (q (w 0x30405f80b1019e 0x49203ec27f02fe 0x304057807d06c2 0x1d4203ec0cf017a) (w 0x16a439e4125837a 0xcae2d487908373 0xd0e39e859d0e7d 0xf060d685cf035d)) (q (w 0x1ac0f283c9027d 0x3ec07e816d01ca 0x7413886cb0522 0xf26457870a827f) (w 0x10bc38588330765 0x1c3c21d85a7077e 0x1c4223dc42309da 0x1c3c2cd85a70792))))) (q (q (q (q (w 0xee41eb83db0766 0x15221e4c42308f6 0x10bc388858f03da 0xf5c22a83c5089e) (w 0xea4215861907fe 0xf241cf8389070e 0x1c1c13f85670846 0x1a5c09386310b7a)) (q (w 0x5b409f80708793 0xc7414880fd02de 0x11ee21684dc827f 0x11ec1ea813f0e1d) (w 0x1c0c09383c9087a 0x1bec13886b10d2e 0x2fc05e80cf0932 0x2c40bf80cb0182))) (q (q (w 0xdaa03ec07d015e 0x166c394413f853e 0x164214fc72702ff 0x16a439343c988fe) (w 0xf0e1e1843a88f7 0x91426ec5a70e45 0x9be2de826e89cf 0x1362276c47b0e29)) (q (w 0x2cc393871f09ce 0x11ec03e80b30e2a 0x1366058807d0166 0x1f426c80b30df1) (w 0x2244479863880fb 0x6c06980fd00a2 0x1d443e1813503c2 0x1a22273c7430d3a)))) (q (q (q (w 0x169c39c44ef8b4e 0x16ee49485f68afb 0x173e2d389290f39 0x1a3a301c5a90d19) (w 0xc5444e460f8b46 0x11e42a443158586 0xefc21782290722 0x6ac23f8186877f)) (q (w 0x18ce301867a8c2b 0x1d1a322c2b30fd5 0xaa419285650792 0x5dc15982710546) (w 0x12fc475848c8cab 0x1cac14d817d0e8e 0x1c543a287430caa 0x12360bb8423070a))) (q (q (w 0x1c8a32ac2b30fe1 0x199639387290b32 0x6b423e82af0c31 0x1a4e2d0879a855f) (w 0x109c48846a58b36 0x1afe2d7879a8d5f 0x14ca204c2470811 0x1e8a373c23d09f2)) (q (w 0xbce1a182f30b52 0x1ca438982b90699 0x91412d42f385e6 0xcae195874884b7) (w 0x1d4434e86450e55 0x1ab4322873e8687 0x4ce0998314869b 0x4cc355859d0d59)))))) (q (q (q (q (q (w 0xd0e1a1867a862b 0xc561a183150c1d 0x792381c199091d 0xaa41a283490292) (w 0x22ea1a2c01d054e 0x1c2605a84370872 0x23141c185310751 0x19ec15584e7002e)) (q (w 0x13aa1c1c45f00fa 0x1c241f383ed1152 0xc42d3874d0706 0x23a42fc43838846) (w 0x229c2c583370a86 0x1c2410385b707da 0xe0c0f0831b016a 0x1b5c46484230062))) (q (q (w 0x14bc1d44383803a 0x6b40d8848d0536 0x14da246c0170032 0x190c1f383ed0dce) (w 0x2ec17784390e12 0x23242118031091a 0x1f41c1827d0cf6 0x123600b88d68707)) (q (w 0xacc39583830ea1 0x1f32273c07d0cf6 0x19b405a80f30eb2 0x3c2275c2f9063a) (w 0x2ec3e6852f866a 0x9140d880170a63 0x22cc0a785a70d12 0xc403e856709d6)))) (q (q (q (w 0x6c2275c4e70846 0x14c4373c0170032 0xacc2d38739048a 0x108c018807d09d6) (w 0x258c10744eb89ce 0xaac37382450472 0xa741f682150e12 0xc42a3832f0b22)) (q (w 0x83e46688c90846 0x14c634682b30e79 0x1f4273820f09d6 0x15941c6874689cf) (w 0x1cac1a1835f0e12 0xe0c00e86d70e92 0x139c2c284230062 0xf221c1c75100fa))) (q (q (w 0x17bc064840b066a 0x8e441285f90b7e 0x6437381ad0462 0x1d621e4c031002e) (w 0x2ec3e680f301ee 0x233410783c98792 0xc403e83831192 0x9c432a43838846)) (q (w 0xed42cd834c89cf 0x1a3c2d0868889d7 0x1cf427387a28bdf 0x9140bb84eb0bde) (w 0x5c00c86e7035a 0x26c02344e78556 0xca40c38825035e 0xe1c1c6810b0662))))) (q (q (q (q (w 0x119438483e707de 0x16f400085c70bda 0x3d407787cd0b6a 0xc427380b501e6) (w 0x168435344e78846 0x1394271854889d7 0x195634987a28bdf 0x1b9c12287218bee)) (q (w 0x1e5446147378556 0x2d42de80f701e6 0x54c1c686188e97 0x6ac2a487090bf2) (w 0xa5c14d85730bde 0x3cc1b18327065a 0x16dc177843701ee 0x54e01880b50b7a))) (q (q (w 0x108c018859b0e95 0x1cdc0a982450caa 0x1f41c1812509ce 0xd3434742978846) (w 0x22fc458873c8707 0xdbc0a388308ae7 0x223c3d982930266 0xa5406288bf0d56)) (q (w 0x16a434682c30ae6 0x1f415586e7045e 0x7413f829706c2 0xe1c213876c8267) (w 0x4ec161870901aa 0x4cc2d4868d0f22 0x1f414b84230062 0x8cc2fc413384fe)))) (q (q (q (w 0x102c1c4876c8467 0x6ac10a85f88ae7 0xd942c8828505fe 0x16f43e68825066a) (w 0xc432ac0b90b6e 0x233433b86850846 0x209417f89248e6f 0x1d2e2db85bd0bf2)) (q (w 0x1cdc40481790172 0x1a1433b867b119a 0x108c018813300fa 0x233401883c88e6f) (w 0x1f438f8715041e 0xce2107c4230266 0x15b41e243398ade 0xf262c8858f07da))) (q (q (w 0x16442b683ed02e5 0x143c3a647678b1e 0x17e419e85910b4e 0x7cc182450f82a2) (w 0x20a23b9c4690ca6 0xc142fc8287067a 0x8f413e477f8c16 0x9f230ac1cb0c2a)) (q (w 0x10ec1ed83d70a66 0x143c3bf86150452 0x232421180310672 0x233432a450f816e) (w 0x16dc46487cd0a1e 0x16d42f6883b0c62 0x143e05c84230062 0x55c23483d90361))))))) (q (q (q (q (q (q (w 0x10ec217854911ce 0x1f0c01e83a907ae 0x1a7409a80d501a2 0x20ec3218631016e) (w 0x20240bc874a8c2b 0x9ac1698615119a 0xc40998567052a 0x83c05c88c90846)) (q (w 0x1cdc107850f0c2b 0x227a107c5a900fa 0x1cde0d8850f8136 0x164a0f8c1eb03e2) (w 0x7c418283370ade 0x25941d983ed07de 0x232a2c9c5b70c16 0x5443d4474b866e))) (q (q (w 0x1c9a3bfc15704d6 0x1d42099c20f0266 0x1f343c883390caa 0x189232ac0310172) (w 0xea42a483d70ada 0xf43b6838711ce 0xae406a80d1084e 0x16dc346873d0276)) (q (w 0x1e440ab82830172 0x1e2e21186550062 0x344213803d0ae5 0x1cf409d82b901aa) (w 0x17b432a878b0d1a 0x108c01880b90b6a 0x15cc30a868c8ae7 0x185603e8133041e)))) (q (q (q (w 0x19c31d807b0075 0x19ac07d80fd01c6 0x5dc0be85930082 0x7ac0d881ab007a) (w 0x4ec1b0811d060a 0x1a3436286ab0c2a 0x1d2c3bf828705f2 0x16dc30f85e30c16)) (q (w 0x9ac05b80b91076 0x4cc3c88573018a 0x108c1c28031041e 0xd0c38a407b80fa) (w 0x11c203809a8267 0x1522023c1af0a6a 0x45c1b1420f88b6 0x17e40d78331113e))) (q (q (w 0xd0e2de85b7104a 0x11f41a1832905cd 0x10c42a488e708b6 0x55c05c85bd085e) (w 0x14d6142828302a2 0x189a1a1c17b0685 0xa1c2a482fb085e 0xef61de83c28ae7)) (q (w 0x13e21e1c42701a9 0x8ec119459387b6 0x20940fa83428467 0x8ee2de826d0502) (w 0xd0e17f82fb12f1 0x1a7230ac11f10ed 0x227c0d64655826a 0x16dc2fc82330412))))) (q (q (q (q (w 0x1ec14b86648413 0xca419885f8852f 0x84c44f81ae8653 0x3b42fc810b00ea) (w 0xca408a836305fa 0xfbc08540ed8b6e 0x3be07980ef0e12 0xd8e09982f30769)) (q (w 0xd941eb81a90751 0xa1429a83290876 0x20ec31880b702a2 0xd9419881868ccb) (w 0x9b414088250356 0xe2441d86650ae6 0x20ec31883bd11ce 0xd41734187816e))) (q (q (w 0x209408083b30a2e 0xd9c1dc81a30462 0x14d4194843b06ca 0x16dc0a88283050a) (w 0xef432580b90b7a 0x2dc018883b0c62 0xf3e1dc83ce806b 0x45c2a4828106d9)) (q (w 0x6c40d5889f08fa 0xbec13682e68a6b 0x14d411c88250652 0x16f42db842f0862) (w 0xbec41289788a6b 0xf6c11d828705fe 0x16f429a843b07ba 0x8ee1e783b3077a)))) (q (q (q (w 0xa1401a8329076d 0xef40c3823b02a2 0x16f42db87cd016e 0x16d42f6883b0c62) (w 0x207201ac0310172 0x13dc2fc83a11006 0x102c17f82fb0476 0x19442008653118e)) (q (w 0x2dc01a815711ba 0x190c31885b70f9a 0x2e42da85ed1076 0x10430a40358062) (w 0x74417183d70752 0x10bc31382e50876 0x84c08541878c62 0x82c08542118422))) (q (q (w 0x84610881ab041a 0x846108834110ed 0x47c108843101c1 0x9b4141840b0082) (w 0xe2447381870a92 0x185c41d8423070e 0x16dc2f185d90b9a 0x2dc05c85b50bda)) (q (w 0x11c082821a830f 0x171c0d7889f00ea 0x47c08542138b6a 0x836119820d0416) (w 0x1942f185f90426 0x92a109c5b70b92 0x14ca11dc407012e 0x6a411dc23b0812)))))) (q (q (q (q (q (w 0x3741738105008e 0x11f423c821303a2 0x19421784310a92 0x18042e4843b09f2) (w 0xecc2da85c70b6e 0x26a06ec031079e 0x227c03a821b020a 0x152423c820d035e)) (q (w 0x189c0bd85f901c2 0xc42db85e30bb2 0x83628781ae80eb 0xb9c23e81070202) (w 0x262109c0310a92 0x1da081c11f0206 0x694081810b013a 0x84c2a182e50906))) (q (q (w 0xecc2db85e30b9a 0x6ba03bc1d10062 0x26c2a4889f08fa 0x1dc082810905c6) (w 0xc41d985390a2e 0x91c30a407783a2 0x120c17282e30a2e 0xb9a04ec1d10a92)) (q (w 0xb9a080c1050202 0x40404b8109020e 0x150c23c85330496 0x1dc0d181a9013a) (w 0xf6c1eb807503a2 0xa1406e83bb07ba 0x190c31681510506 0x18042f185cd0c96)))) (q (q (q (w 0x18c41e783b30b6e 0x8240d540758062 0x13d40fa407782f6 0x254048809d8a6e) (w 0x22c047809c8123 0x227c23f80910216 0x842045c1b10356 0x22c047c233023e)) (q (w 0xa0403b81cb0682 0x178c2e6861704da 0x22e1d988cf0b6e 0x23411982d90215) (w 0x11f444f81ab0126 0x22c1438549055e 0x16dc21d842f0862 0x22e1e783b3119e))) (q (q (w 0x38403b808f03e9 0x173430b826d0502 0x233c2db85e30bb2 0x152423e81aa80ef) (w 0x23e182862703d6 0x6ac049808d0215 0x1524157847d113e 0x23c16f82d905ba)) (q (w 0xf741ed8077050e 0xecc03a808b0776 0x190c31887cd079e 0x233c01885b70c16) (w 0x2e43e6883b030e 0x2dc21180350062 0x74416c861480eb 0x10ec3b980410862))))) (q (q (q (q (w 0xe24329840b118e 0x182c2f185cd070e 0xf3c1d9407782ae 0x18c405c80b70802) (w 0xd403b808b9076 0x20ec31885b50bda 0x2dc05c87cd0b6e 0x108c018807b00ea)) (q (w 0xf5c315403580fa 0xea42058243048a 0xaac00b80190dce 0xe24273871f0e12) (w 0xbf41b34075870e 0x16dc0768329104a 0xdb203bc1150b7a 0x119403b82390606))) (q (q (w 0xaac3e68001022a 0x1fca03bc4230062 0x1c6432e84270272 0x1b9c12184e70cee) (w 0x1ec03e807500ee 0x1d601a84230062 0x92a03bc3870e11 0x1184046c0970a66)) (q (w 0x91c27b408f8352 0x23c2058469113e 0x734171854908b6 0x5dc106820b0682) (w 0xfbc1c681ed05e6 0x3bc30783e707da 0x3d421c80f30e12 0x190c2de87cd024a)))) (q (q (q (w 0x16dc300861705de 0x119403b85b50bda 0x108c01882ab0002 0x6b40bb8362811f) (w 0x23c05a80170032 0x1d401a807b00fa 0x20040d283a8806b 0x10ec19383d700eb)) (q (w 0x239c2a4842f0c4e 0x23e318826b02ae 0x2460d581790bf1 0x23e05b82ef011d) (w 0x189a049c17d0301 0x23a04ac42f05be 0x242047c0c70172 0xa1c17f82fb104a))) (q (q (w 0x17bc047809184d6 0x2e42de85b704d6 0xb8c03a408f818e 0x10bc21d862707ae) (w 0xa1a03ac0b70c62 0x15241358075012a 0x6c203ac26b11ce 0xf641d440959082)) (q (w 0x19c428c8095034e 0x7cc3b984f703a2 0x55c3298651118e 0xe1c1c4808f00ea) (w 0x182c177864b0c86 0x31c05b80b90b6e 0xbbc31883ce80eb 0x11e0328046811f)))))))) (q (q (q (q (q (q (q (w 0x2561ee83d70419 0x18b43e88219008e 0x171c2db85c905de 0x11e402340978b6a) (w 0x1e417180950a92 0x18b42f7809700e6 0x16dc2e685c905de 0xecc0be85b50b8e)) (q (w 0x196032823a808f 0x1941ee83d70119 0x1e4171854908f2 0x11c36481a900e6) (w 0x190c31685ef0b26 0x18042e685c905de 0x178c08e83b302fa 0x85c03c40478b6e))) (q (q (w 0x544049804680cb 0xecc4a2826b0bde 0x822023c0b7011e 0x6ac14381eb0ce2) (w 0x23c1d9817d008e 0x22c05b826b0bde 0x31403e80b900ea 0x17bc3844047818e)) (q (w 0x1c22039c1ab0532 0x17a40398161039e 0x91414b40738b7a 0xe1c039807586c2) (w 0x108c03d80470556 0x1ce03e8035018e 0xe1c03988cf0e11 0x1ec21180470556)))) (q (q (q (w 0x1ce01a80c700fa 0x5842a481cd0c4d 0x83439b845b0532 0x1c241f383ef071a) (w 0x3d421b80f3119e 0xbbc155842302a6 0x1d406385bd0bd2 0xd4211804700e6)) (q (w 0x1ec29f807d00f6 0x3cc461853e80e7 0x1cc2de88dd01ee 0x108c03d80470556) (w 0x1ce03e8035018e 0x11c03980750dcd 0x14fc01a807b0846 0x230439f403580f6))) (q (q (w 0xc2417340478e52 0x11e02387a280e7 0x243a03ac5990ee9 0x149c29188f10622) (w 0x4442cb80e707f6 0x158c1ac8121021e 0x1bac39c86c10d4e 0x15d403a85990d12)) (q (w 0x4b43484075803a 0xbc01481ac80f7 0xd9c121811a8117 0x544142868706ca) (w 0x1ee09a807a811b 0x2563b484271219 0x4440fc835504c9 0x103c04080a5013e))))) (q (q (q (q (w 0xea442a803d0cce 0xf541eb88f1012a 0x4d410080e702e6 0x1bac39c86a70d82) (w 0x10f42d387890d12 0x110c05b844706c2 0x1f43908035087e 0x8e42bd4095803a)) (q (w 0x2340bb81ab0462 0x11742b284bb091e 0x16f43c285df0c96 0xe242d882ef0b6e) (w 0xea41d1803f070a 0x25e3cd8791088e 0x25c3b684271265 0x1e6c096817307ae))) (q (q (w 0x1e4434687790e7a 0x2dc05c80951086 0x10fc2c2843d00fa 0x25639080350886) (w 0x2e417788c70789 0x2540ab88b50116 0xd4390843f0886 0x169c2d4874c812b)) (q (w 0x25c35f8750812f 0xf6c1334095812a 0x844a0409d82e6 0x29601787cc813f) (w 0x2760cf842d0139 0xd4122825b016e 0x168c3a840dd812a 0x3b606e853e81c3)))) (q (q (q (w 0x74c2708613067d 0x5cc31784e503aa 0x12c1b940f58876 0x20409183fd0146) (w 0x14cc3308509081e 0xf5c11782471146 0x3d404e83d507b6 0x4b410080e701c6)) (q (w 0x1b5c3a486b70d3a 0x10fc223843d0cf6 0x16a400e80b70886 0x3b401a80dd00fa) (w 0x21fc0d74081812a 0x18ec068803d00aa 0x6742b282a704f2 0x4440bb8037044a))) (q (q (w 0x1ecc15c834b0546 0x1d44346873d1086 0x3b42c284470102 0xd421e807d01ba) (w 0x10ea01bc0950a56 0x112202ac8c7085a 0x10cc040c637011e 0x24c30c8549011a)) (q (w 0x17bc062809102a2 0x16dc2de883b016e 0x9ac06385b10bbe 0x15bc173408d8172) (w 0x54414287a9066e 0x1624243408f84d6 0x7c2048c17d128a 0xb7c18281cb00f2)))))) (q (q (q (q (q (w 0x1e604886190a92 0x20ec05b80c50101 0x10841d180788103 0x47406f808f050e) (w 0xf3c1eb8081088e 0x17bc046842d0876 0x177c41d8631016e 0x42ed85b10c12)) (q (w 0x2e401a85b50b96 0x1f401b826b018e 0x2dc0ab805480f3 0x31c03c883b0c62) (w 0x32201bc035006e 0x41e285d3088a 0xe92000c0b91076 0x1d2201fc38b007e))) (q (q (w 0x1e2412d80798b52 0x272040c7910b4e 0x10f41c18075048a 0x90c08c813e80eb) (w 0x161c285820e811b 0x2460618708811f 0x169c3c4409382e6 0x28e21c809c812b)) (q (w 0x17dc12d82450126 0xdb2049c42d088a 0x1d406ec0f701e6 0x24c2fb825b048a) (w 0x51c43a407582fe 0x14c413887fb1042 0x74393873d0f46 0x24c18380750127)))) (q (q (q (w 0x91406e809c80eb 0x3b638f84dd01bb 0xacc07ac12d0785 0x1a2436087690203) (w 0x1c2435341038b4e 0x40c344803f0c8a 0x111c2be80950b4e 0x25607680750886)) (q (w 0x25604a825b01b9 0x22a06ec5a90e29 0x9c415980ed91ea 0x19ec3a481038e12) (w 0x3742d481330e56 0x25603a8443012a 0x1db42b2887d0f09 0x51c01e84270b82))) (q (q (w 0x4b43fd80d101aa 0x1a3439e86c50a62 0x1d422380950e4e 0xdc01a807d003a) (w 0x1ca42ce871480eb 0x1e6c49480e0812b 0x1b841f483f10b42 0x2ea06ec7910f46)) (q (w 0x41612286e701e2 0x5c2083c0170751 0x28c37041098a06 0x28e216825b048a) (w 0x16ea085c0c50bee 0x42c087c3e907e2 0xd9a085c03500ea 0xd9a079c0f701e6))))) (q (q (q (q (w 0x75c30685e50236 0x144431085490ade 0x8e412182990bde 0x6437381ad0462) (w 0x41407986f5002e 0x110c1978547018e 0x28c3494105818a 0x1e8c21680dd0772)) (q (w 0x1d406281050216 0x28e03e8035006e 0xd1a082c01d03c9 0x74327410b803a) (w 0x47e00e8310822b 0x7fa091c01d0619 0x7410f4125803a 0x4fe00e83528267))) (q (q (w 0xd7a0a9c01d0635 0x743ab4161803a 0x1e00e800682e3 0x320bdc01d04a5) (w 0x74008400d803a 0x5fe00e824c8023 0x255a0c0c01d12b9 0x741004187803a)) (q (w 0x67e00e8418833b 0x201a0d1c01d1025 0x28c183401d803a 0xf5c08341a58342) (w 0x184403985fe834f 0x15242ee861901be 0x14cc11e8587011e 0x5e414d8299012e)))) (q (q (q (w 0x5c00c86e7035a 0x5cc37a83db07ae 0x31406380790e12 0x110c21f80370146) (w 0x68403a8035034a 0x2ec03c870880e7 0x1cc0be80c7091a 0xd405181a50886)) (q (w 0x68403a84d9006e 0xbc01483c080e7 0x1d60d08074805f 0x17ac05a802f0e11) (w 0x10b401b83c502e6 0x67a017c1a1006a 0x840fe807102f6 0x196407e829301ca))) (q (q (w 0x1c9c16188bf11de 0xbc1ea84390d56 0x1a343a886c50f66 0x1cc0d0803709b2) (w 0xee422180dc805f 0xd42168073005e 0x1e4403a80c50342 0x4bc337402f80e6)) (q (w 0x91429c40738276 0x684051802e80eb 0x1e618386d8805f 0x1caa023c5a3008d) (w 0x11c38a867b12de 0x18942db808b029e 0x11e03c84450882 0x11a03cc0950e4d))))))) (q (q (q (q (q (w 0x1e418a8439016a 0xd401b802f08be 0x13a2023c1a109b2 0xb840f7811108ee) (w 0x16a439e86c50696 0x92039c47b00e6 0x9613882b3025a 0x1c5433d872b0d6e)) (q (w 0x1364023844700e6 0x68401a843d006e 0x1c22023c02f08be 0x10b40b98073818e) (w 0x68401a853f0886 0x6437a4079808e 0x1e421c808b918e 0xbc0d08037008e))) (q (q (w 0xf8c1028504808f 0xc7407e85990b06 0xacc49540798aea 0x3d43b6409584e2) (w 0x1c9c34685311086 0x28e09381b2812f 0x37e213813501a9 0x1db406f80910d55)) (q (w 0x37e0d08035088a 0x6a42d0837f0f35 0x5cc46383d70752 0xbc06f803f0e12) (w 0x68401a8445085a 0xed436c87a30a62 0x37e0d084d9006e 0x1c220bdc59b0e7d)))) (q (q (q (w 0x43c2cd834d01da 0x37c0bd82710566 0x136401a83b5008e 0x68401b829f0342) (w 0xf5c481809681bf 0x1c9c298842d02e6 0x3b63468843025a 0x43e213805f0f69)) (q (w 0x43c3b6803f0e11 0x10e4303808d0cd6 0x1a34298884301da 0x10b426c80370e4e) (w 0x68401a84430b0a 0x19b201fc04701be 0x3c2046c45f0146 0x1a24051c2450666))) (q (q (w 0x159c337808d0b4e 0x111c1b0802f09b2 0x11c06f81a1006a 0x25bc2be408d807e) (w 0xf5c1ed814f00ea 0xd2076c173118e 0x28e0d0802f0146 0x3b405181030af9)) (q (w 0x110c216802f011a 0x11c06f81a1006a 0x1d426e408d807e 0x1d60b983d707b6) (w 0x23403a80a309b9 0x10b406f8443007e 0x6840238035006e 0x1d606286e0807f))))) (q (q (q (q (w 0x1bd2046c0110c75 0xdc0b988c702b2 0xd4216803f005e 0x111406e40a38342) (w 0x31406e40df8772 0x10b406f80a30872 0x37601f81a1006a 0x173a06fc0c5007d)) (q (w 0x28c076c3e907e2 0xd402380dd0b36 0x3b437040a38342 0x37c2cd80a30872) (w 0xd402380dd085a 0x22c0b940a38342 0x10fc221832f01e6 0xd4023803f0146))) (q (q (w 0x20401781a1006e 0xbc03e8674805f 0x644262894c806b 0xfe0598726806f) (w 0x11e1f583e90745 0x1a42040c0c71075 0x1a32045c137025e 0x51c14740a3807e)) (q (w 0x13fc23a40dd8296 0x44206fc4cf02ca 0xd643df81290112 0xdba044c5630cfa) (w 0x188a076c10b02fe 0x19e2081c0070022 0x1b12087c7130166 0xac401a40898112)))) (q (w 0x2f434641298566 0x566060873c825f 0x174331417b8d1a 0xf41d3876c82fb) (w 0x1b1409680d1127a 0x5fe017870f088a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262472003637472702251283972102),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,810728206269186100),(13,7969840204543939518597),(14,77076031591943567811354786),(18,8412539555860442243225),(23,8121024553),(25,71335072983974559677186180),(26,92369178271848),(27,9408924972108949676201),(28,270245118056210477),(31,16912908313),(33,4685981958661636603942),(35,57180980633673),(38,454896551270432809),(42,12839402305194807296028),(43,62871559003799854209179781),(50,9961593115210722435078),(57,58279351214109),(58,38085074455495893286748215),(59,477421697440653318),(60,9408979013654069641373),(61,88520953937948),(62,92367097757721),(64,27447975989),(68,5172638437813148004447793827749918),(69,106113676853276),(70,9298140911131769749636),(71,122106193763040056371306546),(72,58279351017501),(73,1134976378954219544),(74,8412688185644268560537),(75,76776087132423652850958360),(78,4169441599399840317468),(79,98967322140813),(80,8781695141208258961583),(81,16912908440),(82,243215822368210948),(84,42208100642526010571310295726876237979),(93,234202575396716548),(108,828755250907390085),(109,7969898764534040232089),(110,12349513891),(111,1085493417432424617),(112,17114824768),(118,3914970575181383483416618820960415),(119,32040002527463191009796102),(120,35738289045533),(121,4362584093),(122,110513267925145),(128,905324142563418265),(129,8043708269822064246824),(130,102266259734690),(131,57179973951493),(132,76473302878739515617616004),(133,869299742987010207),(134,628940642424331266672850886798),(135,100067638968374),(138,1040435979876753580),(143,1139514621251829917),(145,851279847053607069),(146,76171182117838041390874820),(148,833266548525178984),(151,16912678943),(152,972888031773327513),(153,105015844151461),(158,9335097462319832539309),(159,1148522920622260386),(160,75564874335441879613825181),(161,8855504633849214927005),(162,20106683061891808219438721469778173956),(169,1139514621721690274),(170,112163609419913),(172,16912924697),(174,10773132750418941878276),(175,30225359338372845508296710),(176,76775866208405513500532898),(184,9408668240540568223906),(185,477431043759636508),(186,1026919682631049348),(189,16912924824),(190,7379458821942680289296),(191,76169115726658033542750287),(192,119860794826887),(193,10846928735012546469894),(194,10847144907794660253702),(195,9335115446478148223133),(199,70124486763719268796407943),(201,70126220762165797121491079),(205,609136625549358428175966994566),(206,67101360454355163181957273),(207,477901681466873220910678270105),(209,1040433780048076967),(211,57179772624901),(218,130305551278212),(219,727945316943233637798138675225),(220,12953501750),(222,139101106847808),(223,17114005528),(236,815244451958169745),(238,17114136616),(240,1139514621720789020),(241,905324691513925785),(247,9298028307394639347742),(258,130303739035805),(273,1107986675685302447),(276,8523726939),(282,35737282273297),(298,8523251547150365376678),(299,62870525954606529082695816),(305,57181383442437),(311,2140065535520910917636),(318,139101106733120),(325,8449455565305607004329),(334,572008833883758630),(335,12080627764),(337,104465954168998),(358,833231906056503320),(359,833265441161150488),(368,9297974220761556500510),(373,9298023808193998979227),(374,9076816013242291151026),(375,27447574532),(378,1108009767241474203),(387,16979574848),(389,1031430430090764457),(393,869298644079460514),(400,76169411045734638519992476),(401,623994626029937018011582275740),(404,14610298723676822274079),(405,876608),(412,69825297080351),(417,17614380569784210477798102580003635204),(418,9076667380160534036652),(422,76776124413265903276703772),(423,495453140528439366),(430,115460868882579),(440,887298196832829572),(441,896305396087570564),(442,14631461010),(443,124804368744580),(448,112163609419908),(461,113263121064070),(462,999917878022242449),(473,3763487111394866806788),(474,10201579544),(475,508942496182009897),(479,98532140181454153239117830),(481,110513267933337),(482,1837526928123871308),(484,123315119551120140694773822),(485,932334193106534532),(487,23354531868),(488,17114251318),(489,131951596798007),(505,69826572312649),(506,1144046262788169902),(527,1144046262788145326),(557,222108194734179),(562,219909506646068),(565,828755250907390087),(578,1085494517279432839),(584,1031423831812808851),(588,27447730180),(616,1121531562515046584),(622,139100301426740),(623,224307687710798),(629,140198202441756),(630,12080119860),(631,139098422378520),(632,1974398),(642,1080994217999302828),(643,1135039063399170220),(646,4169459613797343305745),(650,13503521126143398363182),(652,13503584176538181550126),(655,4990047236500344252625270697410694),(656,9408884439714182586569),(660,136901949841589),(663,571992890025435165),(672,74357498236005667703144583),(696,32040334672454705393745924),(700,1148555905367113890),(702,139100435644470),(728,26105397252),(729,846764701547470995),(730,26373832708),(731,26642268164),(732,11274813480),(734,27179139076),(735,3318039),(737,9224412492627606724791),(746,833250047998459944),(747,3350807),(760,3285287),(762,3350823),(764,1783483730447679532),(765,1769946543018115123),(766,1819512527466643500),(769,12953255960),(770,1769972933713313868),(780,224307217989731),(782,3318087),(785,756685010740740136),(788,3285359),(793,10201071640),(794,900800198816596040),(796,864771401797632064),(797,138548264091780),(798,1143994578694602878),(800,504463087689646129),(802,1139511323186667673),(803,1080944183911415920),(804,819735405523927094),(806,684627416702812184),(809,468429890610700329),(810,864779649409351708),(830,824251651280019591),(835,14905541226988472623148),(850,2089072),(855,110511590154385),(870,495453140528414793),(872,495453140528439369),(874,9408979012556504359090),(876,9297726496392966553624),(878,846776247694729369),(880,38085074455495893286748190),(882,13503584176538181550119),(883,57177826205701),(884,1080989268317249641),(886,77078245480481981489201327),(888,631419243840446821342454792354),(890,30240059654148),(895,1134992872366907445),(897,74357498236005667501957255),(900,58279351001094),(907,1117012568181407864),(918,8560329705973257527462),(921,8855473083358559150134),(928,8560329705973257527465),(938,455617247499249269109257183326),(940,571992890830749727),(941,1116972980930379896),(942,8892303531561723437192),(943,571992890360979485),(947,38387305905888253901783068),(978,846777897163497605),(979,108313439240333),(981,1071984270166614182),(982,572024230469492798),(983,833265447134494760),(984,2039872),(986,972878685253345416),(988,119307280253000),(989,119305065267224),(990,12080578612),(991,1148519072331612319),(992,833250047998476328),(994,1144033612632408136),(995,833250051756556328),(997,572024229194113079),(998,243210874163085316),(999,135802304004277),(1000,30239925592079),(1001,8191070527389791625358),(1002,1139548158437064845),(1003,8818543570815791923359),(1004,1035937877538168884),(1005,855785096552456327),(1006,8855473082259450224692),(1007,833250047327371304),(1008,6825997952930667626524),(1009,9076843046387410083975),(1010,833250050884157480),(1011,833258850064728118),(1012,8855464059666629992472),(1013,1139511873076895901),(1014,855785096552505513),(1015,1044936279962443912),(1017,972888031169290385),(1019,869295344739205279),(1022,9335097462319832735940),(1023,9335097462319832735908),(1024,34088551882790),(1028,571992890495377446),(1029,12080873497),(1030,8191210155471317229725),(1031,131953610063903),(1032,846777347407683748),(1034,136901480063140),(1035,103366375415977),(1036,69827176177695),(1037,138001327235236),(1038,4169419059958408093734),(1039,131951865233433),(1040,101167217918125),(1041,1121499673590669476),(1043,9335097462319832473764),(1045,8523260544995784310824),(1047,100066027552793),(1050,3911115110478942248964),(1051,9076694401758298259591),(1052,1144046262788087982),(1053,27447959558),(1057,139654889455711),(1058,3763342978612457422852),(1059,1135008822264774680),(1060,9076843046387409870919),(1061,846779545021571229),(1062,1022420481855627428),(1063,77077581330140232613699719),(1064,508963937396596744),(1065,508942496181780497),(1067,1080989263015518249),(1068,7416383839136319127688),(1069,131953610440816),(1070,8191210148874247463057),(1071,62870636594538024132477063),(1072,1031425481885761669),(1075,1040435979876753589),(1076,4685765761686575513631),(1077,101167352037439),(1079,16644972664),(1080,1080943079768596521),(1081,8191183131675536392351),(1084,8855464075059792781364),(1085,8855464076159304409142),(1088,9076870067985376010409),(1090,8892375604550803497161),(1091,6912983113),(1093,1080973869852729385),(1094,1135039062794510441),(1095,16912924830),(1096,125355601207437),(1097,1080990362527146085),(1098,1135032463845695593),(1099,4464621031974131736593),(1104,617050326775963684),(1105,981897982156210240),(1106,69822679752751),(1111,4685981960860727042128),(1113,74960485212607560323203224),(1115,57181517684772),(1119,106115557138460),(1120,139101174423733),(1123,57181383270436),(1124,8523702366),(1126,69825297129531),(1128,57181383442509),(1129,108312969494662),(1130,9076838520244908998831),(1132,106115557138606),(1133,8781690621112601616550),(1136,8523472969),(1137,74357830281905344559374511),(1142,103366442524835),(1144,1080983771162443888),(1146,101167217917989),(1147,74355948497810652570968233),(1149,8855464068462723014696),(1150,572019281996005438),(1151,8892375604550803300525),(1152,8855193826645483528232),(1153,6789122479185113776201),(1154,8449433044008532385925),(1155,74357719601440902302261449),(1156,8191286718315256610975),(1157,1031427680908943513),(1159,1139548160047816892),(1160,972888031102181521),(1161,118759605133465),(1162,9335137996365948010660),(1163,1040432681274720425),(1164,292768063861006353),(1165,508942496181755921),(1166,67076786413621),(1168,1044962122512498852),(1169,972891882614161567),(1170,571992890830938160),(1171,9187586561223779877033),(1174,972888031169290375),(1179,1071983720276615337),(1180,113263121064073),(1182,905324691513933977),(1183,14647174191377277050886),(1184,810740302977540228),(1185,1148518522240155807),(1186,463904850171043881),(1187,125906363785385),(1191,71335183677961894102401192),(1194,1040457421293019305),(1197,981897982155882520),(1199,1080990362527146057),(1204,74356059178275094828277929),(1209,905323042246492313),(1210,855784545857093785),(1217,828762948495548575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a320d2c4c11241 0x3404641a98182 0x109c0984007800e 0x57c0f48364811b) (w 0xbfc2fe4131850e 0x109c06b41ab85f6 0xdc3c240d780c6 0x1d720d6c3850712)) (q (w 0x242a0d7c42700c6 0x18c3da41b3863a 0x1a440f1869e8397 0x1a240598722839b) (w 0x19b405b8676839f 0x2cc34041d19016 0x1ac28241d58e36 0x1a607e858300d2))) (q (q (w 0x75e2b0835b0dd9 0x1da40f2c2bb1279 0x214c32b41ed8e16 0x7c608981350272) (w 0x19c035800d0c91 0x30433640678cbe 0x166c0bd41f38d36 0x32c2cd86d883eb)) (q (w 0x25cc3b641f983ea 0x6cc03c41ff8e1e 0xea42cd81fe80f3 0x1b841eb86f5002e) (w 0x1ec0fc842d005e 0x16c31141b383ea 0x109c22a80d30302 0xb1403c817e8303)))) (q (q (q (w 0x1aaa03cc02f03ba 0x6cc03c81f98b36 0x5fa03cc1f500f6 0xbc0ee82c50b36) (w 0x10b403c84390dc2 0x5a40d2407983ea 0x1e406283d082ff 0x48c09f88f680f3)) (q (w 0x1b120d9c8170632 0xed42cd80bd0f7e 0x24a0fac12904e2 0x7d42cd80cb052a) (w 0x166c393407980f2 0x1f6203cc07903eb 0x1c22100c38512aa 0x412104c3a30716))) (q (q (w 0x1c3a105c25104b2 0x32c38788470112 0x272044c6c50242 0x20ec31b420d8492) (w 0x18c2107c42d0892 0x31c10783cf0102 0x49c09b86b68423 0x1e405983b4826f)) (q (w 0x3842ce81bc8427 0x6f605b807881c3 0x7e210bc13b0ca9 0xb4107421b826a) (w 0xb602383a90746 0x1c04107c4270739 0x166c044421f8cb6 0x8962cd876c8113))))) (q (q (q (q (w 0x166c0d6820d0f35 0xea42da85c7008a 0x24f411280c30746 0xf5c05c81dd0576) (w 0xf44044844502e6 0x32c216843d005e 0x1e410980e10436 0x842044c1bd03f2)) (q (w 0x2dc03c8089018a 0x5a4408407980f2 0xd541a881048113 0x1f1406d876e835b) (w 0x6f618387a281b7 0x4a403c87eb0f45 0x84c05786ac8427 0x84e03c868f0e7e))) (q (q (w 0x1a3c10980b30e51 0x244370421380f2 0x1e8c1a68439085a 0x54a048c0790426) (w 0x5dc044897506aa 0x1bdc1a784870ef6 0xfac1f884450d8e 0x9c415d89170f0e)) (q (w 0x24439f802f0e22 0x24603c87a30426 0x1ca409a80b70d59 0x86e03c82130122) (w 0x240a016c02d01b5 0xaec0b980db07ae 0x1ca421680b70e7e 0xbc38882130122)))) (q (q (q (w 0xb206dc21b00f2 0xfa410d873f0576 0x24439480db088a 0x1e401787110426) (w 0x155c0b48068805b 0x24618e828d0526 0xb403c80c10d1d 0x4b406286c681b7)) (q (w 0x84e03c80db005a 0x1a42c183e300e1 0xa4c2ab81630b4e 0x1e9436e890b01fa) (w 0x1d2034c2c5063a 0x1a43568439085a 0x1c443d1821301b6 0x1d60168079005e))) (q (q (w 0x72e3e281cb0edd 0x1d422286c7008e 0x1e40178711058a 0x2dc108404781b6) (w 0xb40238729018a 0xb04395402d80f2 0xadc38a40478252 0x1f32023c0470e26)) (q (w 0x4fc00e40758172 0x1e6073819c803b 0xee0c580830075 0x19e206dc2050b05) (w 0x38c0ce418b905e 0x166c09786c4840b 0xa7c1e882710f7e 0xa7c09483d0825f)))))) (q (q (q (q (q (w 0x3041da412f825e 0x113c102412f825e 0x1642d0885b0c8e 0x13ac06e80d1009e) (w 0x84e13c80128423 0x16402780e30025 0x4e36780d1033a 0x4bc2cd80cb0125)) (q (w 0x214438482108127 0x7fc335803d070e 0x77416281d901a2 0x166c447812d005e) (w 0x24c14a80c70846 0x24e0fa802d025e 0x4be17f815b050d 0x57e0af82fb0bf9))) (q (q (w 0x6fa0fac4050a19 0x245a0dfc0930166 0x8fc194421184f2 0x86e08b836d06ce) (w 0x196c09a84270fe5 0x195a112c6970e02 0x46a118c1350272 0xdc35340998132)) (q (w 0xca41c481f10d46 0x7406b81e70d3e 0x4d43f0869b0d2a 0x6ac10d401d870a) (w 0x166c3358037846a 0xf4415d80d100ba 0xbc3e681dd003a 0x2e42db85bd016e)))) (q (q (q (w 0x1bc200ec0cb0062 0x4140d181d70aa6 0x1b94196880083af 0x95c0eb41f18a32) (w 0x34c229819d01ca 0x1a940fa866b00ba 0x113c046876d0de6 0xe241c3878503e2)) (q (w 0xa541c2888f0eda 0xc9c400405d811a 0x1720ebc1850bfa 0xc441d864b0b36) (w 0x31403d802f03ba 0xb40708423003a 0x7e40df8093016e 0x40a00ec093016e))) (q (q (w 0x24f43b6400d801a 0x6f202ec0cb108e 0x1fac3564093803a 0x1ca409487a3015e) (w 0x2cc00e80c10e7e 0x245a070c01d0d1e 0x72c388410384e2 0x31436380e1005e)) (q (w 0x48403441bd803a 0x6f41c387090d5a 0x31c06286c70846 0x1c4407082c5005a) (w 0x6f600e87a3005e 0x53c08188b70f0d 0x9c44a3828f0ef6 0x38416281bd0e7e))))) (q (q (q (q (w 0x6f6017801d0e22 0x484017808d0e21 0x1ab407080c50d8e 0x740de8729016e) (w 0xcb411b836a8243 0x152422d812f03ae 0xea420183c5085e 0x9ac0fa811b008a)) (q (w 0x47c42581048237 0x1e720dfc207025f 0x7c43d185a70236 0x4843b78389070e) (w 0x384065802f018a 0x20ec32585bd016e 0x16d42f685e10b8e 0x24c21180310172))) (q (q (w 0x740de8729005a 0x1e1c108863c8127 0x19f4068838900b2 0xaec06b81350ede) (w 0x2dc35680930e7e 0x108c070802f0e22 0xb400e81bd0e52 0x245c2ac8740803b)) (q (w 0x16e2049c4cb005b 0x155c3ea40e1805e 0xa34048816300e2 0x2463d2829301fa) (w 0x3b208dc19104a9 0x210a076c0fb01ca 0x1aaa090c0ed0b52 0x51c0b181210b52)))) (q (q (q (w 0x22e45f808b0526 0x22e04580af0c05 0x4dc090c5a70121 0x1d4405781e10d3a) (w 0xd12045c08b0cf6 0x58c2d4873d04e2 0x7ba09bc2930f9e 0xc5c46c873d0312)) (q (w 0x161404541bd826e 0x22e070801d088e 0x1b5c40b898302a5 0x54c0d687ec8397) (w 0x22e04584ec83af 0x13b401780c1059d 0x22e070808b008e 0x10a0eec0c10c05))) (q (q (w 0x1b1417087f702ee 0x6e42d785a90f36 0x10e04580e1003a 0x77402180bd0c05) (w 0x22e17b81048087 0x1ada0dcc20b038d 0x1cac3a881cb017a 0x10c33d80c1008e)) (q (w 0x822021c4ed01c2 0x974355866b080a 0x16bc0cf80ed0f36 0x24f42d4876d1086) (w 0x1614149814702c6 0x11e00e813b0886 0x6f40238073117d 0x38400e84470886))))))) (q (q (q (q (q (q (w 0x11e01780430baa 0xa340b382750c71 0x1cc0f040ed8526 0x11ac0e5872b01da) (w 0x111c35b812d0886 0x3840238751003a 0x13b4021802f0baa 0x59e09d8042808f)) (q (w 0x42c14981bb06dd 0x58c0a3888f01a2 0x4dc14a85a90526 0x4de1a487ec8217) (w 0xf43cd88510cd5 0x223c06885af03b2 0xc5c46c81ff026e 0xbc2ea81670216))) (q (q (w 0x1ada085c0e10086 0x205c395812d018a 0x108c03b8742826f 0x1adc0b3c0c301ae) (w 0x1d4409b81e1025a 0xbc02185d501c2 0x3b209bc10b008e 0x1cc39540ed88d6)) (q (w 0x59c35b81cb11c2 0x1d4407681e1003a 0xbc2ea893d0e86 0x10c023810b026e) (w 0x612021c4ed01c2 0xf41d24047842a 0x3d4380842101a2 0xd422386b1025a)))) (q (q (q (w 0x24b2039c02f003a 0x5c1d240e1884e 0x42e096820481db 0x46442985a70e15) (w 0x16c311810b0d2e 0x1abc07080d30cb6 0x42e09686cb084e 0xe8c38483d702e5)) (q (w 0x1c3c0858701026f 0x110c21f843d006a 0xbc00e84470d62 0x1f7c1978421018e) (w 0xbc00e804300e6 0x1d643584073806a 0x1c041e180f50226 0xbe42b287050712))) (q (q (w 0x1bec138828d02c2 0x1b2c1b085850fbe 0x1454201810681eb 0x16d430e864b0722) (w 0x17b42f985f50c0a 0xfb423f8215030a 0x1f2c2c8829d0ada 0x108c018802f065e)) (q (w 0x108c07a8107803a 0x10c017803500e6 0x2c41774073803a 0x1fc127885881eb) (w 0xc74090407f80c2 0x486457857c8217 0x1a3440b882103ad 0x1a8a0b3c2710ce6))))) (q (q (q (q (w 0x40c0cfc7850fd6 0x1de43f586a08377 0x59e0b3866e837b 0x5742be81e90139) (w 0x23a0e5c73d00aa 0x15f4148853304d2 0xf5c0e5873102d2 0xf142f3873d07b6)) (q (w 0xc742d885bd0c62 0x62c05880af01ea 0x19e405f873d0cf2 0x110c21f8073005e) (w 0xb6c2fd408f803a 0x16242c3854906ce 0x6dc1a784590bda 0x33405781bd033e))) (q (q (w 0x59c0948421005e 0x23c09489470206 0x7422380730086 0x14c01d810c811f) (w 0x256c3268085072a 0xe8c07380e30cfe 0xf541eb801501f6 0x5cc37a8127063a)) (q (w 0xd842c2870903e6 0x110c21f843d00e6 0x19bc0638421052a 0x304346801d088e) (w 0x1cba01dc08f0086 0x3c1024085927a 0xb14481408f8c6a 0x21432281cc819b)))) (q (q (q (w 0x5cc1eb80cd03fe 0x336162802f00f6 0xa61c580290749 0x1fb41aa80d70d71) (w 0xb1406e881702a6 0x1ad40968084821b 0x1c240148097021a 0x10fc2238585019a)) (q (w 0x1cc162801d0886 0x23a04bc03b0196 0x3440e686b9009e 0xb1405a807b127a) (w 0x1c2437a4015802a 0x3b606380ed021b 0x4320dbc0d70ec1 0x111c21e80c7002a))) (q (q (w 0x25c21080ed00e6 0x5600e84430076 0x116c28a852d08d1 0x8a42a483c90432) (w 0x17ec31483bb085e 0x175c2df80cd0752 0x5c00c85d10ba6 0x1cc3e680c9016a)) (q (w 0x108c1c48031119a 0x54065801d11c2 0xf5c1d440178086 0x2ec0d387668077) (w 0xc400b83350e12 0x32c00e88e10846 0x7fa00bc043002a 0x2d40e6807b0216)))))) (q (q (q (q (q (w 0x108c018802f0f9a 0x1cba04bc2c50196 0xb140db894701ae 0xf1413182ee816b) (w 0x16441f680b511a2 0x206419a85430ada 0x108c0188073012e 0x740218015002e)) (q (w 0x1cf4093810a802f 0x25e0dd86b50d36 0x15f4226885100cd 0xffc07380e308aa) (w 0xc741d480fb01fa 0x1a6c39e80cf024e 0x25c09486790d6a 0x19e2b3839f0856))) (q (q (w 0x19e434181290205 0xc43848066812f 0x108c1c48097017a 0x54039801d11c2) (w 0x19042314067802e 0x5143aa8459077e 0x9bc0de861f071a 0x2c405780f5033e)) (q (w 0x23344a381670206 0x234204bc4230062 0xf5c09040b588b2 0xf3c21d83b307b6) (w 0x9bc30f8631077e 0x1cf405880af01ea 0x2d43b340c98cf2 0xcd407786830d02)))) (q (q (q (w 0x251c0818097017a 0x233403980c90252 0x19c00b84230062 0x41c0218015003a) (w 0x4a00ac043002a 0x152009c6f90fbe 0x2554120871b02ba 0x13741c287d9013a)) (q (w 0xffc2f387270746 0x3d422a85b10c62 0x4c33b842b0162 0xa43848699024e) (w 0xbc37c8567073e 0x1acc221843d0e26 0x740218015088e 0x5e3ef81e28027))) (q (q (w 0x15c05381fd02e9 0x18420b88810386 0x19742b281910996 0x8bc12485090fba) (w 0x1374295809d0a66 0x1c9c0b983db07ae 0x19dc0e880af024e 0x10c0098719002e)) (q (w 0x10fc389802f0df2 0x7422386b30886 0x20e44404013802a 0x163a00bc56512aa) (w 0xa8c23383250a86 0x2ec0c8871b0032 0xe7c03b87d90402 0xc400a87130df2))))) (q (q (q (q (w 0x32c00e80130846 0x1c6200cc02f0fbe 0x1be43ef801901ae 0x124a00cc015005e) (w 0x8a42a4850908ae 0x15940c888350ada 0xe7c1d487d907ae 0x137202ac423070a)) (q (w 0x15c41ed83d7115e 0xf3c02a83b3077e 0x3d4137861f0c62 0x19dc05880af019e) (w 0xbc37c87270032 0xc446680150e26 0x7402180130846 0x66096808c8027))) (q (q (w 0x30407686770e32 0x41c35984430842 0x5437c8013018a 0x4e00e802f0086) (w 0x111c009802900e9 0x1e1200ac0cb003a 0x1a22021c7470b52 0x16a42d3867b041a)) (q (w 0x171c34683a9008a 0x2e400085b507ae 0xbc01480b3016e 0x15600e843f0026) (w 0x15202bc5a90e55 0x1640474015802a 0x24f40e686b901a2 0x2dc03d867d0576)))) (q (q (q (w 0x54223843d0026 0x9dc0dc4055803a 0x6440498917075e 0x2cc277406189aa) (w 0x75422b88d080cf 0x64426589370916 0x142428586830aca 0xf6c1eb80670a66)) (q (w 0x2dc33f868d02e6 0x10fc009827f0166 0x15400a801d0886 0x21410687c080ab) (w 0x197c20a8739016e 0x109c21e820f08aa 0x1ad4087812d0e5e 0x9fc017801500aa))) (q (q (w 0x5600e84470026 0x1f042d388970e15 0xea401e804501a2 0x137c1eb85c70e1e) (w 0xa441d80010b6a 0x67407381810e02 0x2dc05c8697040a 0x1b2c01a86b1025a)) (q (w 0x4c017801500fa 0x110c21f8447087a 0x20340824001803a 0x37c0824015835a) (w 0x6b408f80da8053 0x154c2ac82ad06aa 0x20e41aa87d680ab 0x2b2033c7410916)))))))) (q (q (q (q (q (q (q (w 0x24f431a869f01d2 0xa9c0a481050a9e 0x4ec3ed82a30fda 0x5f2039c13b010a) (w 0x8c41eb80d10752 0xcd401b83c9008a 0x10a042c0d70196 0x1cc3a140438322)) (q (w 0x41413b80430712 0x1fb42fc814903ce 0xaec192833d0546 0x1ce2d487428087) (w 0xf241eb83a900ba 0x34401e80590086 0xce42e38085042e 0x16d42de85b705de))) (q (q (w 0x2e401880d70f9a 0x740178423016e 0xaec06580010026 0x52c48b86e2807b) (w 0xb6262802c8087 0xea02bc08500ad 0xdc01dc3c9008a 0x1cbc02b87c1066a)) (q (w 0xbbc09a85c7011a 0x1a6c2da85bd0b6e 0x2dc05c80310f9a 0x4c00e802f0846) (w 0xf439e80cb0002 0xbfc289815e807b 0x23441d481310722 0x16441e4804507ae)))) (q (q (q (w 0xcd401b85450a86 0x18bc33d83cf1032 0xbbc2d485c70c36 0x16d42d885bd0b6e) (w 0x2e4018868d0f9a 0xbc21180b3016e 0xf40008013003a 0x16dc2de8036807b)) (q (w 0x21609a808c80af 0x171c01d408f8e5e 0x16f42da8335006e 0x2e441d80750b6e) (w 0xc403e8013003a 0x4017803d0846 0xde017803d0b72 0x2e403a80570449))) (q (q (w 0xd403e8013016e 0xdc00084230062 0xf42dc803d005e 0xf5c1d14001805e) (w 0x108409b4035878a 0x110c21f8001018e 0x2641b54037803a 0xee19788a50fa2)) (q (w 0x2d409882ff02bd 0x17b4024803b030a 0xf5c1ee85e30b8a 0x16dc2d885b50b7a) (w 0xcbc40480b902e6 0x10fc062826b016e 0x7406380370886 0xee0008013005e))))) (q (q (q (q (w 0x1ec04680730ed9 0xec024c0b7007b 0x400980c5006e 0x56c23440378196) (w 0x14542fc861909e6 0x8a419d83370a92 0x9ac0b983c90ada 0x11c2c840578c96)) (q (w 0x7ac01c40479002 0xcdc03285f90136 0xea402280470676 0x47402b83d707ba) (w 0x17342f185c50bda 0x2042db85b10b6a 0x314135802f0172 0x741c488e1020e))) (q (q (w 0x4c063842300ee 0xdc08380490002 0x400980c50196 0x30401d86328027) (w 0x41c319401d8002 0x4009801d0182 0x7601e86328027 0xbc03e803b0b71)) (q (w 0x41c2dc40378026 0x40178013006e 0x4e05b801c8003 0x16343be83250235) (w 0x138c27084e50d9a 0x438382710252 0xcbc195401d805e 0x427084e50b1a)))) (q (q (q (w 0x120c081877c806f 0x74c23285f10306 0x1c7c38384e309c2 0x78c34280bf0e6a) (w 0x13942c584470d7a 0x4a4017870709c2 0xdc39a801d0eca 0x1df200ec0010e3e)) (q (w 0x13840bb81910906 0x166c3c8403789c6 0x76000801d0f2a 0x166c3ca886b0b19) (w 0x1cd401b84e109ca 0x9ac01787910e0e 0x7427184e50a92 0x15943be40398002))) (q (q (w 0xc9421082ad0902 0x13842cd87950b1a 0x1cd43c8803704d2 0x1c1c271854904d6) (w 0x4272801d005e 0x162c4a187948077 0x1a1405e86bd0076 0x1cd401b80390fca)) (q (w 0x13942a4826904d6 0x438384e309c2 0x1bba000c01d005e 0x760a386cf102a) (w 0xbe26b84250ad1 0xde35480af0d15 0x9c43d085630365 0x4d421480d48073)))))) (q (q (q (q (q (w 0xf62cf87a28077 0x20e2022c0010f79 0x245c46d82a30456 0x1e8a024c1910126) (w 0x48c0c482a506ae 0x1fac01c855f051a 0x1e7a01cc2710002 0xd140b040579182)) (q (w 0xc4a032c2711042 0x23d445b407392d2 0x1e0c4a3877704e2 0x19203bc0010206) (w 0x9c42c282a90292 0xe2032c0770abe 0x760328001003a 0xc8201cc5ab0f35))) (q (q (w 0xaa40a4828d02a6 0x74032c5290446 0x9c41b080770abe 0x402b874e80ef) (w 0x1ce138807280af 0x9c402b855f00c9 0xd140b1882280cb 0xaa40a4806500e6)) (q (w 0x1dc00e80570abe 0x24e40e3401d84e2 0x41412c806100af 0x15a4115883907ee) (w 0xa8c26487ab0e82 0x157c15482770ab2 0x7600e804480c3 0x1c92032c165104d)))) (q (q (q (w 0x400e82bd0562 0x1ce2268716803b 0x92407b832f06d1 0x21bc3cc859b0f42) (w 0x1aa40ec86690232 0x304345812d00d2 0x1a6000879f0e76 0x1a2a03bc59b0f41)) (q (w 0x314361407d8182 0x1a603480010e76 0x1e7c03485a90e9d 0x1d6a034c01d0002) (w 0x24e23580d100b2 0x64a04bc8270209 0x213404b40998996 0x72410e81530516))) (q (q (w 0x18c2698097838a 0x244c447409b82d2 0x276034801d0852 0x272053c1b508dd) (w 0x1a204ec0690b4a 0x1fbc04b40698b4a 0x924434409782d2 0x27400e817a815b)) (q (w 0x2d62ae8926813b 0xa3a034c0690139 0x14c04c409d8aa2 0x9cc0b1810480a7) (w 0x1c9a04cc28d0526 0x1a439285a500d2 0x1f1c03e40698002 0xb1c00e873b0342))))) (q (q (q (q (w 0x76022800100d2 0x11627e837908e9 0x1eac1fb820b00ad 0x64448b802d04ee) (w 0x15e000879e805b 0xee05b803b0d55 0x72034c9130d89 0x2cc00e403b8076)) (q (w 0x15c01d868d00fb 0x1860c880608077 0xec15e82d102f5 0x4d4353403b80ae) (w 0x1a3202bc1cf03da 0x38c3ad40bb85a2 0x24c2288204817f 0x1a2c09386ef01aa))) (q (q (w 0x2dc35540938166 0x2dc04286a88193 0xa8c2ca87aa819b 0xdca067c191122e) (w 0x132406740d1906e 0x36e13c875a819f 0x5c074c3550559 0x142c36840ed8322)) (q (w 0x2dc04986a881df 0x36406d89168127 0x2dc35481350cfa 0x1e6407787830002) (w 0x742cd85a70f42 0x1a2c000876b0076 0x24c36140d98002 0x1cec000801d018a)))) (q (q (q (w 0x36600080d90127 0x5dc3d6832512e9 0xe2436684870a86 0x21cc00b87830a16) (w 0x1e642cd87a108a2 0x35409680010b4e 0x8ac15140db825a 0x1e0c0c88937002e)) (q (w 0x36c3618447110e 0x42cd85a70f42 0x24c000876b0d16 0x401d80d90eee) (w 0x19a418080ac8127 0x44c09a81390d52 0x740f186c3127a 0x169c3a780010f32))) (q (q (w 0x2b601d80010b52 0x1da06cc4d3109d 0x24c000803b015a 0xd2049c0010d16) (w 0x110c06384211076 0x11a01ac01d087e 0x2e42da85ed065e 0x23f400e80c70342)) (q (w 0x169c3cc8035065e 0x166c3d081a1059a 0x1a2c3b580930fce 0x7201ac03b0002) (w 0x43458035019a 0xd603c8716803b 0x3b200ec07d0039 0xe6c24940478aca))))))) (q (q (q (q (q (q (w 0x18615e806080f3 0xee01d85a50039 0x3f203ec8911035 0x861bd84710042) (w 0x24e236810908e1 0x2b61bd816f08e1 0x1b7a066c0c50cdd 0x53436584ad122a)) (q (w 0x23ea06dc495028e 0x222c38040ed90ae 0x1a5c25986a681df 0x1c44259879c81eb) (w 0x1b6c03187ee81ef 0x426291848a820f 0x42e33a84b30d11 0x43639184b30df1))) (q (q (w 0x44e38284b30f01 0x46e1bd816b0349 0x12cc0d080db0dd5 0x1dd424d877081b7) (w 0x4140d18108823b 0xde43fe41098ac2 0x156c20e88a30243 0xb3c04d412984f6)) (q (w 0x4de37e86d70cf6 0x1d3c00084a504f9 0x4a09dc5a90b4a 0xab2009c0c50166) (w 0xe5c115863904f2 0x255449b80170aca 0x1614009872b1056 0x1bf424d87470236)))) (q (q (q (w 0x1d3425887430966 0x18e2009c74f0002 0x36429081090252 0x4c3a985750ac2) (w 0x1d1c22e811b00ca 0x12c424d86fd0e86 0x1d142d3874d0966 0x125436b87150276)) (q (w 0x16942d4874f0002 0x4259827c8027 0x3662d285a90e9e 0x160404480c10e55) (w 0x5a409b845d08de 0x126c3a287430e8e 0x169c3a684a50962 0x125400980d90dfa))) (q (q (w 0x16942d4874f0002 0x22628e89068027 0x41206cc1410209 0x4a62a9857711c6) (w 0x4de07e801b1281 0x45209dc1770905 0x1a1c2c84141835a 0x51e0bc881c828b)) (q (w 0x31c2de81ab050d 0x51e0a3826b02ae 0x160c28181ad01b1 0x56e1c7842281b3) (w 0xab20aec44b11e1 0x5e4404413b8276 0x3a20afc5bd0356 0x6641cd40e9832e))))) (q (q (q (q (w 0x58e20f848b0912 0x253a0b2c4b5118d 0xca20b3c581063e 0xf920bac331127e) (w 0x14041bc841300d6 0x5de2d2807680d7 0x6c417f802b02e9 0x9141b6836b103a)) (q (w 0xd0a015c4a902ae 0x23540c34175850a 0x19a20bdc565035a 0x1e3401581170fe6) (w 0xae09a86c308ee 0x45e41381fd01f9 0x65c1fa8923083d 0x5f62b28489091e))) (q (q (w 0x34a08bc31f022d 0x112c22a405b80b6 0x1d6c1bc83ab0022 0xe5c1c9805b0126) (w 0x4b425f845d02fa 0x3641aa813a82fb 0x15342a9855908ae 0x38400d875a8277)) (q (w 0xbe407d802b01c6 0x2e43c68147026a 0x2dc35480b30d16 0x17c41387a68057) (w 0x24c07e80d3026e 0x117425f80218042 0x1c3417c802b0eee 0x1dac00985a70f32)))) (q (q (q (w 0x2cc34581350f76 0x169439280b70d52 0x17e45080d28057 0x1b0c049c33506c9) (w 0x2cc02f868a826f 0x1044206803480bf 0x10f422384550d86 0x1a2c09a805e806b)) (q (w 0x51e05b86a90166 0x6061b082d301a9 0x9140ab84a9028d 0x1ddc0be813682af) (w 0x914015818102ae 0x5dc2c2876b0e1a 0x1eec00985a70f32 0x1aa4059868b026a))) (q (q (w 0xae2d28725016e 0x56c2de868711f9 0x127c0a38151006a 0x1eec09a802b0f06) (w 0x2dc05c868b0d52 0x1e343b581770166 0x1e6412287250dde 0x169438680130b4e)) (q (w 0xd62b280e88057 0x1bc0fe806d0065 0x2ac21a83748067 0x2ae2b6881880df) (w 0xbda074c56b1031 0x4de13b85c300de 0x1d6c0cc8399091d 0xd40bd816300da)))))) (q (q (q (q (q (w 0x1bbc2c185530aae 0x5ca036c0e30aca 0x1b436181650156 0x1e3426d87770286) (w 0xfcc2c28285073e 0x1a2c09a80fb01fa 0x1c343cc82f90166 0x1b605b86a90026)) (q (w 0x11441aa89090e2d 0x1bbc2c180d90a02 0x4142bf80328157 0xce22e8557006a) (w 0x34c038804b0eb5 0x2ac28185010036 0x38c07380330b06 0x4d407d80fd0dde))) (q (q (w 0x6ac06185bc8067 0x160c2818105040e 0x1bc17a801305f2 0xbd401986c301d2) (w 0x1e342b2806d08ba 0x1bc05c839f0dde 0x2cc345813501f6 0x2dc354801305f2)) (q (w 0x1b6063815e8097 0x1cec02581750f05 0x9143c6817700da 0x1c3401584b50026) (w 0x1c9405c85a70f32 0x194c3bb404b8b4a 0x1b63cc870d096a 0xca049c2450125)))) (q (q (q (w 0xe7c07d806d01ca 0x16f40a24033826a 0x14241be8371004e 0x53c0a8849308e6) (w 0x1144069805f1272 0x112c22687170a02 0x15425a839f048a 0x1aa409a8565032e)) (q (w 0xd413c86ef016e 0x24c36180b30d16 0x9e009878d0172 0x21c041822d00f1) (w 0x44421e802680bf 0x65c02a806d00be 0xcc18f811f035a 0x4d41cf86ef0aca))) (q (q (w 0x2cc34580b70d52 0x1c343cc80930d86 0x249439d40278026 0x1e64122804b004e) (w 0x5dc386802b0b4e 0x9e2d287250026 0x40a019c2711209 0x1334022405f8562)) (q (w 0x1b615d818e808b 0x78a03cc139041d 0x130c04440878576 0x1d605980748113) (w 0x26a055c2bd019d 0x23b404c409b858a 0x30e06e81608133 0xb2048c31d0121))))) (q (q (q (q (w 0x153402a402d898a 0x33e46483c880ab 0x15206cc11f01b1 0x15940334055829a) (w 0x49c0c880550322 0x152c2ab82ac80ab 0x1ce225807280cf 0x221c3c185650185)) (q (w 0x15dc09b40e78566 0x4f40a981ad020a 0x12fc138845d006a 0x6b442e801481d3) (w 0x4f41d88472802b 0x4ec00a816d0a06 0x3a43c1850b093e 0x1cc22a831d0dde))) (q (q (w 0x3ea00ac41700d6 0xc7400d80e1017e 0x55200dc12d084e 0x5a40bf80970ffe) (w 0x12743bb878308ba 0x1ae1cf8495094e 0x1c62039c8490b21 0x1a8a05fc69f016e)) (q (w 0x194a070c71d016e 0x1c34015804b095e 0x16943bb85a50e4a 0x3f403e85828207) (w 0x1f62d3831d0286 0x4d436180bd0d15 0x40c2d2807d024e 0x3c619780f080fb)))) (q (q (q (w 0x94361844701cd 0x1aa408180f10e76 0x1e841b0807d006e 0x4c2d2870d048a) (w 0x25604a873a804b 0x1f401b80250f71 0x16942d387990b36 0x3c6078873a81cf)) (q (w 0x1dac080c2450202 0x1b0c0628094823f 0x40c012876b023e 0x1e8403e86a9006e) (w 0x1e642d4874f0b36 0x39c2d2870d0b4e 0x1f60528486804b 0x21cc04ac43d110d))) (q (q (w 0xa340a081530f06 0x1bbc15982711042 0x24c3cc40a581e2 0x4c02581770b4e) (w 0x1f2049c5a50e1a 0x24941c4870d096a 0x9c04987830a16 0x166c3d0802b0096)) (q (w 0x1c342d4874f048a 0x2cc05c85a70f32 0x1c2013c5a50e4a 0x65400a8067121e) (w 0x49c18e86ef035a 0xae060873a802b 0x3943ad8105002a 0x49c07d80fd01c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a00ac31d0dde 0x6b401a8111012a 0x20c01586ef04e2 0x38c072875b020a) (w 0x49c00a80fb0ed6 0x5b40b780bd0d86 0x1a2c01b831d1166 0x166c3d080250dde)) (q (w 0x169c3cc870d0b52 0x1bd200ac0270b4a 0x6c3b584b50dce 0x191439d80c50d86) (w 0x9c13f80eb002a 0x1e642d4874f048a 0x6e2d2870d0b4e 0x9638681010e9d))) (q (q (w 0x4b401280a50ed5 0x1d3c122859b0f42 0x169c3cc870d0b52 0x6c3548015004e) (w 0x14bc36140158b4a 0x1e8400d86a9002a 0x16a43a782450b36 0x16942d387990e1a)) (q (w 0x1a243f5881e802b 0x54c04c401b8e72 0x1aa4042876a804b 0x2cc3458015016e) (w 0x211440440278b4a 0x4bc10380c7006b 0x1e0c22e80650097 0x1e64253849d0eee)))) (q (q (q (w 0x68406286c30b4e 0x7424a80130dde 0x1aa409a80b90f1a 0x1a2c00a87e7016e) (w 0x1dc01385a50166 0x14941cd40278b4a 0x19f44aa8937002e 0x129c3bb873b0b36)) (q (w 0x1dac3cc849d0f06 0x31402586c280cf 0x19405c86ef0342 0x1ddc24e878308ba) (w 0x12543b58799094e 0x9c49e85a700ce 0x1a2c05b86a9026a 0x543c6801d0166))) (q (q (w 0x1dc2d287250026 0xac34540278b4a 0x540d087af0562 0x242015c0270b4a) (w 0x3142d386c3024e 0x169400a87eb0e76 0x1daa025c02b004e 0x169c3cc806b01ae)) (q (w 0x9c015804b006e 0x16943c68015003a 0x126c251870a802b 0x1b0425986b0803b) (w 0x222c48080ee804f 0xde06d86ca8057 0x2f408980e9004d 0x3b4085801d0056))))) (q (q (q (q (w 0x159c16b82d50b4e 0x401b801306c2 0x1254010404b802a 0x117405b80f5026a) (w 0xacc015810d084e 0x3b400e81130096 0x59c00a80010b4e 0xacc08680b701ea)) (q (w 0x44c22e804b092a 0x42d380ed003a 0x12cc39c4021802a 0x166c07b40678df6) (w 0x1ae00a80010b4e 0xc7407e86af00e1 0x21c448c4077825a 0x11340ae407d8cce))) (q (q (w 0x1e6259807d00f2 0x87a03ec40d1245 0x1f4006844b1236 0x1dc07a80790e16) (w 0x9c006c12d084e 0x19c035832f018a 0x8416980ad027a 0x44c1cf845d0242)) (q (w 0x169c076801d0056 0x424a85670096 0x8600a801306c2 0x1254050822b0229) (w 0x1cc211404b8002 0x362039c335088e 0xdc281857f0096 0x43405b80f50042)))) (q (q (q (w 0x3dc2b28073004e 0x44c076845d0b36 0x169c0098495003a 0x253a03bc0150002) (w 0x9c0938077022e 0x3dc24a856500e6 0x11742cd80b701ea 0x3b4086801d0226)) (q (w 0x542d380010026 0x42c09383c280ef 0x19c06280c1004e 0x43405b80f500ee) (w 0x42d3802b0042 0xd4409b4077802a 0x54c08280270aee 0xdc2b2804b00e6))) (q (q (w 0x117403b813d0042 0x169c076801d0226 0x4c0358001092a 0x340854037802a) (w 0xcbc06280270182 0x2b4035803700ce 0x11740908077027a 0x740158113073e)) (q (w 0x125400985a701da 0x6fa006c0150002 0x33433c401d824e 0xae1038034804f) (w 0xcbc13580c70261 0x1b7c2558106806f 0x12940de4067892a 0x47200dc2b10036)))))) (q (q (q (q (q (w 0x30443d406b9126 0x2bc14a801a80ef 0x1dc3f480b310f2 0x42d3800d0fd2) (w 0x1294360401b802a 0x1ba406281e30d76 0x156413b810880ef 0x1e60c8813f04aa)) (q (w 0x71c03381f70092 0x12540c882bb038a 0x4374806300d6 0x1bac25286de8093) (w 0x31403d808c80cf 0x2dc024887b0107 0x169c374800d10f2 0x12600d80150002))) (q (q (w 0x236c12a807710f5 0x7140e381330442 0xb1401281df031a 0x6c03180670092) (w 0x424a86e900d6 0x6e2d3800d002a 0x96391849b0e39 0x12c00b804300f1)) (q (w 0x19423b8001092a 0x54000849508ba 0x3415d801b0b4e 0x154039866e802f) (w 0x744059859b0d1e 0x11742d38001092a 0x5c211843d0aca 0x344aa83850026)))) (q (q (q (w 0x11a021c0150036 0x46c1cb85850426 0x2f438c829f0d66 0x10c39186770962) (w 0x540008955002e 0x5e00d85a7001a 0x384341813503c9 0x2dc02b849b0ec6)) (q (w 0x5c4af80250166 0x340d080150002 0xd43ce40178b4e 0x4bc0ef82070212) (w 0x73c36080c7026a 0x1bac40787390d4e 0x19423b85a70342 0x2dc0008495001a))) (q (q (w 0x4c00d845d002e 0x9a021c0b9002a 0x1a3c0638035003a 0x68408781d10ce6) (w 0x19423b8013002e 0x125400d800d08ba 0x2e405980150002 0x9e047869a803b)) (q (w 0x1dbc03d802b025d 0x31405f86b90db6 0x7401380c70106 0x3403284770342) (w 0x117400b80b7092a 0x12c405c80130036 0x166c00a80010086 0x1acc00c8676803b))))) (q (q (q (q (w 0x12c438c80c50182 0x400e87230e26 0x5400b85a7001a 0x73c04287688033) (w 0x20c341401d8d4e 0x126c00e40278ec6 0x1ccc05b80b3004e 0x400c895f004a)) (q (w 0x5400b85a7001a 0xdc40d18540802f 0x46c2a8827304ea 0x12c418e872f0522) (w 0x5a436987390316 0x125422e806502fe 0x5c1e98019928e 0x400685a70036))) (q (q (w 0x30400c401d802a 0x3400d80170b4e 0x1c2012c0150002 0x4bc18e80fd00fe) (w 0x3cc337866d024e 0x1ffc032832f018a 0x4c0b4849508ba 0x42d380170032)) (q (w 0x46c0128673002a 0xed433f800d0036 0x400e84b1004a 0x13c1b84013802a) (w 0xb1404b80dd00b2 0x12540bf80130922 0x6c00680150002 0xf4c3994013802e)))) (q (q (q (w 0x3400d8017128e 0x542d380130002 0x126c06086828033 0x5c4a387330032) (w 0x4c000800d0036 0x1d8a00cc0150b4e 0x41c04d87690936 0x4c4af8019058a)) (q (w 0x3400a8001092a 0x3600b801b0b4e 0x4e0c885650a3d 0x561bb83730e81) (w 0x5e19d81791001 0x11aa00cc2bb0421 0xb4405a401b8596 0x1eac11081c2803b))) (q (q (w 0xdc40d181050fc6 0x962a8827504e6 0xeda013c2c90e4d 0x1c3c01c80270dfe) (w 0xcbc01e402785a2 0x9e15f873d004e 0x52015c4bd08e1 0x6440e2806d00b2)) (q (w 0x18200ac0190576 0x3437940358156 0x10e24a8000807b 0x123c2448227083d) (w 0x126263819a808f 0x122025c00d0c75 0xbac07e40498aba 0x1174015405581f2))))))) (q (q (q (q (q (q (w 0xb0412f81c08057 0x16637f836480af 0x1862c280ff1085 0x184362812d08a9) (w 0x18620a8427087a 0xa54211803100e9 0x159422e80728063 0x128c0004065899a)) (q (w 0x18401880650f0a 0x12b400040318e1e 0xc638780310ef2 0x2a2030c00d0e4d) (w 0x14ec2c1406580de 0x1ae115841e80cf 0x8e01183e10701 0x1a039c0bb0e1d))) (q (q (w 0x1c0a03ac07d0896 0x122a03bc565072e 0xa34150813f00d6 0x1ae1388565026e) (w 0x65c050822b0559 0x221403540798aca 0xfdc17480110736 0x11742b2872d055a)) (q (w 0x76c007800904e2 0xa32004c41d0aaa 0x1ae13882e90542 0xe0428380890021) (w 0xa24238846f07be 0x159409b8867061e 0x15540ed800508ba 0x242454005883a)))) (q (q (q (w 0x11742b2800500d6 0x1417a835c800b 0xa42002c45d0aca 0x260b6846f0406) (w 0x1400480790209 0x16138845d001e 0x123c02381990795 0x11742b2886101a2)) (q (w 0xbb2007c00504e2 0xf34148810506ea 0x2b4237839b09fe 0x19a008c00302de) (w 0x1e420f81530252 0x664396848b0732 0x117409e82710aca 0x861588020808f))) (q (q (w 0x11c27d837108d9 0xf40108861001e 0x3e002827108ba 0xa44283830f0209) (w 0x11c4237837d0012 0x6641b9816f0022 0x122c24480a10292 0x14138845d0aca)) (q (w 0x1bc0a9808a8023 0x1b542ba8523027e 0x9c422e813d001e 0x1dc1c0400f8022) (w 0x494237816f11a6 0x156c1ba83c70a0e 0x9c422e85650af2 0x4428d800f000a))))) (q (q (q (q (w 0x9c422e80088043 0xe0429d846c8013 0xbc42ad8375078e 0x6643968839055a) (w 0x9c422e856500ee 0x1431d8011000a 0x240108105001e 0xdf429d8506800b)) (q (w 0x140b7847108de 0x24007801108ba 0x1601e827100f2 0x5c406140098086) (w 0x1e7a007c2711042 0x3400284bd0012 0x2604f83e4800b 0xc8c245818d0245))) (q (q (w 0x11740b4809d1216 0x6a008c4c5058a 0x374007401b8256 0x860a58024801f) (w 0x963b684a10f09 0x12a021c00d0d19 0x125c3bc40478236 0x1b402540678f0a)) (q (w 0xce019849102d2 0x1e6a023c053008d 0x4006870f0966 0x1e6c24d878480a7) (w 0x10c006815880d7 0x1540fd80fc8087 0x234029406d813e 0x5a4248804680df)))) (q (q (q (w 0x1ac0648727058a 0x40378135111a 0x10a023c053001a 0x34446806b000a) (w 0x11c00680a30002 0x18fc0588498808f 0x117c29581a10972 0x40238477073e)) (q (w 0xc2c0d1805680a7 0x15e22e88ff02d2 0x14c14782c50d19 0x5fc47f80ad0042) (w 0x424a800d02d2 0x223a010c45d008e 0x340468053825a 0x1be006868d00d7))) (q (q (w 0x3403780150d19 0x560008495007a 0x12a00cc01900d5 0x1dc037403d890a) (w 0x1254023803d0c9a 0x64346403d8002 0x540b5800d007a 0x13c4023401588ba)) (q (w 0x8401f80148033 0x240224015801a 0x16bc023400989fa 0x1d4401880a28043) (w 0x1c9c00a80470042 0x1152002c00d000a 0x109c03d802180ea 0x11c20a80a3016e)))))) (q (q (q (q (q (w 0xde400686c50e4e 0x240104031818a 0x28c05b842700f6 0xc43628727082a) (w 0x11c006873d018a 0x16ca004c005002a 0x4641b286ab05f2 0x1d44197824306d6)) (q (w 0x35448882c30cd6 0x1b12010c427025a 0x18ec0108031818a 0x6a4023800d090a) (w 0x54006870f0e7a 0x125422e80ad000a 0x1600c80090002 0x1d7c02e81350d55))) (q (q (w 0x16bc39386c50ea2 0xa541cf8033010e 0x564a380a28013 0x12542d087a30012) (w 0x1e14251870f008e 0x260068001000a 0x128c387806b0085 0x2400080050f0a)) (q (w 0x19c0004005801a 0x210a004c005001a 0x108c06985a1025a 0x109c03181af070a) (w 0x343468047001a 0x1de4256870e8033 0x400680190043 0x340104019800a)))) (q (q (q (w 0x28a002c0050002 0x34060873d00be 0x1400c80cb0012 0x3f409a868c800b) (w 0x12c43cd40098166 0x342d080198eda 0x29a010c0050002 0xce22e817f02d2)) (q (w 0x66000800d0031 0x3401682bb0029 0x2c00c800d0e7a 0x98420d885e8017) (w 0x13c355805500e2 0x28c05b812d0036 0xf141ea838101be 0x20430c891d0ada))) (q (q (w 0x117c001801911c2 0x1b14002876d0f22 0xcc23b80c5001a 0x2c00084950006) (w 0x8400687a3000a 0x125400680330e4e 0xe00180050002 0x2e3b684b70e1d)) (q (w 0x400680050006 0x14000800d112a 0x3444a80008007 0x14f40e44015800a) (w 0xcc008846f003e 0x15c22e817f02d2 0x3940144011858a 0x81c00480fb0046))))) (q (q (q (q (w 0x202401b818505f2 0x1b14096845f0ea2 0x17b405b86ab018a 0x31c25b80b90b6a) (w 0xc22e80130e7a 0x1c9c3b684770f46 0x54379800b0022 0x125400280210032)) (q (w 0x642d7800d0002 0x4c39e81a9000a 0x5422e80050016 0x340018001092a) (w 0x40068005004a 0xe09a80c88003 0x1e14002c49d0075 0x78c00e879b0eda))) (q (q (w 0x1c3c3c884290b56 0xe4002876c8013 0x157c01a802f0f0a 0x2434680c10e7a) (w 0x1638786f30f22 0x167c3b68843110d 0x157c01a802f0f0a 0x1c3c3798005111e)) (q (w 0x1cf40608072800b 0x163878005057a 0x10a403082c901a9 0x2e018812d0013) (w 0x1e8c19780cf0845 0x113400383d50b3e 0x31c17780310896 0x1e00580b9087a)))) (q (q (q (w 0x2e135804d0009 0x352003c0070351 0x12d442840118272 0x4e00280390082) (w 0xb2400980110cd5 0xfe41cd40118852 0x1943f187d30336 0x4e2ae845d097a)) (q (w 0x4c00ac9450f09 0x68405b80d30d56 0x1c9c2c2839f052a 0x1c3bc812d000a) (w 0x4406286c5065e 0x2a003c0c10d1a 0x1c2de80170356 0x4439380c70172))) (q (q (w 0x143c880c10d1a 0x1c21481a8800f 0x2e15f80d4800f 0x18ec06285b30d89) (w 0x1bfc02d80d300a2 0x10a43bc804d05f2 0x1db4001826b000a 0x1ec42cf87a3000e)) (q (w 0xeb4036802a8023 0x9c06980510092 0x157400884d108ba 0x16b421480050342) (w 0x1db4001829504fe 0x1ec42cf87a3000e 0x1ec4002832f002a 0x1a2001c59f0f46)))))))) (q (q (w 0x4d402c4007866a 0x1cf415f80070016 0x167c3d184290006 0x143d88039048a) (w 0x16b42af800e8007 0x14c00180610592 0x6a4001c0030012 0x1e15a800e800b)) (q (w 0x1a001c0030145 0x1cf42af80030b5a 0x43cf4003800a 0xd0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h34 h42 h43 h44 h58 h59 h62 h112 h122 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u46 := (R (R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58) u170 170)
  have u10 := (R (R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58) u170 170)
  have u110 := (R u46 Z2329 46)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R u85 Z1110 85),Z2017,Z3547⟩,⟨Z335,(R u10 Z1294 10),(R (R Z2615 u59 59) u179 179),Z3932⟩,⟨(R u11 Z725 11),Z1512,Z2796,Z4022⟩,⟨Z954,(R Z1760 u106 106),(R u128 Z3199 128),Z4150⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),(R u43 (R u11 Z2188 11) 43),Z3661⟩,⟨Z402,Z1372,Z2655,Z3953⟩,⟨Z804,Z1548,Z2849,Z4045⟩,⟨Z989,Z1825,(R u128 (R u112 Z3298 112) 128),Z4166⟩⟩,⟨⟨Z160,Z1197,(R u43 Z2395 43),Z3810⟩,⟨(R u43 (R u11 Z522 11) 43),Z1431,Z2677,Z3977⟩,⟨(R u21 (R u1 Z842 1) 21),Z1575,Z2908,Z4066⟩,⟨Z1037,(R u37 Z1880 37),Z3327,Z1037⟩⟩,⟨⟨Z186,Z1227,Z2548,Z3903⟩,⟨(R (R Z643 u5 5) u9 9),(R u21 Z1458 21),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨Z908,Z1606,(R u121 Z3036 121),Z4106⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),Z3470,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),(R Z2033 u48 48),Z3598⟩,⟨(R Z349 u69 69),Z1325,Z2641,Z3936⟩,⟨(R u11 Z741 11),(R Z1526 u62 62),Z2806,Z4029⟩,⟨Z967,(R u43 Z1773 43),Z3231,Z4154⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u85 Z1169 85),(R u112 Z2268 112),Z3670⟩,⟨(R u65 Z449 65),(R Z1391 u75 75),Z2660,Z3958⟩,⟨Z808,Z1556,Z2856,Z4049⟩,⟨Z1001,(R (R (R Z1844 u34 34) u44 44) u164 164),(R u128 (R u112 Z3306 112) 128),Z1001⟩⟩,⟨⟨Z165,Z1202,(R Z2406 u48 48),Z3823⟩,⟨(R u11 (R Z533 u9 9) 11),Z1436,Z2682,Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4073⟩,⟨Z1041,(R u101 Z1892 101),Z3375,Z1041⟩⟩,⟨⟨Z287,Z1235,(R (R (R Z2567 u34 34) u58 58) u178 178),Z3915⟩,⟨Z650,(R u85 Z1475 85),(R u101 (R u85 Z2742 85) 101),Z4009⟩,⟨Z924,(R (R Z1630 u64 64) u160 160),(R Z3102 u122 122),Z4110⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),Z3495,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),(R u112 Z2048 112),Z3604⟩,⟨Z364,(R (R Z1339 u74 74) u122 122),Z2645,Z3940⟩,⟨(R Z775 u75 75),Z1536,Z2823,Z4033⟩,⟨Z971,(R Z1788 u33 33),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4158 u62 62)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1187,(R u46 (R u37 Z2285 37) 46),Z3749⟩,⟨(R u42 (R u10 Z474 10) 42),Z1422,Z2664,Z3963⟩,⟨Z814,Z1561,Z2875,Z4057⟩,⟨(R (R Z1015 u28 28) u148 148),Z1858,Z3317,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z176,Z1215,(R u128 (R u112 Z2467 112) 128),Z3868⟩,⟨(R (R Z612 u74 74) u75 75),Z1440,Z2687,Z3985⟩,⟨Z894,Z1591,(R u121 Z2938 121),(R Z4077 u62 62)⟩,⟨(R u21 Z1050 21),(R u101 Z1901 101),Z3424,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1265 121),(R Z2591 u122 122),Z3920⟩,⟨(R u10 Z683 10),(R u85 Z1488 85),Z2765,(R Z4013 u62 62)⟩,⟨Z930,(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),Z4141⟩,⟨(R u21 Z1084 21),(R u37 Z1972 37),Z3503,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u21 Z1144 21),Z2056,Z3613⟩,⟨(R Z376 u136 136),(R u11 Z1355 11),Z2650,Z3944⟩,⟨Z791,Z1543,Z2832,Z4038⟩,⟨Z982,Z1810,(R u128 Z3292 128),Z4162⟩⟩,⟨⟨(R u65 Z130 65),Z1193,(R u46 (R u42 Z2347 42) 46),Z3769⟩,⟨(R u42 (R u10 Z479 10) 42),Z1426,Z2670,Z3969⟩,⟨(R u112 Z821 112),Z1569,(R (R Z2885 u64 64) u184 184),Z4061⟩,⟨Z1022,(R u37 Z1873 37),Z3322,Z1022⟩⟩,⟨⟨Z181,Z1221,(R u57 Z2490 57),Z3898⟩,⟨(R Z616 u75 75),(R u21 Z1449 21),Z2698,Z3993⟩,⟨Z899,Z1598,(R u121 Z2943 121),Z4096⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z3445,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u121 Z1277 121),Z2606,Z3924⟩,⟨(R (R Z719 u74 74) u110 110),Z1500,(R Z2778 u62 62),Z4017⟩,⟨Z941,Z1750,(R u121 Z3144 121),(R Z4146 u62 62)⟩,⟨(R u85 Z1105 85),(R u101 Z1997 101),Z3521,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2023,Z3555⟩,⟨Z343,(R u10 Z1296 10),(R (R Z2616 u59 59) u179 179),Z3933⟩,⟨(R u11 Z729 11),Z1514,Z2797,Z4026⟩,⟨Z957,(R Z1763 u106 106),(R (R Z3209 u110 110) u122 122),Z4151⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3663⟩,⟨Z403,(R Z1388 u75 75),Z2656,Z3954⟩,⟨Z805,Z1550,Z2850,Z4046⟩,⟨Z990,(R (R (R Z1839 u34 34) u44 44) u164 164),(R u128 (R u112 Z3300 112) 128),(R Z4167 u62 62)⟩⟩,⟨⟨Z161,Z1199,(R u43 Z2399 43),Z3817⟩,⟨(R u43 (R u11 Z530 11) 43),Z1432,Z2679,Z3978⟩,⟨(R u21 (R u1 Z847 1) 21),Z1579,(R u57 Z2923 57),Z4067⟩,⟨Z1038,(R u37 Z1885 37),Z3328,Z1038⟩⟩,⟨⟨Z187,Z1229,(R (R (R Z2562 u34 34) u58 58) u178 178),Z3906⟩,⟨Z645,(R u21 Z1462 21),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z920,(R (R Z1627 u28 28) u160 160),(R u121 Z3038 121),Z4107⟩,⟨(R u85 Z1073 85),(R u101 Z1941 101),Z3471,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R Z2035 u48 48),Z3601⟩,⟨Z354,(R Z1336 u122 122),Z2642,Z3937⟩,⟨(R Z748 u143 143),Z1527,Z2811,Z4030⟩,⟨Z968,(R u43 Z1774 43),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4155⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),(R (R Z2273 u106 106) u107 107),Z3694⟩,⟨(R u65 Z450 65),(R Z1392 u75 75),Z2661,(R Z3959 u62 62)⟩,⟨Z809,Z1557,Z2859,Z4050⟩,⟨(R (R Z1011 u28 28) u148 148),Z1845,(R u128 (R u112 Z3307 112) 128),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z172,Z1206,(R u112 Z2412 112),Z3825⟩,⟨Z565,Z1437,Z2683,Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),Z1585,(R u121 Z2935 121),Z4074⟩,⟨(R u21 Z1044 21),(R u101 Z1894 101),Z3384,(R u21 Z1044 21)⟩⟩,⟨⟨Z288,(R u57 Z1239 57),Z2586,(R Z3916 u62 62)⟩,⟨Z671,(R u85 Z1481 85),(R u101 (R u85 Z2745 85) 101),Z4010⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3105,Z4111⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z3496,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1141 21),Z2050,Z3606⟩,⟨Z370,(R (R Z1340 u74 74) u122 122),Z2646,Z3941⟩,⟨Z777,Z1537,Z2824,Z4034⟩,⟨Z972,Z1797,(R (R Z3237 u59 59) u191 191),(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z117 65),Z1188,(R u37 Z2290 37),Z3752⟩,⟨(R u42 (R u10 Z475 10) 42),Z1423,Z2665,Z3964⟩,⟨Z815,Z1562,(R (R Z2880 u64 64) u184 184),Z4058⟩,⟨Z1016,Z1866,Z3318,Z1016⟩⟩,⟨⟨Z177,Z1216,(R u128 (R u112 Z2478 112) 128),Z3871⟩,⟨(R (R Z613 u74 74) u75 75),Z1442,Z2689,Z3986⟩,⟨Z896,Z1592,(R u121 Z2939 121),Z4078⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),Z3427,(R u21 Z1052 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1268 121),(R Z2592 u122 122),Z3921⟩,⟨(R u46 (R u10 Z684 10) 46),(R u85 Z1490 85),Z2766,(R Z4014 u62 62)⟩,⟨Z932,(R u101 (R u65 Z1698 65) 101),(R Z3129 u62 62),Z4143⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),Z3505,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1154 u151 151),(R u112 Z2057 112),Z3644⟩,⟨(R Z377 u136 136),(R u11 Z1358 11),Z2652,Z3945⟩,⟨(R Z799 u48 48),Z1544,Z2837,Z4042⟩,⟨Z983,(R Z1813 u107 107),(R u128 (R u112 Z3293 112) 128),(R Z4163 u62 62)⟩⟩,⟨⟨(R Z139 u75 75),Z1194,(R (R (R u46 Z2353 46) u48 48) u62 62),Z3773⟩,⟨(R u10 (R Z480 u9 9) 10),Z1428,Z2674,Z3973⟩,⟨(R u112 Z822 112),Z1571,(R u128 Z2887 128),Z4062⟩,⟨Z1027,(R u37 Z1875 37),Z3323,Z1027⟩⟩,⟨⟨Z182,Z1222,(R Z2511 u33 33),Z3900⟩,⟨(R Z617 u74 74),(R u21 Z1452 21),Z2699,Z3994⟩,⟨Z901,Z1599,(R (R u121 Z2945 121) u122 122),Z4098⟩,⟨(R u85 Z1062 85),(R u46 (R u37 Z1913 37) 46),Z3446,(R u85 Z1062 85)⟩⟩,⟨⟨Z331,(R u121 Z1280 121),Z2607,Z3925⟩,⟨(R (R Z720 u74 74) u110 110),Z1501,Z2790,Z4018⟩,⟨Z943,Z1754,(R u121 Z3150 121),Z4147⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),Z3522,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),Z2030,Z3559⟩,⟨Z344,(R u10 Z1305 10),(R (R Z2618 u59 59) u179 179),Z3934⟩,⟨(R u11 Z730 11),(R Z1524 u62 62),Z2802,Z4027⟩,⟨Z959,Z1765,Z3211,(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R u112 Z2266 112),Z3665⟩,⟨Z404,Z1389,Z2658,Z3956⟩,⟨Z806,Z1553,Z2851,Z4047⟩,⟨Z992,(R (R (R Z1842 u34 34) u44 44) u164 164),(R u128 (R u112 Z3302 112) 128),Z992⟩⟩,⟨⟨Z162,Z1200,(R u43 Z2400 43),Z3821⟩,⟨(R u43 (R u11 Z531 11) 43),Z1434,Z2680,(R Z3979 u62 62)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1580,(R u57 Z2925 57),Z4071⟩,⟨Z1039,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3351,Z1039⟩⟩,⟨⟨(R Z272 u5 5),Z1230,(R (R Z2563 u58 58) u178 178),Z3913⟩,⟨Z647,(R u21 Z1467 21),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨Z922,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3040 121),Z4108⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1957 u110 110),Z3472,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1132 21),(R u112 Z2042 112),Z3602⟩,⟨Z359,(R (R Z1337 u74 74) u122 122),Z2643,(R Z3938 u62 62)⟩,⟨(R Z772 u75 75),Z1532,Z2814,Z4031⟩,⟨Z969,(R u43 Z1782 43),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4156⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),(R u46 (R u37 Z2278 37) 46),Z3696⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1393 u75 75),Z2662,Z3960⟩,⟨(R u112 Z810 112),Z1558,Z2862,Z4052⟩,⟨(R (R Z1013 u28 28) u148 148),Z1848,(R u128 (R u112 Z3309 112) 128),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z174,Z1213,(R u112 Z2417 112),Z3854⟩,⟨(R u11 (R u10 Z566 10) 11),Z1438,Z2685,Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),Z1586,(R u121 Z2936 121),Z4075⟩,⟨(R u21 Z1046 21),(R u101 Z1895 101),Z3385,(R u21 Z1046 21)⟩⟩,⟨⟨Z290,(R u57 Z1242 57),(R Z2588 u122 122),Z3918⟩,⟨(R u10 Z677 10),(R u85 Z1482 85),(R u101 (R u85 Z2746 85) 101),Z4011⟩,⟨Z927,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3117 57),(R Z4112 u62 62)⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),Z3500,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),(R u112 Z2054 112),Z3608⟩,⟨Z371,Z1341,Z2647,Z3942⟩,⟨Z780,Z1538,Z2829,Z4035⟩,⟨Z979,Z1798,(R u128 Z3246 128),Z4160⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R u101 Z2320 101),Z3756⟩,⟨(R u42 (R u10 Z477 10) 42),Z1424,Z2666,Z3965⟩,⟨(R u112 Z816 112),Z1563,(R (R Z2881 u64 64) u184 184),Z4059⟩,⟨Z1019,Z1867,Z3319,Z1019⟩⟩,⟨⟨Z178,Z1219,(R u112 (R Z2483 u110 110) 112),Z3872⟩,⟨(R (R Z614 u74 74) u75 75),Z1445,Z2692,Z3987⟩,⟨Z897,Z1596,(R u121 Z2940 121),Z4080⟩,⟨(R u21 Z1057 21),Z1905,Z3428,(R u21 Z1057 21)⟩⟩,⟨⟨Z308,(R u121 Z1271 121),(R Z2593 u122 122),Z3922⟩,⟨(R u46 (R u10 Z689 10) 46),(R u85 Z1493 85),(R Z2774 u62 62),Z4015⟩,⟨Z934,(R u101 (R u65 Z1703 65) 101),(R u121 Z3132 121),Z4144⟩,⟨(R Z1102 u150 150),(R u101 Z1987 101),Z3506,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R u121 Z2109 121),Z3649⟩,⟨(R Z379 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2653,Z3946⟩,⟨(R Z800 u48 48),Z1545,Z2838,Z4043⟩,⟨Z985,(R Z1817 u107 107),(R u128 Z3294 128),Z4164⟩⟩,⟨⟨Z141,Z1195,Z2382,Z3774⟩,⟨(R u43 (R u11 Z519 11) 43),Z1429,Z2675,Z3975⟩,⟨Z830,Z1573,Z2889,(R Z4063 u62 62)⟩,⟨Z1033,(R u37 Z1876 37),Z3325,Z1033⟩⟩,⟨⟨Z184,Z1225,(R u121 Z2516 121),Z3901⟩,⟨Z634,(R u21 Z1455 21),Z2700,Z4001⟩,⟨Z904,Z1601,(R u121 Z3027 121),(R Z4100 u62 62)⟩,⟨(R u85 Z1064 85),(R u46 (R u37 Z1914 37) 46),Z3447,(R u85 Z1064 85)⟩⟩,⟨⟨Z332,Z1282,Z2610,Z3927⟩,⟨(R (R Z723 u74 74) u110 110),Z1503,Z2791,Z4019⟩,⟨Z945,Z1757,Z3155,Z4148⟩,⟨(R u85 Z1108 85),Z2009,Z3524,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1129,(R Z2032 u48 48),Z3560⟩,⟨Z346,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),Z3935⟩,⟨(R u11 Z735 11),(R Z1525 u62 62),Z2803,Z4028⟩,⟨Z962,(R u43 Z1770 43),Z3225,Z4153⟩⟩,⟨⟨Z88,(R u85 Z1168 85),(R u112 Z2267 112),Z3668⟩,⟨Z405,(R Z1390 u75 75),Z2659,Z3957⟩,⟨(R u112 Z807 112),Z1554,Z2855,(R Z4048 u62 62)⟩,⟨Z995,(R (R Z1843 u44 44) u164 164),(R u128 (R u112 Z3304 112) 128),Z995⟩⟩,⟨⟨Z163,Z1201,(R u43 Z2401 43),Z3822⟩,⟨(R u43 (R u11 Z532 11) 43),Z1435,Z2681,Z3980⟩,⟨(R u85 (R u65 Z862 65) 85),Z1582,(R u57 Z2927 57),Z4072⟩,⟨Z1040,(R u101 Z1891 101),Z3352,Z1040⟩⟩,⟨⟨Z284,Z1232,(R (R (R Z2565 u34 34) u58 58) u178 178),Z3914⟩,⟨Z648,(R Z1470 u157 157),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z923,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3052,Z4109⟩,⟨Z1076,(R u37 Z1959 37),Z3488,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),(R u112 Z2046 112),Z3603⟩,⟨Z360,(R (R Z1338 u74 74) u122 122),Z2644,Z3939⟩,⟨(R Z773 u75 75),Z1533,Z2815,(R Z4032 u62 62)⟩,⟨Z970,(R u43 Z1785 43),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4157⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1182,(R u46 (R u37 Z2284 37) 46),Z3742⟩,⟨(R u42 (R u10 Z472 10) 42),Z1421,Z2663,Z3961⟩,⟨(R u112 Z813 112),Z1560,Z2869,Z4053⟩,⟨(R (R Z1014 u28 28) u148 148),Z1853,(R u128 (R u112 Z3310 112) 128),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z175,Z1214,(R u112 Z2418 112),Z3866⟩,⟨(R u11 (R u10 Z567 10) 11),Z1439,Z2686,Z3984⟩,⟨Z883,Z1587,(R u121 Z2937 121),Z4076⟩,⟨(R u21 Z1048 21),(R u101 Z1896 101),Z3412,(R u21 Z1048 21)⟩⟩,⟨⟨Z293,(R Z1256 u9 9),(R Z2589 u122 122),Z3919⟩,⟨(R u46 (R u10 Z678 10) 46),(R u85 Z1487 85),Z2753,Z4012⟩,⟨Z929,Z1653,(R u57 Z3118 57),Z4113⟩,⟨(R u21 Z1081 21),(R u37 Z1971 37),Z3501,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1143 21),(R u112 Z2055 112),Z3609⟩,⟨(R Z375 u136 136),(R u11 Z1353 11),Z2649,Z3943⟩,⟨Z785,Z1539,Z2830,Z4037⟩,⟨Z980,Z1801,Z3263,Z4161⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R u46 (R u42 Z2336 42) 46),Z3757⟩,⟨(R u42 (R u10 Z478 10) 42),Z1425,Z2667,Z3966⟩,⟨(R u112 Z819 112),Z1566,(R (R Z2884 u64 64) u184 184),Z4060⟩,⟨Z1021,Z1869,Z3321,Z1021⟩⟩,⟨⟨Z180,Z1220,Z2488,Z3896⟩,⟨(R (R Z615 u74 74) u75 75),Z1446,Z2693,Z3988⟩,⟨Z898,Z1597,(R u121 Z2941 121),Z4094⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u46 (R u37 Z1907 37) 46),Z3430,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z323 u5 5),(R u121 Z1274 121),Z2594,Z3923⟩,⟨(R u46 (R u10 Z690 10) 46),Z1496,(R Z2777 u62 62),Z4016⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4145⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),Z3519,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R (R Z2112 u106 106) u107 107),Z3651⟩,⟨Z401,Z1369,Z2654,Z3949⟩,⟨(R Z803 u48 48),Z1546,Z2839,Z4044⟩,⟨Z988,Z1818,(R u128 (R u112 Z3296 112) 128),(R Z4165 u62 62)⟩⟩,⟨⟨Z151,Z1196,(R u43 Z2394 43),Z3800⟩,⟨(R u43 (R u11 Z521 11) 43),Z1430,Z2676,Z3976⟩,⟨(R u21 (R u1 Z836 1) 21),Z1574,(R u128 Z2903 128),Z4064⟩,⟨Z1036,(R u37 Z1879 37),Z3326,Z1036⟩⟩,⟨⟨Z185,Z1226,Z2541,Z3902⟩,⟨(R (R Z640 u5 5) u9 9),(R u21 Z1456 21),(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨Z906,Z1603,(R u121 Z3029 121),Z4102⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),Z3469,(R u85 Z1066 85)⟩⟩,⟨⟨Z334,Z1288,Z2613,Z3928⟩,⟨Z724,Z1511,Z2792,Z4021⟩,⟨Z946,(R Z1759 u106 106),(R u128 Z3186 128),Z4149⟩,⟨(R u85 Z1109 85),Z2011,Z3525,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
