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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (lf 1368227) (lf 11658630518499585654812) (lf 62129454227529)) (node (node (lf 110510650499205) (lf 136350046027806) (lf 110510650499205) (lf 110510650499205)) (lf 101716168335497) (lf 598021) (lf 140203773452495)) (node (node (lf 1677893637) (lf 16912924726) (lf 1677893637) (lf 1677893637)) (lf 16040452263) (lf 5302181903) (lf 17114833137)) (node (lf 2213753419977885646860) (lf 828761849185206420) (lf 12913288357382577569822) (lf 3162419))) (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 9298023808194401697964) (lf 128108608430249)) (node (node (lf 95118293049477) (lf 15435874339) (lf 95118293049477) (lf 95118293049477)) (lf 876603) (lf 1035941177349128326) (lf 8188084274)) (node (node (lf 810733704834072708) (lf 1925315) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737416572945) (lf 12396576851988690042896) (lf 3195139)) (node (lf 6375612447) (lf 1107989974220161190) (lf 6913040483) (lf 3350935))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 56627600613383) (lf 96114251527134608856891438) (lf 1941739)) (node (node (lf 927837191354310790) (lf 105564391079976) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234853) (lf 876621) (lf 16577781943)) (node (node (lf 88520954912905) (lf 131956697071716) (lf 88520954912905) (lf 88520954912905)) (lf 8855301943827497320592) (lf 770118) (lf 3326223)) (node (lf 35736342749209) (lf 136902151184553) (lf 1892455) (lf 3342667))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (lf 8486285992611741450374) (lf 35738356260913) (lf 8855504637150434525356)) (node (node (lf 172051) (lf 126455917625396) (lf 172051) (lf 172051)) (lf 3288719399) (lf 6241787981) (lf 16980484317)) (node (node (lf 87421711769747) (lf 17046683755) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 6241869853) (lf 3309861)) (node (lf 106113677910169) (lf 4501284810151336230938) (lf 8781695141208057757862) (lf 3342691)))) (node (node (node (node (lf 286739) (lf 92368640737296) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 103916399665309) (lf 66528037642313)) (node (node (lf 92919001391241) (lf 11275624488) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 1459221259950292996) (lf 1974385)) (node (node (lf 3556941829) (lf 125357211287616) (lf 3556941829) (lf 3556941829)) (lf 8781505959783715618958) (lf 14027448519) (lf 2089201)) (node (lf 103914386186389) (lf 4228309043) (lf 14967087321) (lf 3309875))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 35738356244511) (lf 136904835899561)) (node (node (lf 25840603766799) (lf 1335403) (lf 25840603766799) (lf 25840603766799)) (lf 1925293) (lf 5436416009) (lf 2023603)) (node (node (lf 204807) (lf 17047249022) (lf 204807) (lf 204807)) (lf 91882494649641645491191824) (lf 14027448465) (lf 3293443)) (node (lf 4228112399) (lf 136901614297269) (lf 1876069) (lf 3293509))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 88859811120682653817520134) (lf 106115691372703) (lf 1941613)) (node (node (lf 26940249612297) (lf 126455112319016) (lf 26940249612297) (lf 26940249612297)) (lf 11879686309) (lf 1486246157188972620) (lf 2056315)) (node (node (lf 972865490711117960) (lf 15435915366) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691421747) (lf 136903761928345) (lf 3162391)) (node (lf 35736342732817) (lf 9150449853405433495704) (lf 56631493189671) (lf 3178845))) (node (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 292768064666468384) (lf 62129856897071)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 630797) (lf 69827243663455)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 33538661720085) (lf 14832853149) (lf 3227943)) (node (lf 88521223381137) (lf 16845889723) (lf 1908841) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 106115557138589) (lf 132506789404901)) (node (node (lf 7379454313395251101828) (lf 12215148598) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 4899528711) (lf 4169459615997977296944)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 16040714439) (lf 2072817)) (node (lf 8117288054694580748428) (lf 105015777091763) (lf 1827025) (lf 3277117))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 35738356146207) (lf 9150666052579048063144)) (node (node (lf 96216999387271) (lf 16643981347) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430754) (lf 1044953874766045382) (lf 1859795)) (node (node (lf 253959) (lf 15772221512) (lf 253959) (lf 253959)) (lf 106114751766697) (lf 16174948553) (lf 3178761)) (node (lf 999887088878043278) (lf 136901614297257) (lf 7047258149) (lf 3227975))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 140200551866551) (lf 13429734148749316948012)) (node (node (lf 2951695242168969035784) (lf 136350717116456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12684992677) (lf 1695939) (lf 13946306040904549089338)) (node (node (lf 7969822190145161560200) (lf 16913317990) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 92484965266054652776169490) (lf 8255152219) (lf 3293463)) (node (lf 10625612834976808796176) (lf 4094124083) (lf 468430992672604198) (lf 3293533))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277372936) (lf 35738289045536) (lf 69826438291503)) (node (node (lf 945853788618653843) (lf 13087719478) (lf 945853788618653843) (lf 945853788618653843)) (lf 7449600047) (lf 15906480269) (lf 69827176546398)) (node (lf 18143888236565) (lf 32988905898004) (lf 16980353181) (lf 3162411)) (node (lf 10805780625) (lf 1548349) (lf 57731273498665) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 139100905971885) (lf 132506789404873)) (node (node (lf 9887797121271134789636) (lf 13422362659) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876589) (lf 127007486189767) (lf 16175145137)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 62127843434569) (lf 2040001)) (node (lf 1302559) (lf 9076653869361651925158) (lf 1777873) (lf 3211583))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 69823216705567) (lf 893035)) (node (node (lf 113810124955783) (lf 17046683683) (lf 113810124955783) (lf 113810124955783)) (lf 3288702989) (lf 8560262142083443769480) (lf 16712130791)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 132503030800529) (lf 119860928987282) (lf 3244301)) (node (lf 999903581552459918) (lf 101716973658265) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 140200551768223) (lf 132507057823917)) (node (node (lf 7674638256168252850316) (lf 105565196386356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 1925339) (lf 17114816699)) (node (node (lf 10404224882845128286226) (lf 16643981419) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550856883) (lf 549490837760466970) (lf 3211553)) (node (lf 88521357631633) (lf 4228341787) (lf 131407277777063) (lf 3342687))) (node (node (node (lf 92919001325703) (lf 126454441230366) (lf 92919001325703) (lf 92919001325703)) (lf 128104447402149) (lf 1728707) (lf 110621361574202983892762670)) (node (node (lf 3556941843) (lf 12214689846) (lf 3556941843) (lf 3556941843)) (lf 12819243183) (lf 6376005711) (lf 572024230268092478)) (node (lf 33537319477269) (lf 101716973625493) (lf 6376087583) (lf 3309867)) (node (lf 319523) (lf 35738221977645) (lf 66527500755017) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 85771570872336) (lf 155653) (lf 155653)) (lf 1466531) (lf 11658617006051033448476) (lf 62129454227497)) (node (node (lf 92919001325701) (lf 16912728094) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160359) (lf 827469) (lf 140203773452463)) (node (node (lf 3556974613) (lf 139650191573046) (lf 3556974613) (lf 3556974613)) (lf 12819226767) (lf 7449862223) (lf 2089213)) (node (lf 3394471143134332141580) (lf 846776247694688404) (lf 14967070879) (lf 3195187))) (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 9298023808194401632412) (lf 132506789388489)) (node (node (lf 112711552966797) (lf 15436374118) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 1646665) (lf 2056439)) (node (node (lf 810733705035423876) (lf 16107724912) (lf 810733705035423876) (lf 810733705035423876)) (lf 62126769446953) (lf 12396716465226540220432) (lf 3227907)) (node (lf 52231030448159) (lf 106115288719541) (lf 13060772241828668530722) (lf 3178821))) (node (node (node (lf 4764803079) (lf 16912678936) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 96114251522628260181950494) (lf 1958123)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 4094009357) (lf 745551) (lf 1144050661371723958)) (node (node (lf 119307817394325) (lf 136354743648356) (lf 119307817394325) (lf 119307817394325)) (lf 8855301943827497287824) (lf 16711885001) (lf 3178773)) (node (lf 35736342749201) (lf 136902151184537) (lf 61029942616135) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 16912711708) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 35738356260897) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 12080472116) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 7315529805) (lf 16980484285)) (node (node (lf 102815008792731) (lf 17047576702) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834789) (lf 6241755165) (lf 3326245)) (node (lf 10805829785) (lf 12819341499) (lf 9076843046387410583718) (lf 3178861)))) (node (node (node (node (lf 1161947396767268868) (lf 98965710602256) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 55528357437477) (lf 139100906021045) (lf 66528037642281)) (node (node (lf 110511187435657) (lf 12080021539) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 1630279) (lf 62129856946225)) (node (node (lf 83417800140907063963435012) (lf 126456722931776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 16040730831) (lf 17114734785)) (node (lf 121506572230805) (lf 3691405351) (lf 1827037) (lf 3178813))) (node (node (node (lf 172037) (lf 92369177608216) (lf 172037) (lf 172037)) (lf 125905692565637) (lf 69823350956091) (lf 128108474212521)) (node (node (lf 9961593105863934074886) (lf 1925283) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 468418346611163144) (lf 2056419)) (node (node (lf 450585) (lf 125357748158536) (lf 450585) (lf 450585)) (lf 106114751783081) (lf 14027432137) (lf 3318163)) (node (lf 3468267126628559306766) (lf 106115288719529) (lf 7315693667) (lf 3342661))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (lf 88859811120685952352403462) (lf 140200686117047) (lf 62129722662989)) (node (node (lf 2951623176328392572936) (lf 11275165736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12685025453) (lf 1695949) (lf 8523833435)) (node (node (lf 972878685320454292) (lf 15772467302) (lf 972878685320454292) (lf 972878685320454292)) (lf 3959857203) (lf 136354006106264) (lf 3211543)) (node (lf 35736342700049) (lf 9150449853405299277976) (lf 61029808136231) (lf 3195229))) (node (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 35738289143856) (lf 69826572574799)) (node (node (lf 14161191059) (lf 16912908340) (lf 14161191059) (lf 14161191059)) (lf 3154436111) (lf 7315628109) (lf 69827243663423)) (node (node (lf 120409073901723) (lf 16913465464) (lf 120409073901723) (lf 120409073901723)) (lf 32988906012708) (lf 139103053766813) (lf 3260711)) (node (lf 10805813401) (lf 12550824091) (lf 62129454243941) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 139101174472885) (lf 136904835916005)) (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (lf 8560118009301034107016) (lf 6912860231) (lf 508967238012370992)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 13893165199) (lf 16980517057)) (node (lf 8117414157133615939732) (lf 101717107957927) (lf 1810649) (lf 3309885))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 69823350956079) (lf 9150666052579047833768)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 972891882211819656) (lf 1859763)) (node (node (lf 450591) (lf 131954818023496) (lf 450591) (lf 450591)) (lf 97318390276241) (lf 14027399313) (lf 3211529)) (node (lf 999903581619609754) (lf 136901614297241) (lf 7315693605) (lf 3293511))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 105015642808479) (lf 13429720636300764741676)) (node (node (lf 114908697059465) (lf 16912810024) (lf 114908697059465) (lf 114908697059465)) (lf 11611185293) (lf 1794255) (lf 17114833147)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 6241869851) (lf 3244315)) (node (lf 10625612834976808763408) (lf 4094124059) (lf 495453140528185382) (lf 3342685))) (node (node (node (lf 79791760605869319544422404) (lf 13087522846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 468400752277356552) (lf 35738154827808) (lf 110621361578709332567834702)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 7449468943) (lf 1062970472298815628) (lf 69827176546366)) (node (lf 15944730714125) (lf 99517816152213) (lf 139103053652125) (lf 3195179)) (node (lf 12953329817) (lf 35738222026805) (lf 66528037642343) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 88255274414894044026257412) (lf 139100905971869) (lf 132506789404841)) (node (node (lf 86321394720901) (lf 13423108168) (lf 86321394720901) (lf 86321394720901)) (lf 483375) (lf 127007083520135) (lf 1007715)) (node (node (lf 702645114753925252) (lf 15302418532) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672361) (lf 62127843418185) (lf 1974465)) (node (lf 2214846491) (lf 1107989974287311026) (lf 1712289) (lf 3244351))) (node (node (node (lf 738671712145571973) (lf 10201423896) (lf 738671712145571973) (lf 738671712145571973)) (lf 56628003282983) (lf 69823216672815) (lf 909419)) (node (node (lf 113811198828687) (lf 17046986878) (lf 113811198828687) (lf 113811198828687)) (lf 7315267629) (lf 1044953874766045320) (lf 16712130743)) (node (node (lf 2214797333) (lf 126459138850916) (lf 2214797333) (lf 2214797333)) (lf 132504104607889) (lf 761877) (lf 3211535)) (node (lf 1318945) (lf 136901614280873) (lf 127558718603428) (lf 3244363))) (node (node (node (lf 22541129293831) (lf 10469859356) (lf 22541129293831) (lf 22541129293831)) (lf 127005875364007) (lf 9371810785588751548590) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 1053962173398220994) (lf 16846119099)) (node (node (lf 10404368998033204142098) (lf 16644923512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282388627) (lf 14698569883) (lf 3244321)) (node (lf 106113677910173) (lf 8254906427) (lf 131407143297191) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 10604077086) (lf 110511187370119) (lf 110511187370119)) (lf 101716705222823) (lf 1859779) (lf 140203907735783)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 7449747535) (lf 17114718399)) (node (lf 51129505521685) (lf 103915996881045) (lf 8523604047) (lf 3326251)) (node (lf 417827) (lf 35738221977629) (lf 66527500754985) (lf 3277179))))) (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 1859747) (lf 106115557187765) (lf 66527500738633)) (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222793) (lf 630789) (lf 131407143362735)) (node (node (lf 1946329093) (lf 13087801408) (lf 1946329093) (lf 1946329093)) (lf 16040583343) (lf 6375989263) (lf 17114833089)) (node (lf 3394471143134332092428) (lf 846777897163456660) (lf 14966972575) (lf 3227955))) (node (node (node (lf 73733) (lf 86871619387416) (lf 73733) (lf 73733)) (lf 125906229469349) (lf 1564735) (lf 132506789388457)) (node (node (lf 918828891648401540) (lf 876579) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433773) (lf 5436416071) (lf 2023651)) (node (node (lf 204819) (lf 16644595832) (lf 204819) (lf 204819)) (lf 62125695639569) (lf 14027448521) (lf 3252619)) (node (lf 2080595983) (lf 101717107974313) (lf 15504023779) (lf 3227973))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 106115691405495) (lf 1925347)) (node (node (lf 26939175854089) (lf 109962437656616) (lf 26939175854089) (lf 26939175854089)) (lf 7315365933) (lf 876623) (lf 2039929)) (node (node (lf 101715094446217) (lf 16913301604) (lf 101715094446217) (lf 101715094446217)) (lf 8855301943827363070096) (lf 14564270233) (lf 3227925)) (node (lf 18143888220177) (lf 136901614182553) (lf 61029808365639) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 35738356162593) (lf 1957999)) (node (node (lf 221203) (lf 15772057652) (lf 221203) (lf 221203)) (lf 3288719375) (lf 761933) (lf 1139548160517701820)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834773) (lf 1567303803656044572) (lf 3162407)) (node (lf 10805829777) (lf 12685107355) (lf 9076870068535266164902) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 139100906021021) (lf 62129453998121)) (node (node (lf 110512261177481) (lf 12080930868) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 5302198343) (lf 508967238281003088)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 14027448463) (lf 2089153)) (node (lf 121506572181645) (lf 4228309031) (lf 14967054545) (lf 3195197))) (node (node (node (lf 303109) (lf 98966247473176) (lf 303109) (lf 303109)) (lf 125906229436549) (lf 35738356211759) (lf 132506789159081)) (node (node (lf 9961593105864873598982) (lf 16107044899) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925295) (lf 119310502125705) (lf 2056403)) (node (node (lf 253971) (lf 126457259802696) (lf 253971) (lf 253971)) (lf 132503030849705) (lf 114912724066449) (lf 3326211)) (node (lf 122606218076303) (lf 106115288719513) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 140200686117023) (lf 62129722662957)) (node (node (lf 2951695233922430500872) (lf 15771959336) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686285) (lf 1679555) (lf 8523833403)) (node (node (lf 972878684850651272) (lf 131956831289446) (lf 972878684850651272) (lf 972878684850651272)) (lf 3557187603) (lf 1794139) (lf 3227927)) (node (lf 10625473221738958618640) (lf 1531963) (lf 495453140528414790) (lf 3244381))) (node (node (node (lf 79790579942186610048679940) (lf 98966650126366) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468400752277372964) (lf 35738289143840) (lf 69826572574767)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 15906513101) (lf 69827243532351)) (node (node (lf 981886983818403986) (lf 139654620758136) (lf 981886983818403986) (lf 981886983818403986)) (lf 32988906012692) (lf 16980353229) (lf 3309863)) (node (lf 10805813393) (lf 16845856923) (lf 66527500755045) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 106115557073053) (lf 128108608659657)) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (lf 385069) (lf 6912794631) (lf 508966138500743216)) (node (node (lf 99516339658901) (lf 16913006656) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 16040714383) (lf 2072769)) (node (lf 8117414157133615939724) (lf 105015777091751) (lf 1810641) (lf 3326269))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 69823350956063) (lf 9150666052578913616040)) (node (node (lf 113810124972175) (lf 2064419) (lf 113810124972175) (lf 113810124972175)) (lf 3288703013) (lf 1044949476249747592) (lf 1728691)) (node (node (lf 450567) (lf 136352864600136) (lf 450567) (lf 450567)) (lf 132503030833321) (lf 16174948497) (lf 3326217)) (node (lf 8191210140627843104910) (lf 106115288703145) (lf 486445941139456036) (lf 3342663))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 140200551833775) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 139649252048936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 1925327) (lf 16980599003)) (node (node (lf 32437673631771) (lf 16107044971) (lf 32437673631771) (lf 32437673631771)) (lf 12550840499) (lf 8255168603) (lf 3277083)) (node (lf 10625612834976674545680) (lf 8254890043) (lf 135805726957799) (lf 3211615))) (node (node (node (lf 84122371432583) (lf 109961766567966) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824421) (lf 7121298999747529801888) (lf 110620845065368920025317422)) (node (node (lf 1677893651) (lf 125356540198966) (lf 1677893651) (lf 1677893651)) (lf 4058562945784431820814) (lf 1695823) (lf 69827176415294)) (node (lf 33537051025429) (lf 103916265447589) (lf 1826911) (lf 3244331)) (node (lf 1335331) (lf 35738222026781) (lf 62129454243913) (lf 3162491)))) (node (node (node (node (lf 1597587) (lf 136349106503696) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 139100905906333) (lf 136904835915977)) (node (node (lf 95118293082253) (lf 15301640227) (lf 95118293082253) (lf 95118293082253)) (lf 876591) (lf 1035941177416278210) (lf 1007667)) (node (node (lf 810733705035423890) (lf 15436636262) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416605713) (lf 62127843385361) (lf 3162371)) (node (lf 2214846479) (lf 1107986675685277862) (lf 999920078052524192) (lf 3309887))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 30239321546759) (lf 69823216607263) (lf 876643)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 647245) (lf 17114783975)) (node (node (lf 1677893641) (lf 15301697636) (lf 1677893641) (lf 1677893641)) (lf 7084346957107568115856) (lf 753684) (lf 3244303)) (node (lf 18144022470673) (lf 136901614280857) (lf 129757741858980) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 15771861020) (lf 22541666164743) (lf 22541666164743)) (lf 127005875298439) (lf 9371810785588751483038) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 1679437) (lf 9372081034554964132026)) (node (node (lf 10404369013426366930962) (lf 2064491) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824083) (lf 16846119067) (lf 3326241)) (node (lf 10805829789) (lf 3959840795) (lf 9076870068535266394310) (lf 3228003))) (node (node (node (lf 110512261111943) (lf 15771877406) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 630857) (lf 132507192058063)) (node (node (lf 1946361877) (lf 131953610063926) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 6375989319) (lf 140204578824383)) (node (lf 51131384602653) (lf 846777897163571364) (lf 6375989279) (lf 3178801)) (node (lf 811043) (lf 35738221912093) (lf 57731273269289) (lf 3309947))))) (node (node (node (node (node (lf 286727) (lf 10939924496) (lf 286727) (lf 286727)) (lf 1351717) (lf 106115557187741) (lf 66527500738601)) (node (node (lf 110512261111941) (lf 11274616867) (lf 110512261111941) (lf 110512261111941)) (lf 128105521225897) (lf 827397) (lf 9372026984762365821102)) (node (node (lf 3557007381) (lf 109964048269376) (lf 3557007381) (lf 3557007381)) (lf 16040452239) (lf 4058707078566841466894) (lf 2089209)) (node (lf 86322065875085) (lf 1499191) (lf 17114587295) (lf 3277107))) (node (node (node (lf 106501) (lf 10200834072) (lf 106501) (lf 106501)) (lf 125905424130181) (lf 35738356244535) (lf 136904835899593)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 4899528713) (lf 2023635)) (node (node (lf 253977) (lf 2064579) (lf 253977) (lf 253977)) (lf 62126769446929) (lf 114912858284177) (lf 3260675)) (node (lf 4228112411) (lf 101717107974297) (lf 8634112179769926238370) (lf 3260741))) (node (node (node (lf 581639) (lf 86871887822876) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 106115691372719) (lf 2056427)) (node (node (lf 26939175837705) (lf 125355600674856) (lf 26939175837705) (lf 26939175837705)) (lf 3984766962290204639244) (lf 876635) (lf 1121531562716496056)) (node (node (lf 828750302635262088) (lf 139653278580836) (lf 828750302635262088) (lf 828750302635262088)) (lf 1466419) (lf 16711884953) (lf 3326229)) (node (lf 35736342732825) (lf 9150449853405433594024) (lf 61029808365607) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 35738221944865) (lf 69826572574823)) (node (node (lf 417811) (lf 131953475846196) (lf 417811) (lf 417811)) (lf 7449485359) (lf 893005) (lf 2089087)) (node (node (lf 102814874558611) (lf 16913399920) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 16980353243) (lf 3211559)) (node (lf 12953329823) (lf 12819325083) (lf 9076870067985174806694) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 106115557138605) (lf 66527500509225)) (node (node (lf 110512261243017) (lf 12214255651) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 6912811079) (lf 508967238281003056)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 14966972615) (lf 2072825)) (node (lf 6936696433977169445004) (lf 34088551858214) (lf 1827033) (lf 3244349))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 69823350956087) (lf 136904835670185)) (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 128107668906121) (lf 2056371)) (node (node (lf 450579) (lf 13422649416) (lf 450579) (lf 450579)) (lf 132503030849681) (lf 14027432081) (lf 3350935)) (node (lf 855771900802187406) (lf 101717107875993) (lf 6778806309) (lf 3211591))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 105015911309471) (lf 13429734148749317144652)) (node (node (lf 2951695242168969052172) (lf 131952670539816) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906250925) (lf 1794253) (lf 8255135803)) (node (node (lf 972878685320454280) (lf 136354877866086) (lf 972878685320454280) (lf 972878685320454280)) (lf 3959873587) (lf 6376104027) (lf 3277079)) (node (lf 10625612834976808796184) (lf 4228358203) (lf 495453140528414758) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468396903785332744) (lf 292768064666468384) (lf 69826438291535)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 4228243471) (lf 14832738445) (lf 69826438225983)) (node (node (lf 1286173) (lf 17047715966) (lf 1286173) (lf 1286173)) (lf 29140413874196) (lf 14832738461) (lf 3326247)) (node (lf 12953329821) (lf 9224227824150620029082) (lf 57731273498697) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 103915996946589) (lf 128108608659625)) (node (node (lf 9887797121270329483268) (lf 1597475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483373) (lf 12027736546106405347334) (lf 16175194349)) (node (node (lf 99516071190661) (lf 139650862661696) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 1712209) (lf 2040049)) (node (lf 8117414157133615890572) (lf 855785096552530086) (lf 1810593) (lf 3162431))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 69823216705591) (lf 1925227)) (node (node (lf 96217938911367) (lf 2064547) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 1044953874296258696) (lf 1126035161941164210)) (node (node (lf 10256632915856673882118) (lf 16913072200) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 106114751733905) (lf 14698569875) (lf 3178765)) (node (lf 999903581619609742) (lf 106115288703129) (lf 129757943210210) (lf 3162443))) (node (node (node (lf 891803995215036551) (lf 125354795368476) (lf 891803995215036551) (lf 891803995215036551)) (lf 127004935774343) (lf 140200551833759) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 100067638165556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 1794243) (lf 16980598971)) (node (node (lf 50029859676187) (lf 16108052592) (lf 50029859676187) (lf 50029859676187)) (lf 12148170899) (lf 8255135771) (lf 3178785)) (node (lf 88521357631641) (lf 4228341811) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 125354929586206) (lf 110510650499207) (lf 110510650499207)) (lf 92919941079177) (lf 1630403) (lf 110621361578709332567638062)) (node (node (lf 1946329107) (lf 126456051843126) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 5436465223) (lf 69826371108926)) (node (lf 51131384569883) (lf 103916265447573) (lf 8523604059) (lf 3260715)) (node (lf 303139) (lf 33539064504349) (lf 62129454243881) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 16912613392) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 7084401006900703232156) (lf 136904835915945)) (node (node (lf 112710479126669) (lf 15302156388) (lf 112710479126669) (lf 112710479126669)) (lf 483363) (lf 927851487757353094) (lf 811059)) (node (node (lf 810731505810817156) (lf 1597547) (lf 810731505810817156) (lf 810731505810817156)) (lf 62126769446957) (lf 12396716465226540220488) (lf 3187075)) (node (lf 4228128799) (lf 1107989974287311014) (lf 1859683) (lf 3326271))) (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 96111964126363120197550110) (lf 1007723)) (node (node (lf 927837191354318991) (lf 100066832859176) (lf 927837191354318991) (lf 927837191354318991)) (lf 3020201997) (lf 745549) (lf 17114783927)) (node (node (lf 17593863929864) (lf 15772450916) (lf 17593863929864) (lf 17593863929864)) (lf 8855301943827497320616) (lf 778311) (lf 3293455)) (node (lf 35736342749213) (lf 106115288604825) (lf 129757943210148) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 131951865233436) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 1581121) (lf 139104127393965)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 663629) (lf 16980599021)) (node (node (lf 10404369013426501148690) (lf 2064619) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6863008549520194945170) (lf 1810525) (lf 3178789)) (node (lf 88521357598865) (lf 8254873627) (lf 9076870068535266394278) (lf 3309923))) (node (node (node (lf 84122371432581) (lf 131951999451166) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 827465) (lf 132507192058031)) (node (node (lf 29138736029701) (lf 136351656640566) (lf 29138736029701) (lf 29138736029701)) (lf 11745419407) (lf 7449731143) (lf 9408965512754617893054)) (node (lf 51131384569877) (lf 846777897163571348) (lf 8523603999) (lf 3244337)) (node (lf 1351843) (lf 33538661785629) (lf 66528037642341) (lf 3342715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f2368c63f0da1 0xe7a4b8c8f70be6 0xe6a1cbc3970d52 0x88c1c2439f86a6) (w 0x188425a49738232 0x25de081836c92eb 0xa8c21d8239071d 0x1c943af87750432)) (q (w 0x2c38e87230e3e 0x25ee18380bc92f3 0x25f635486b30bbd 0x136a4bfc6670de5) (w 0x63a4c0c5850b06 0x1daa0c7c1610222 0xf14460476b8fda 0x195446f49839226))) (q (q (w 0x24524c2c8e711d6 0x220a4c3c70f0e32 0x53a4c4c91503ce 0xedc460498b83c6) (w 0x7840a7498d8772 0x263e2d085cc83c3 0x26462a385451269 0x264442085431069)) (q (w 0x23a438788ea9327 0x265e1e18982932b 0x260c4cb83bf11a1 0xee41de88d09307) (w 0x26662f98692932f 0x53c0f981e310e1 0x267622b83969337 0x267e35f84570735)))) (q (q (q (w 0x2304483862b1211 0x155c1ef815e9343 0x245c4cf88ee9347 0x20c41e08840934b) (w 0x20c21e0c9831056 0x260e4c6882b076a 0x24e24d3c545120d 0x151443a49a98a8a)) (q (w 0x22f41e288e89357 0x10bc37a49ad932e 0x26c63a58136935f 0xac24d9c6a906fd) (w 0xbac1c743318662 0x75c0d849b585de 0x26e627886e4936f 0xdba4ddc54510a9))) (q (q (w 0x1cac3a849bd8692 0x23641df88bc8e57 0x1f5c3df4751931a 0x263615184c90ef2) (w 0x15024dfc35706fd 0x1cbc3bd49c18a02 0x1afc1cd477b8546 0x271612983969387)) (q (w 0x1fcc3a649c78892 0x22f41d788d68e9b 0xee41d388be9393 0xebc42849c99392) (w 0xb2415849cb909a 0x22cc492801e939b 0x232c1d788f8924b 0xebc1e288fe939f))))) (q (q (q (q (w 0x20fc2ff883693a3 0x27561ad801e93a7 0xe5a4ebc41b06fd 0x114415849d9849a) (w 0x276e0f988d888a3 0x27760ff8201051d 0x1a9e35386b50739 0xa8a35ac6bf0739)) (q (w 0x95c14847798ef2 0x27541ce49df8c42 0x275612a86c10936 0x21ce4348873003d) (w 0xdc24ebc35313ad 0x22c0a449e1841e 0x2796217838e93c7 0x1c8a4f3c11302a1))) (q (q (w 0x2c3ba89e98fe6 0x16ec16a866293d7 0x106415849ed8b6e 0x27a43dd440b8816) (w 0x1eea4f4c4c90016 0xd4c1c049ef8fe6 0x27ce32d85b693e3 0x35a4fac349071d)) (q (w 0x107415849f7813e 0xf9c22d440d881a 0x1cb24fcc1b70362 0xd5c078472d8e5e) (w 0x113c16882b08e5f 0xd4c1cf838106fe 0x27f61ac86b693f7 0x9b24dfc111137d)))) (q (q (q (w 0x280630189ff841e 0x27d2501c3590561 0x11fc4834a05885e 0x1b641584a079212) (w 0x213e07e884e9413 0x1c8e39287230015 0x237a392c1630365 0x23ca505c8dd08fe)) (q (w 0xe6a506c8f508fe 0x283e100825b1406 0x1ada508c35306f9 0x9441584a1387d2) (w 0x121c240892a942b 0x27ae4f582a2942f 0x27c250cc2291421 0x81c2dd4a1b8752))) (q (q (w 0x1dd63ba82a2943b 0x132250fc69f071d 0x101415847bb8f76 0x105c20482b09443) (w 0x288e35783828813 0x217a500c3231401 0xe41bf4a2581fa 0x28a6168837e944f)) (q (w 0x213a515c10306dd 0x3b41af484f8206 0xd7e1d48a1081db 0x16e2516c3a9073d) (w 0x1a7437a4a2f8cba 0x1c7c38e800a9463 0x1c7e3238a088e3b 0x28260fb81fb1455)))))) (q (q (q (q (q (w 0x4fa519c16509b5 0x5840c94a3581fe 0x27419980dc946f 0x23bc12a88c09473) (w 0x28f603f80d69477 0x59e0b0816708b9 0x1ada51fc0e90361 0x51a1f6c3ed07d6)) (q (w 0x26c51e4a4180b2 0xf961f28420947b 0x542210c2ff0179 0xb341584a43811e) (w 0x28862078a20948b 0x28ca523c2d10845 0x26040db81b30a26 0x10d437a498188ee))) (q (q (w 0x1a7c2da4a338afe 0x1ac1384a4986de 0x293607e88509497 0x2632527c6670de1) (w 0x178a528c15502ae 0x294e35c86130b4a 0xd7a52ac6830561 0x2882513c353144e)) (q (w 0xac2510c41312be 0x21c2203c407082a 0x189c3634415934a 0x102c48a49a58a86) (w 0x1056093841494af 0x1a1a52cc0550739 0x19c44c64a5b8a22 0x16942ef46718cde)))) (q (q (q (w 0x150c30e86c694bb 0x2986026814e94bf 0x5b2531c69b0b99 0x279a532c1af0b06) (w 0x15fc44149e7810a 0xc40a54a6792de 0x184c3634a69829e 0xf8c5234a6b8d72)) (q (w 0xe12523c38106fe 0x2cc1844a6d822a 0x29be12d83988613 0xe12538c16307dd) (w 0x1772539c0310066 0x58c0c94a758cca 0x29e6247893294ef 0xac453dc2d301b9))) (q (q (w 0x273617c89cc94fb 0xdf253fc04f0bc5 0x1af42f14a818d66 0x2a1635983809507) (w 0x2502396c72d0015 0xe72543c60b0c0e 0x2cc0db4a8984ba 0x2a361f1845c9517)) (q (w 0x108a228c45508a1 0x8b41c04a8f8556 0x2a4e18083989523 0xd4c1cf82fd0739) (w 0x1a8c36b82b105fb 0x14743338692952b 0x2a662d085ce952f 0x2a3254dc6c1073d))))) (q (q (q (q (w 0xe02546c39f05fa 0x10d42374a299452 0x2a7e2128396953b 0x2a8e37b8aa1846e) (w 0x2a9619183211035 0x6da553c48f1215 0x2aa6229839705fe 0x372555c451073d)) (q (w 0x16842e84aad8a6a 0x2a32558c48f155f 0xd4c1bf82fd13f6 0x2aae35f8aaa951b) (w 0x2ace22586bf073d 0x2ad640f832512cd 0x2ade29886190971 0x356026805101a9))) (q (q (w 0x295a55cc0eb0d6d 0x3408d4a57921e 0x199c2e94abb802a 0x16da55fc48f157b) (w 0x151446e4ac18cae 0x29d62458a749587 0xe5a562c48f0a81 0xc944884ac78892)) (q (w 0x126c55b4ac9901e 0x13244f787a4956f 0x182c49949ef8912 0xd4c4cf4acb8c1e) (w 0x220c0998900959b 0x24dc23f8944959f 0xdc169823095a3 0x25ee28a897a95a7)))) (q (q (q (w 0x2b4a210c0510841 0x191c36e4ad383fe 0x128623b84a08dbb 0x169a24ec4770939) (w 0x11dc24f45a788f6 0x14e623c8538893f 0x98212fc20104bd 0x190c34342618402)) (q (w 0x198632086608d0f 0x8c2331c6410cc5 0x7fc117423183fe 0x8ce0ff8232845f) (w 0x28b211ac1ff0469 0xfac0764a2d8d76 0xfae1d18ab281db 0x2732559c3a71599))) (q (q (w 0x190c52d49cd83fe 0x193e31c864e94b7 0x1942329c6390ca5 0x7e412446518c72) (w 0x9160fc82448493 0x91a125c1f90495 0x7ec1a8424783f2 0x19de31d867686a3)) (q (w 0x19ca33cc63b0cf1 0x18ec33a46738c76 0x168e31e85a28ceb 0x86a10cc1f70431) (w 0x1f44ef421b83ee 0x289e1d48a2693bf 0x297a0f4c1e91479 0x17bc5584a3d8d72))))))) (q (q (q (q (q (q (w 0x283e3608a0e94bf 0x260220ac12b0829 0x11dc4ea498183ba 0x27062bd89c093ab) (w 0x19c2558c5f5157d 0xbf44fd46718c76 0x2a5e2fa8a9693f7 0x2a4bcc1f712f1)) (q (w 0x1c8400547298e52 0x2e393800a8e43 0xa8a393c7710545 0x1ddc15147718ee6) (w 0x1dce3c283508547 0xd423bbc78706a1 0x1e241a847838f06 0xd463c083508f0b))) (q (q (w 0x13223c0c7b70991 0x1ef426447878f72 0x1ede3df84c88f13 0x168a264c7c10991) (w 0x1f842d147b98fba 0x1efe3ef85a28f7b 0x1b422d1c7db0b45 0x1ffc36847c18ff6)) (q (w 0x1f763fe86d08fb7 0x1e5a368c7f50da1 0x1fdc3a447978fee 0x1d963fb87648e93) (w 0x1c9a3d6c7f70f59 0x1fdc1a847278fee 0x1e063fb878086a3 0x1b422d1c7f70b45)))) (q (q (q (w 0x1fe43c646d18fee 0x1f2e3fc87ca8f1b 0x1c823efc7f90fc9 0x1fe43b847218ff2) (w 0x1e0e3fc87828ee3 0x1d123c3c7f90f0d 0x1fcc3b447458fe6 0x1e963f987a48ed3)) (q (w 0x1dca3d8c7f30f61 0x1fcc3dc47738fe6 0x1e9e3f687a68f73 0xa8a005c7ed0015) (w 0x1fb43c442a38fda 0x1cfe3eb873e8f13 0x1eca3d4c7d70f51 0x1f5c3e847b38fae))) (q (q (w 0x1ca63eb87288fa3 0x1e7a3dbc7d70f6d 0x1e843a0479f8f42 0x1d8e3d087628e83) (w 0x1cd23b7c7a10edd 0x1e843a347358f42 0x1e563d087948e8f 0x7a3aec7a10eb9)) (q (w 0x134400f47a19242 0x11e623c801e89a3 0x7a3ebc897003d 0x11dc00f47e1923e) (w 0x11ee23d801e88ef 0x7a266c4cd003d 0x230c00f44d789ae 0x1fb648d801e8fcb))))) (q (q (q (q (w 0x7a3f9c919003d 0x249c00f47f5920a 0x1fe6494801e8fef 0x7a3fdc923003d) (w 0x247400f47fd91e2 0x20ce419801e8fff 0x7a44bc8db003d 0x7426d401f9022)) (q (w 0x4e00984da803b 0x1e8200cc01909b5 0x8142d344db9156 0x3b610180ec8b4f) (w 0x1f823d0c1f50fad 0x81423d47d79152 0x1f861d589c688f7 0x1efa3dec1fd0f79))) (q (q (w 0x7f42d147bf83fa 0x1ee60fe87b88b47 0x1fb23f2c8890fc9 0x226c3f947ed913e) (w 0x1fd644a87f48fe7 0x1fe23fbc8b70fed 0x22bc3fd47f99176 0x1ff644887fc8ff7)) (q (w 0x20ca3ffc8a30ffd 0x223444b48119052 0x7e403801e9067 0x2922403ca0f072d) (w 0x10d42384897841e 0x230e03d8ab69153 0x27aa46dc3fb10c5 0x8c2478c34d0696)))) (q (q (q (w 0x24161c08a290066 0x4c00c801d1249 0x14c425d491992b6 0x178a48ec6231237) (w 0x248612a891f8d82 0x248e3338aa31531 0x1b64514842306fd 0xd241b646d98d5e)) (q (w 0x24a622889c2924f 0x11ca4e3c43508d9 0x18b425c4a0f87f6 0xfec4e34a498a62) (w 0x237424788e09547 0x15f42bc87b6956f 0x239c33388e0957f 0x251c23f893895ab))) (q (q (w 0x2b6609988fc95af 0xe0256dc32708e1 0x237a56ec3530446 0x25a256fc8e70bfe) (w 0x23f2570c9470bfe 0x24aa571c8f50bfe 0x259a572c5ff0c12 0x2532573c9450bfe)) (q (w 0x11e2574c5ed0bfe 0x24da23cc6a704a6 0x1a52353c9450c0a 0x177a575c6090a3a) (w 0x19943794aed84aa 0x2bbe35586c90bce 0x65a578c03906f9 0x9044f54af395a6)))))) (q (q (q (q (q (w 0x8dc1364af58476 0x8fc54c4af7840e 0x2bee1c6827095f3 0x2bf631c863b0d1d) (w 0x2bfe0fc81f704d9 0x2c063db87e70ca5 0x16bc581c24b04d9 0x240c226886e960b)) (q (w 0x11242258884889b 0x164139444d889a 0x1e42584c207160f 0x214a585c4030546) (w 0x1fd2586c80f03b2 0x2c3e0098019003a 0x1fe2588c69d071d 0x2c4e4b180130032))) (q (q (w 0x2c5604d808101b9 0x10fa58bc6490d19 0x17323cfc79f0d9a 0x2c6e2d08b198cce) (w 0x37258ec3a308e9 0x26c04080130a4e 0x2c7e1d1839a8a4f 0x1bd258ec4491639)) (q (w 0x16d444e44398872 0x1a32590c1f703fa 0xb9c3794b238cce 0xb9c37b4b2585c6) (w 0x18ec3794b2785c6 0xd4c1e44b298c7e 0x1942595c3850706 0x2cb631c87810fc6)))) (q (q (q (w 0x2c445924b2f8576 0xe3a588c2e305c2 0xaec3284b31886e 0x2cc61a78b309667) (w 0x2cd61a983a306fd 0x16d2184c4530611 0x1dcc3ba4b378c7a 0x1a7c2e84b3987ae)) (q (w 0x2cf602385d09677 0x2cfe17382e11531 0x4fa5a0c4130705 0x16d25a1c0630202) (w 0x140c2e64b458b42 0x10444314b4789fa 0x104c59a4b498826 0x2cf60228b3c966b))) (q (q (w 0xe0a5a5c06b04dd 0x104c5084b4d8816 0x10fc3794b4f8746 0x2d4e04e82b096a3) (w 0x2d5631f863b0de1 0x10ac5abc6cd0de9 0x2434382896096b3 0x1c144884b5b92ba)) (q (w 0x1c4c4b44b5d8e02 0x25ba5aecb5d122e 0x2d744b389150e16 0xe8c5a483848e17) (w 0x2d7e2d08b3c96bb 0x12aa5b0c3f50301 0x18e459b4b6380d6 0x2c7e1a98b1e966f))))) (q (q (q (q (w 0x4fa5b2c5a10d41 0x96c1d04b6780d6 0x844031827296d3 0x104c45b8a2096d7) (w 0x2bce5798b2a96db 0x2c3a5b7c4250de9 0x10c42384b0f921e 0x2dce36686f296e3)) (q (w 0x19d25bac2370741 0xc5c3bc4b778fe2 0x113c1584b79861a 0x15cc2b5891896f7) (w 0x2df636b86e48ad7 0x8c25bfc2bb0b69 0x8c61d48a11144e 0x2c4e4b1801d1625))) (q (q (w 0x1a325c0c6650ded 0x7fc1be4b838c9a 0x212c2088b858406 0x7400c87fa970f) (w 0xc0412f4b8992ae 0x169a12fc5e30bba 0x2bc41bf45a78c8a 0x29be2298a6e95e3)) (q (w 0x1a1a5c5c3570705 0xe9447a450b8a16 0xc4c5b84b8d918e 0x10b4121838e96e3) (w 0x13ec27b85cc971f 0x2bc04d87f49723 0x11ca5c9c0db01ba 0x9341cc4b95863a)))) (q (q (q (w 0x2c3a78136972f 0x2e6e08a837e9733 0x6cc0d883030179 0x134e2698583173b) (w 0xd4277818d014d 0x29e06b80db059a 0x636042811702a1 0x2a225cfc71511a5)) (q (w 0x13453f4a898d82 0x2e8600987e494ff 0x2e8e1ce804d0299 0x2e9646385ff119d) (w 0x53a5d3c07f02a1 0x1bda5d4c07503be 0x2a142dd4bab8cce 0x1c743d18488975b))) (q (q (w 0x25ee4bd86fe975f 0x2ec617f86c104c1 0x125a5d9c09d01b9 0x19743724bb589fe) (w 0x19b4366898c976f 0x150437b86f509fe 0x25ee357897a9773 0x2eee32c82290b71)) (q (w 0x16da5dec609119d 0x2a4a5dfc6130b4a 0x4443f24a93860a 0x2f0e12e8a529783) (w 0x1cb25e2c66b0de1 0x2f1e26481250252 0x19ac24689c10a0d 0xe5c02881b68a0f)))))))) (q (q (q (q (q (q (q (w 0x286620b8a189793 0x16d25e5c3270d25 0x2f025e6c5a10bd6 0x153c29e4bc18232) (w 0x2f4618381b6979f 0x17725e9c22d0705 0x1af43408bd58932 0x2f5e05d81b68d03)) (q (w 0x2f661dc82250709 0x6da5edc5250b39 0x41c1b64bdd8a1a 0x2f8616a822e97bf) (w 0x2f8e11283b50709 0x44c0cb802f0291 0x2f960ef89e2805f 0x77e0ef8089028d))) (q (q (w 0x11c25f3c1e30295 0x19542dc4be98642 0x1b5c2ae816c97d7 0x2fb60e484708abb) (w 0x95c5414bef864e 0x482541c49b0b4a 0x2fc60a78149076e 0xac25f9c6c50a95)) (q (w 0x21448e43cd879a 0x2fd60798148923b 0x16ea331c2db0cc5 0x16142ce4bf78b4a) (w 0x2fee217846a97f3 0x1a4a5fec61f0d8d 0x10940d94bff8646 0x300e08a814a9803)))) (q (q (q (w 0x522602c08f1209 0x95c1474c0780f6 0x302e1d986c69813 0xe72606c23704e1) (w 0x2f842db4c0f86a6 0x1ac63588be18b76 0x53a608c255051d 0x192434a4c1380f6)) (q (w 0x305e212846a982b 0xe7260cc44b072d 0xd1c1b64c1b84aa 0x2a8e0df8aa2983b) (w 0x152435d86271815 0x307e2af86e48a93 0x30862ef8511093d 0x308e112810f0701))) (q (q (w 0x1514612c08f029d 0x3016602814c984f 0x8ba614c7690495 0x115c1d04c2b85a6) (w 0xe941bf4c2d8d7e 0xe9411289f0985f 0x109c07089ea9863 0x1a1a619c38f171e)) (q (w 0xd541be4c3585f6 0xcac1984c37844a 0x30e636083988663 0x178261dc6bd0bb9) (w 0x153c2644c3d893e 0x1b044fe4c3f89d6 0x19ec35e85e493fb 0x310e20d88529883))))) (q (q (q (q (w 0x17342e882ed0489 0x311e2d28920988b 0x2df6158840d16f9 0x312607c81090e59) (w 0xac2625c20f0ca5 0x114c227840b176e 0xf9e1f3816c989b 0x313e292852b0031)) (q (w 0x31462fc86091299 0x2e22629c3e30561 0xdb25c4c9570026 0xf9c0d848f191e2) (w 0xd340168b9887cf 0x14ec1b683710692 0x311e30b8c469733 0x31563bc81350e51))) (q (q (w 0x1f7262bc4f7092d 0x30c444e4c598f6e 0x316e2fd85ed110e 0x2ae220cc4191169) (w 0x111c5cb4c5d87d2 0x7e424785d098bf 0x1c3c45a4c6183fa 0x228433385ce98c7)) (q (w 0x1854633c8ad18cb 0x17a40fe81f90c46 0x7dc0fc8b4a98d3 0x185c3128c669697) (w 0x31a444c8b4b110e 0x2d2e2f481fd03f2 0x28a413c84510731 0xd4c45381f50702)))) (q (q (q (w 0xe7213cc3a50d7e 0x43c08b87a104a6 0xe941a986bf04f2 0x319e38a88b484f3) (w 0x2bfa634c7111169 0x31a44568c6b8646 0x31b663388930bd2 0x18b444e847f1131)) (q (w 0x1c0c45c4c6f8c4a 0x22725a5c8b51696 0x22d25a5cb4b08fe 0x199c45c4c718e06) (w 0x18844508c710b9e 0x31bc4568b4b1132 0x221c2f481fd03f2 0x7e46324b4b98da))) (q (q (w 0x22e445685e903fa 0x221c5a5882704f2 0x45c56e4c6598da 0x1b046324add874a) (w 0x1e841298c6f073a 0x2b741d28353021e 0x31b44438b4b104e 0x219c0df89c698e3)) (q (w 0x31bc63286c114de 0xdfc42483f10816 0x9e445c8c7113ae 0x221c1d28b4b104e) (w 0xd4c45381f518da 0x9e66338893116a 0x157c37286491641 0x22742f6853d116a)))))) (q (q (q (q (q (w 0x1e4147837b044a 0x43c08b87a104a6 0x9e463188b101e6 0x1b0445086a3074a) (w 0x22642a28c049643 0x316c1d2835318c2 0x2c8461886c11142 0x27c2590cc631162)) (q (w 0x11145464b4b874a 0x2d2c10e8aab0562 0xe7c17e88a703ea 0x1e825a5c3a51642) (w 0x94c5a5810f022e 0xe941a98b21073a 0xac42d38a129643 0x229c0fa821d044a))) (q (q (w 0xd4c1f1837c9697 0x10641be4c5b874a 0x3ac5a58c5b0562 0xe7c17e88a703ea) (w 0xe941a9839d04aa 0xac41658af08833 0x88c018829318b6 0xe7c12984190f42)) (q (w 0x229c0fa839d05fa 0x88e1d2827906a6 0x229c0fa840b1169 0xe941a9837d0833) (w 0xe5c17c828a9697 0x9e45a5824d18b7 0x49c4334b4b874a 0x9341cb845318cb)))) (q (q (q (w 0x94c07487a098db 0x219c227839707de 0x87463682b1024e 0x1a8c5a5803906f6) (w 0xd4c45381f50446 0x7d65908827074a 0x88e1268453072d 0xe941a9837f0832)) (q (w 0x2c844138c6503ea 0x106612d8a5c83eb 0x16da3d0c6490b69 0x9e445a88678caa) (w 0x2284303889d0b4a 0x221c30588ad0bf6 0x9e663188b103ea 0x224c1918c691159))) (q (q (w 0x221c13c8aff18ce 0x182c63541f583ea 0x224c4f288b884f3 0x7ec0fc87150e06) (w 0x28ba0fac1f5111e 0xfc437248a78452 0x2bfe1dc81de94bb 0x10161da8405186d)) (q (w 0x51a0fac1f51169 0x17e46304b2180f2 0x318661089209697 0x28260fa8a091115) (w 0x224c42483fb06d5 0x7dc0fd81f303d6 0xdba424c1f51116 0x222c0fd81f7020e))))) (q (q (q (q (w 0x1c544494c6383ea 0x15ec37b8137086a 0x1d2436887810cd6 0x154427285650f92) (w 0x24003853d137a 0x22b4452829f03ee 0x7ec3508a090e22 0x22d40fa888b03fa)) (q (w 0xb6c330400798c6 0x1514521400989e2 0x169430b8c2083ef 0x227412a86c1188e) (w 0x22645a5847f1142 0x221c1d78b2103ee 0x22e4502888f04f2 0x3cc38a87031126))) (q (q (w 0x212438888ad000e 0x7d444588b503f2 0x1c3c4588a09104e 0x1aec6054007916a) (w 0x7e6047814883eb 0x6da0fdc6cb0d41 0x2c605881fd88a6 0x29c213cc6c10831)) (q (w 0x164137429f86b2 0x59436e86b68833 0x2c52076c3ed01da 0x13c433146dd8a66) (w 0x209e2a288c28cc7 0x2a62424c5ed155d 0x17b45af48878bda 0x223e3608a6e9117)))) (q (q (q (w 0x30fa449c5451239 0xee461148998c72 0x22861d78b20913b 0x1b62452c5eb1635) (w 0x17b45a246d98da6 0x22c60e18b70915b 0x2fa245ac6391601 0xaf462548b98396)) (q (w 0x24763518aee9187 0x141a504c1d91725 0xa941a245078af6 0x3c09143438686) (w 0x1a942f2400f823a 0xd5c44e411d8bc2 0xd162f88af88247 0x2072283c5190a0d))) (q (q (w 0x20222f0c8d1011a 0x26f22f2cbc100ee 0x240cb489d841e 0x38459e89ea8013) (w 0xdbc1b582e3079e 0x8fc1a489f504da 0xadc1b549eb800e 0x8fc1a489eb04da)) (q (w 0x27ac011836e93d7 0x9bc1a2863b0692 0x27ae2d0823f0be2 0x2eba10bc21706dd) (w 0x15c44294a43800e 0x2abe28b84aa94df 0x1bc4394866d0ef1 0xdbc34e834d0696))))))) (q (q (q (q (q (q (w 0x2bbe003864d0b66 0x2be61e783d1071d 0xb9c1718a1f0b9d 0x2c0624785cc943f) (w 0x2c6e36986bf0d6d 0x124433380450ba5 0x13243db872d0f7e 0x220a5a2c0070a0e)) (q (w 0x210c480896f1566 0x1a7c1b74ab391d6 0x2d7e1dc8b9a9697 0x2dc603c8253051d) (w 0x4825c9c4ed0cc1 0x27a25cdc015001a 0x1c2a081250926 0x1e1c3ea858093d3))) (q (q (w 0x1a3a605c961175f 0xbb433c4c218cce 0x1c743a1810a9847 0x13e42554743800e) (w 0x86a61fc48d0a82 0x45c5d34c4b856a 0x25043028932974f 0x1a0c37f4ae595ca)) (q (w 0x179c3218a5498c7 0x4d43a14a558d7a 0x1b92632c12b025e 0xeac1cb4c678ae2) (w 0xbb43494c698892 0x40c44b4c6b85c2 0x1a4c15d88b498db 0xd4c6174c6f8d1a)))) (q (q (q (w 0x2e560e58b94985f 0x64c18182d718a5 0xb5e0d989b70322 0x16d4273864d1319) (w 0x1dc2594c53800e 0x1b2c2bb86f098e3 0x31d60f281b098e7 0x14f263bc7b5092d)) (q (w 0x263263cc59d0abe 0x31ee00385770af6 0x29424bbc34b12ed 0x1c3384a51800e) (w 0x2bd60038af48ce3 0x2a38ec0070e39 0x1c390400b800e 0x1cb6003872c8e43))) (q (q (w 0x1ca2391c0070e45 0x1c3bc4729800e 0x1dee003877a8ef3 0x1c9a3bac0070ee9) (w 0x1c3b84727800e 0xa8e00382a28ee3 0x2ce24c6c0071319 0x1c5bc4b39800e)) (q (w 0x2c2e0038b0a96f3 0x2f1a5dcc0071771 0x1c6194bc7800e 0x2e660038b989867) (w 0x3122478c00711e1 0x1c62a4c49800e 0x315600c87e4800f 0x31f603c82530521))))) (q (q (q (q (w 0x205a63fc6b911ed 0x249240bc8390112 0x91a640c10d0226 0x2402641c7290eda) (w 0x1f3a642c843075e 0x2ac0d54c878f12 0x95430b85de9913 0x139c3284c8b8b4a)) (q (w 0x323610785a10b6a 0x1a8c357824d0739 0xac2647c6e516fa 0x1abc36b839d049a) (w 0x1c743984c918d46 0x86439487609927 0x1dd43b48244992b 0x32662bd86f6992f))) (q (q (w 0x1a8429e855118b1 0x326e39684c898b3 0xa2a64ec0f30a79 0x177a64fc2910066) (w 0x328635986a90c42 0x328e16d82d9032d 0xbf250ac2011429 0xa464a4ca5874e)) (q (w 0x632653c36b06da 0x12342a04ca9876e 0x31243de4cab8af6 0x26c2656c48f0922) (w 0xe9450849b18e42 0x32c60708742995f 0x280a173c2e70ce9 0x280e1cb8929049a)))) (q (q (q (w 0x2a4608b83a71521 0x2f7a659c4510dfd 0x11f464d4cb587f6 0x306e3608c1a996f) (w 0x16da65cc2550bcd 0x322a65dc6450c82 0x13c24f4cbd8d82 0x2bb63608aec997f)) (q (w 0x99c0a380f31379 0x1772660c05913ea 0x191432185df00aa 0x97452c85e69987) (w 0x136a662c6450c86 0x2bc41bf86b701d6 0x125a663c6450c8e 0x27d2664c7bb0f62))) (q (q (w 0x4d464d4ccb847e 0x333e081853c999b 0x257a668c2070b79 0x8fc1384cd38e2a) (w 0x31de3968c7699ab 0x18d40358cd104e5 0x335e36083a08c6b 0x191432086351261)) (q (w 0x257a31ac8cd0bd2 0x9d42dc4cd98e1e 0x3376245854099b7 0x337e087811709b5) (w 0x52a670c49b03ee 0x1b944af4ce3821e 0xdfc079853d0abe 0x1864310833e99cb)))))) (q (q (q (q (q (w 0x339e66982ad0552 0x33a623583f10705 0x33ae25c85330681 0x257a4fcc05313f1) (w 0xaa419f8ced8e22 0x33c66698cef855a 0x33ce1a983a70701 0x2bb6322864315d9)) (q (w 0x257a67aca31071d 0xd1c1be4cf78e06 0x258c5fd89e507e2 0x8dc13d827519ee) (w 0x334c4878cf10616 0x20f41dc8ce084f7 0x6ec4fc8c3d0256 0x10bc099847110fa))) (q (q (w 0x177c08e86bd12c6 0x1354156864304f6 0xe1c678830b0c8a 0x217213dccd3121e) (w 0x30f64af89f998ce 0x11ac1f88ce187f6 0xc2c320864719f3 0x1bfa67dccd3121e)) (q (w 0x109421789630d7a 0x239267ec6430c8e 0x243c67e827b19f6 0x4ac41e427b99a6) (w 0x339c23f893099f7 0x33c413d8617127e 0x33f62a1849e84f7 0x239267fccd912b5)))) (q (q (q (w 0xe5c1a9842519f2 0x339c143849f198a 0x1b0412a8aed0bce 0x190c323827b11f6) (w 0xc2c322864109aa 0x9ee6788cd3121e 0x339e24585750a81 0xaf43b84cf984f6)) (q (w 0x1b2c1238c530ece 0x114335866d0d36 0x2fec5ac86f7135e 0xc2c31b842f19ea) (w 0x9ec2ba82630b82 0x255c30b893f0bd2 0x33c4669890f0c36 0x190c3608cb898a7))) (q (q (w 0x314c4b14cb98c8a 0x190c154811d14aa 0x23ec32282af1156 0x33d2455ccf11972) (w 0x9fc61d8963085e 0x32e447d88ab046e 0x334c48786450c86 0x33e413d857519e2)) (q (w 0x22ae2a2898a84f7 0x162c3724c3b811e 0x191c23583f112be 0x334c487830b0c82) (w 0x16362c684b48b17 0xaa42c68a4919d5 0xe5a2c6ccd3055a 0x162c212858d050a))))) (q (q (q (q (w 0x162c56289308b17 0x9ec4a586c50d86 0x162e67385750dce 0xb145c88b8f1319) (w 0x1a7434d86cb09c6 0x25fc610869316e6 0xc2c31b85f30cce 0x243c217827b1296)) (q (w 0x72461e458d99a6 0x255c19c88190d87 0x2fec23883f10b1a 0xc2c3208647085e) (w 0x1b0a2c6ccd3121e 0x1b0e1f886410c8e 0x1bdc34d853f0b99 0x255c2f9866712fe))) (q (q (w 0x9ec4a588190672 0xc2c36184709723 0x2e442358cd3121e 0x1b0e669890f0616) (w 0x23c261ec3af072d 0x136c1b880210582 0xe94057816111ca 0x4ec1cb81b70366)) (q (w 0x255c2f98c210252 0x71c40c885d0672 0xc2c31b81bb0396 0x20f4219827b1296) (w 0x243c21a887d187a 0xc2c239842519a6 0x3382629ccd3121e 0x33861f886410c8e)))) (q (q (q (w 0x338447283a5072d 0x23ec361842518a6 0x162c669890f0b1a 0x191c1dc8ce48b17) (w 0x33ec2c6c3f10c82 0x314e67b89628d87 0x193464b458b8b16 0x199c61081291532)) (q (w 0x72c40c833912ae 0x30f441e8ce108e6 0x10ac217843311f6 0x243c131830b0c6e) (w 0x9ec4a585ed19a6 0x2e4219ccc53084a 0x1c444b183410186 0xaa419c895f0e06))) (q (q (w 0x32ec49f8cd3055a 0x243c1858c168673 0xd4c1cc4c1799a6 0x305c5fd88fb074a) (w 0x243c1858cf712c6 0xce4472858b19a6 0x303e1d28c0e982f 0x258c670c5870dfd)) (q (w 0x190c3238425085e 0x51c1b9828e99cb 0x6ec095883d0772 0x334c487830b08e2) (w 0x305c60788fb0d86 0x33942c5833911ca 0x136c03c8cfa86e7 0x21f41b9828514e6))))))))) (q (q (q (q (q (q (q (q (w 0x23ec36183570266 0x243c60b83f1181e 0xce4472858b19a6 0xaf416285b4850b) (w 0xdce65d893e8673 0x2bd2142c28519fd 0x24fa2c5c34b069a 0x81c13385bf1092)) (q (w 0x2cec4f246c38c82 0xa1467749e5847e 0x83c49f428599a6 0x2cee21283a094e7) (w 0x14f2607cc9300dd 0x1a6419f4bf597ea 0xa141568cd30552 0x1aa6354837c982f))) (q (q (w 0x9b2649c17d0a79 0x1a641424ce595ea 0x30c5c8833e99cf 0x334c15482ad0682) (w 0x33dc4b18cd912b6 0x279429f8cf48187 0x23ea4f2c23f085e 0x30c212842f072e)) (q (w 0x258c669890f19ce 0xa1460b828719ee 0xa1602a84a08187 0x9f6026827d04c1) (w 0x1914320827f19b5 0x31c413042878186 0x21242458a49067a 0x8dc4a58cd30552)))) (q (q (q (w 0xab413d80c304fa 0xa1425c4b918a62 0x14c45c8893f0c46 0xab4061827d09aa) (w 0x9d42df428584f6 0x1a642df427584fe 0x9d4466826d040e 0x30c11b830b0c82)) (q (w 0xa144988a5f127e 0x30c11b827b1296 0x297e143893e850b 0x255c19f86671532) (w 0x8dc15682a9050a 0x334c13d894b0186 0x17b452f88cc850b 0x9ec4a582850bf6))) (q (q (w 0x233413a893e850b 0x252c32085fb0bda 0x24c260bc0c304f6 0x339e2a28cdb891e) (w 0x199c675cced12ad 0x30c11b8a5f1532 0x297e13d894b182e 0x24c402a86990969)) (q (w 0x8dc466827100d6 0xcfc29a8c170616 0xaa4669833d04fa 0x30c1568a5f04c2) (w 0x188c2df405584f6 0x339c34c86c2867b 0x9c41368055107a 0x305c52f88cd067e))))) (q (q (q (q (w 0xc2c15682a9050a 0x252c061823719a6 0x1c2419f405584f6 0xab41548263050b) (w 0x1a6602a896319a6 0xa1e34c82871199 0x9fc25c4699927e 0x2e441a0833f0a66)) (q (w 0xab413e8cd30552 0x9ec4a588490916 0x336c361c0c3046e 0x8dc34c884919ce) (w 0x2fcc13d894b0186 0x9fe13f82848d33 0x258c06182ad0552 0x12d2142ccd300aa))) (q (q (w 0xa1438483410a66 0xa1c49f88490916 0x9f411b82a90d32 0x9ec4a582ad0186) (w 0x9f6669805512c6 0x8dc3618cdb1091 0x9f413d894b0186 0x1544b1827f06e6)) (q (w 0x30c66982ad0552 0x22440c405599fe 0x9ee1f8846a8187 0x136a13ec20f06d5) (w 0x2de213fc0df015e 0xc5c13942858e52 0x4ac62242878416 0xd062d0888b0a7e)))) (q (q (q (w 0x17406d827f0e59 0x9fe02a805900c6 0x1a6612084951091 0x255a361c57b0991) (w 0x8bc2de4a5f8e22 0x191c1548c670836 0x2dca5c8c6450c82 0x1f143b88bf38856)) (q (w 0x193427b823b0a42 0x2e4449f88a5110e 0x199c610899909c6 0x33644ad860b0c6e) (w 0x2c5467588cd0646 0x6ec0e3885d00aa 0x72c40c89310a66 0x4a43914887907a))) (q (q (w 0x1a524ccc6370f76 0x26645c8c64b09be 0x15dc05784db01be 0x167425780db0af6) (w 0x2dac29980550aea 0x256c41e8ceb0c16 0x1dcc35044af99b2 0x92c10785ad000a)) (q (w 0x16b63b4827104e6 0x17412585b304d9 0x1b2c4d787690b5a 0x19b43358775131a) (w 0x1a54349864d0c96 0x20f45ac83230c6e 0x33644ad8ceb0c16 0x1bc4176877a8b5b)))))) (q (q (q (q (q (w 0x9fc365828704e2 0x14843e287c70f0e 0x2c540e0887d0c6e 0x6ec0e3885d00aa) (w 0x72c40c89310a66 0x13dc2a0427f96b2 0x305c26f827e982f 0x24fc257827f8b5a)) (q (w 0x33644ad860b0c2a 0x15458a8ceb0646 0x72c40c85331296 0x71c42e85711262) (w 0x6ec41e81c110fa 0x256c305827e895f 0x20f4675832319b2 0x16b620d8c6684ff))) (q (q (w 0x15dc5c881251331 0x24fc5b5827f0af6 0x182c44384af1976 0x23341918cd912b6) (w 0x16b213fc83d19d6 0x32ea257c6410c8e 0x2394107893f0c6a 0x128c0358273095e)) (q (w 0x1a240e3885d04fe 0x33644ad860b107a 0x9fe67588cd0646 0x21742af80fd0a79) (w 0x19043238c670dca 0x20f413f847307e2 0x257c67588cd0646 0x16b6299859c84ff)))) (q (q (q (w 0x9fe13f8cd3121d 0x18d642e84af11c9 0x221e3ba823d0e45 0x258a4ccc32308d5) (w 0x9fe13f8cdb8e06 0x33be35f812b11f5 0x23ec43e845719c1 0x190c323812b024e)) (q (w 0x9fc4af4ce199de 0x494094872c84ff 0xd1c2d9836a99df 0x95430b8cd7127e) (w 0x1a4c333894b15da 0x33c613f8ceb0d2a 0x15044a5848b1971 0x33ac3658a4f19ef))) (q (q (w 0x84c1b84cf984fe 0x18dc4c68bc701fe 0x252c3108aec81ff 0x138c28d8c211262) (w 0x33c460b80ff0427 0x118c42e84af11ca 0x109413f8ceb038e 0x20f467c842b0866)) (q (w 0x24fa07fc42f11f6 0x252c32586c11916 0xb14333866b131a 0x18dc32186950d26) (w 0x18d228dc27f19d6 0x2632678c3f907fa 0x146c60b8cf10426 0x18dc67c80ff08e6))))) (q (q (q (q (w 0x10ac219827f19d6 0x252a07fc42f11f6 0x84e2f485f315da 0x256c21788fb01fe) (w 0x336c13f8ceb19b2 0x23ec3338cf681ff 0x9fc675812b0dee 0x33844b1451b907a)) (q (w 0x20f407f851b12c7 0x146e38a890e81ff 0x256a07fc95f01fe 0x9fc6758cd90426) (w 0x4a464b85ce8427 0x33dc3338a4f0d36 0x98c675863716b2 0x9fc09588fb0426))) (q (q (w 0xc7c18a8963107a 0x257c28d883d19d6 0x3f431a40ff81fe 0x71c28d42138206) (w 0x94396427f907a 0x9fc09f81250252 0x1e2426487cf0aca 0x3fc31b857b0aee)) (q (w 0x336c272883d12be 0x14f441e895f0426 0x3fe4af883d0426 0x84e32286410b79) (w 0x1c213fc4e10d29 0x1384346451b972a 0x10cc21587788c6b 0x304c66f814a907b)))) (q (q (q (w 0xe9c2478ce71262 0x2af452f496381fe 0x1b0411b894b12c6 0x21f40f1839f072e) (w 0x3fc1d38425086a 0x331c191827a95db 0xe9c12a8cc5119a 0x2af213dc35301fe)) (q (w 0x8dc13d894b12c6 0x78c1a983a7073a 0x298c4bf427b81fe 0x252c4b18a638cce) (w 0x3fc0f1827b0d82 0x23342c689c684f7 0x6fc07f84710646 0x12bc42e827b10fa))) (q (q (w 0x243c52f8aed06a6 0x11ac0bc8c9284f7 0x2bc0d7458d88e2 0x2bfc0878cdf02da) (w 0x3fc0f184d9055e 0xc8c19388cd1032 0x257c257885d0b1a 0x21f2257ccd3121e)) (q (w 0xabc22d84af0266 0x23ec21786e7055a 0x334c487895f04f6 0x24fa13dc95f14be) (w 0x12be49882ad88fe 0x8dc13682070425 0x32ec31986c10bce 0x190c2a2849f095e))))))) (q (q (q (q (q (q (w 0x233466c864509aa 0x12be34480ff075e 0x9c402c8ab90291 0x191432383a1046e) (w 0x16361ad832301fe 0x43429e841f183d 0xabc32382a901e6 0x2bd24b1c0ff0c82)) (q (w 0x9cc138820d0412 0x258c0a44a5f8c6e 0x1b044a58a5f00b2 0x239407f80df0b1a) (w 0x24fa2c6c90f0646 0x217410983fb13c2 0x3fc07981130072 0x9cc1098a7290bb))) (q (q (w 0x21740a480590066 0xc8c257858d09b6 0xebc466890f11ca 0x84c15644af81fe) (w 0x84e07f85451262 0x5240b6818918cd 0x179c029804f035e 0x190c32386c104ba)) (q (w 0x191432084d9055e 0x321a0c4c01501fe 0x5bc2ba8565182e 0x18dc090853d18f2) (w 0x486079851704f6 0x1ec40c851d1261 0x138c090814900ea 0x199c6108c730d26)))) (q (q (q (w 0x8bc10981891296 0x21f42578015001a 0xaa421284350856 0x257c38889570646) (w 0xebc466890f04f6 0xfec4fc412181fe 0x484235818987e2 0x233438889570646)) (q (w 0x3fc3208647075e 0x257c13d88e5121e 0x98c11782128243 0x2a7c4bf42138552) (w 0x2c042e9869b046e 0x1514498866719ce 0x217452042ad81fe 0x2334191821304e2))) (q (q (w 0x1b042f38cb9046e 0x151424f82ad1296 0x3fc32284d50c86 0x136a157c27b11ca) (w 0xabc534814b12c6 0xabe13d890f01fe 0x185c03c82350511 0x2334360825d1986)) (q (w 0xaa415682131296 0x3413d80ff00aa 0x252c36085e680ab 0x20644668321152e) (w 0x24c4027807500f2 0x154609814f14c2 0x3fc3228643055e 0x255c4af8121121e))))) (q (q (q (q (w 0xc9c454405599da 0x78c0f8887d1032 0x31aa090c0ff0376 0xfcc0e687750a3a) (w 0x18dc5fd847119e2 0x24c4502842f0272 0xd2407f8cb50a8a 0x25fa109c27b11ca)) (q (w 0xc7c12387750d9a 0x1d5c3b38213062a 0x18dc38e87210e46 0x9ec4728a05085e) (w 0x3fc2a289310902 0x84e09781350266 0x522154c10d146d 0x2fec07983270186))) (q (q (w 0x84c0c480ff124e 0x257c320864704c6 0x239467689570242 0x83c4bc40c384f6) (w 0x9cc67883f3041a 0xf1c1918cc117f6 0x4d409780c3119a 0x15447d8349085e)) (q (w 0x18dc67689570242 0x9ec472890f01fe 0x20f202ac95f19b2 0x1a423582730412) (w 0x13fc26440c38642 0x314c669805481ff 0x256c2ff837280ab 0x33ac02a85e919b2)))) (q (q (q (w 0x486482814680ab 0x293c0c4c69b0b9d 0xbc42e742138cce 0xd1c5ba427b85d2) (w 0x1a4a156c36b04da 0x315c24b82af89fe 0x49409487210f5e 0x1f242b243738a82)) (q (w 0x15ec26ac781095f 0xc8c1b98bcf09b3 0x2f043eb88110ff2 0x13940b781190222) (w 0x136e07984870a7a 0x1edc2c6c20b0ef1 0x8dc335866d04da 0x1aac36485e70de2))) (q (q (w 0x2d642b088430dca 0xdcc24588451046 0x13942af85c10a82 0xc8c57e84870a7a) (w 0x6cc02e88248c6f 0x17611b839504e2 0x11ac0be81291045 0x1741d0842508e2)) (q (w 0x15fc2bd84c90e5a 0x6cc442405d8aea 0x11c409384250c83 0x1744328845038e) (w 0x1762ba80df01d2 0x125c021804904e1 0xac422981b28087 0x210c37286d70aba)))))) (q (q (q (q (q (w 0x15ec2648cef104a 0x14f4272855f0afe 0x1545e7857515fa 0x10942ae86408093) (w 0x25bc23886e5024e 0x1244328845038e 0x46c008803505ba 0x18dc2ba8bcf00ba)) (q (w 0x157c360832315fa 0x3cc243853d09ca 0x1b242bd8bc48023 0x234c67786e50992) (w 0x2354415884d0ac2 0x13942af80111196 0x4607984870a7a 0x1ebc024c5610f0d))) (q (q (w 0x15041b980431046 0x1bbc5f6405d95fa 0x148467788451046 0x2f3c3c084c90f86) (w 0x1a3c34a84fb00ba 0x14f4272832315fa 0x19ac60b868c89f7 0x158467784c90af6)) (q (w 0x232c46a882b109a 0x136c008864909f6 0x1b141e483530b82 0x14f4272837906ee) (w 0x21ca008c0f3090e 0x44440881dd024e 0x2dd413643778232 0x13ec23885b3084a)))) (q (q (q (w 0xdca26dc4870646 0x1324404857b064e 0x15844358cef03ca 0x2354415884d024e) (w 0x6ec1bb84db1196 0xd4c36085c10022 0x14f427286c50792 0x1fda008c0f3090e)) (q (w 0xdde08c81110e06 0x150402e84f7055d 0x140c27c869280bb 0x190638188428c6f) (w 0x190e5e78637178d 0x13941918afd00ba 0x1c0c46946458a7a 0xddc32086450c8f))) (q (q (w 0x3cc2e084870022 0x46408887ec8023 0x19140e38b4286ef 0x231c41b837710ae) (w 0x4607985c10022 0x2d6437b866d1615 0x11ac57e8373108a 0x2f3c31b84d486ef)) (q (w 0x14f427283770faf 0x2eca1bbc32315fa 0x70c40088198a66 0x201242ec1bb104a) (w 0x217445c81c11032 0xce41bb8c2d08a2 0xc8c238846b0376 0x121c212816f0946))))) (q (q (q (q (w 0x72c56d437780aa 0x2176093886a9033 0x20ac40c8809015e 0x2bc40a487d884a) (w 0x20dc0e081cb10ee 0x21f4191837708e2 0x15c2f384250b3e 0x126c12e811b0742)) (q (w 0x4400a8017001a 0x1b042e083610946 0x3cc36283c906a6 0x2bc093887e8023) (w 0x15c21288b91036 0x1fec24d825d0742 0xd4c36081190222 0x11cc1fe883c86ef))) (q (q (w 0x13fc5bc86f7119b 0x1ca42bd854116b2 0x33bc09281290992 0x1c0c2b081c712d2) (w 0x121c1bb896710be 0x25544678941107e 0x139436283c90022 0x33a2008c0f30a7a)) (q (w 0x8dc10383a1084a 0xd4c360827104e6 0x23961918377827a 0x23ee2a080471961) (w 0x1a3c26f864d18f5 0x10ac21986ef0d26 0x384085490595fa 0x18dc2bb84c90e8e)))) (q (q (q (w 0x9ca3a3cafd11f6 0x2112108c0230422 0x8443a3890f8c82 0x2394498cb910e8f) (w 0x1cba49fc3610646 0x27c00e81610a6e 0x36c06e80b50fca 0x202401e8533162a)) (q (w 0x132440c81dd0e5a 0x49c2bb890510d6 0x18dc5c888cb11aa 0x191c02a84a306e6) (w 0x1b6c22783ee9297 0x1024158801d02c2 0x2bc05980b50fca 0x1b6e02a888906a6))) (q (q (w 0x36c04e809f10ba 0x14cc0f680dd162a 0x252c4abc3271012 0x24fc415810101ea) (w 0x20da4adc16f0b82 0x256e4ad88c711ca 0x1394321c64306e5 0x2c124afcafd0a7a)) (q (w 0x1b2c63986a10cda 0x1c843c3876f01ce 0x11c02187af0f6a 0x258c60b82ae92c7) (w 0x243c4b1c54115fa 0x121c4af853d09ca 0x13941918afd0fae 0x4944a547d78a7a)))))))) (q (q (q (q (q (q (q (w 0x1f5c4158957090e 0x9ca4a5c16f0946 0xc8c4af8063005a 0x256c4a588c7106e) (w 0xaba4a5c5c10946 0x1cb43da804318ae 0x11aa157c541008e 0x243a4abc47102f2)) (q (w 0x3dc1578957120a 0x170449f88e50422 0x241423548e58646 0x1c0c26d884502fa) (w 0x121c02e86451086 0x2e44472853d0fae 0xd4c36085c10646 0xc9c31b837289b7))) (q (q (w 0x1c84264873300e2 0x942b085630e5a 0x4fc29e81250252 0x20ac42681c701fa) (w 0x2d0c32248e59196 0x20dc42b81c701fa 0x128c4a588e509b6 0xf343ba44db8b82)) (q (w 0x4a443f87230166 0x1544578955024e 0x7b406e80db013a 0xc5c1868aa50a66) (w 0x40407a885f06ee 0x1b743fd437781fa 0x6dc12e81610842 0xf3622b8c2d0366)))) (q (q (q (w 0x10c322c4c30ac9 0x33bc3da87d30087 0x170425185410dbb 0x24fe0b7853d09ca) (w 0x21fc4b481dd0799 0x2f1c27a857d0af6 0x255449f8575179e 0x25a21e6c53d09ca)) (q (w 0x1ca449fc703107a 0x11cc092812907fa 0x259c42f81c708e2 0xf364aa8353079a) (w 0x2b4c0598b4d12cd 0x21fc0f280dd01b6 0xf345528533024e 0x250441f8377090e))) (q (q (w 0xd4c26d88af119e 0xf24008837780aa 0x257c41b40118d8a 0x9c40be80250fae) (w 0x14f4191847108d6 0xf345e088e4879b 0x10941ce823704ba 0x1704360839f06a6)) (q (w 0x2dac4af43cd81e6 0x22fc41788f50646 0xf362e080f3079a 0x240c26dc7031201) (w 0x2e4431b8bc70aee 0x23d41918b6b06e6 0xddc47c88bf105e 0xdde2e084a3079a))))) (q (q (q (q (w 0x7942278a7d1421 0x206c43f840b0a66 0x109445c812712ce 0x23f4360839f05fa) (w 0xddc45788cf107e 0x251a008c01100aa 0x25143728703123a 0x1a3c0be86490fae)) (q (w 0x1704191847108d6 0x21121bbc53d0abe 0x1d1c41b43cd8e06 0x11c41b089570276) (w 0xddc271c4e30646 0x11ac349868f07e2 0x1b6c06043778646 0x27404f887d0a2a))) (q (q (w 0x7b406e80db162a 0x239440c88090a66 0x109418283771056 0x170425183530742) (w 0x1b4c63340c18cca 0x241442883f11206 0x4ec27180fd08e6 0x19244af83731202)) (q (w 0xc8c349868f16d6 0x30445f882f11ea 0x30633285c10946 0x113c2998b5301b9) (w 0x7040e5887f1036 0xdde02a88af0376 0x27428a84510d0d 0x14cc0f680dd01b6)))) (q (q (q (w 0x22bc1bb8471154a 0xdde02a8305084a 0x49409483f50509 0x71c5a1847108da) (w 0xe84212837710be 0x233c41f88fd06a6 0x17542eb80c112aa 0x186430a80110bb2)) (q (w 0x1af436c86fe8183 0x10bc15788450aea 0x5bc4ab80f7084a 0x4ac41b82111262) (w 0x3cc2e083610646 0xa16095882a8423 0xe1c1e484a30422 0x4bc15742118d8a))) (q (q (w 0x4bc09a872c86ef 0x2f3c31b84c90a2b 0x4ac41b848706ee 0x14f4272832315fa) (w 0x10bc1e64377850a 0x1a4c34784e31086 0x199414283230256 0x170425183770422)) (q (w 0x20fa108c0c10c2a 0x186406082110256 0xf3c15e87788183 0x9c4139872905d2) (w 0x4f4094847108e6 0x3d408082118276 0xdde1918afd050b 0x906120803f04e1)))))) (q (q (q (q (q (w 0x6dc02882ff04c1 0x138e0ee8c2d08ae 0x11aa2eac83d1931 0x175e3c283d707a2) (w 0x175c350863f0509 0x90407a81010e52 0xf742ac42418b42 0xa843bb86a0850b)) (q (w 0x13fc33b45d98c7e 0x22b41328a991092 0x2cfc3f487f11666 0x13242bb8b588db3) (w 0x2a6431d866f0ef2 0x1b6459988ad04ca 0xc5c67787290fd2 0x1a82337c699061a))) (q (q (w 0x175c2b287478aa2 0x1dde67787290fa6 0x18ec59b82671531 0xd8409287768faf) (w 0x1684243853d09ca 0x2d1c4f448198d32 0x33bc00585d90992 0x158443ec1251093)) (q (w 0xd842d086991032 0x2066243853d09ca 0x2542271c58709c5 0x1c4446948b98e22) (w 0x1394092866e91cb 0x1dda48ec4870a7a 0x1dde09288490ac2 0x206445c895f1299)))) (q (q (q (w 0x128240cc48708fe 0x12d406d8513015e 0x247445c894c9263 0x159240cc8190646) (w 0x15046778bcf0fa6 0x12d245cc53d09ca 0x20f44b7491d8a62 0xff4388870912ba)) (q (w 0x71c394847108e6 0x122c45c81250252 0x22e24a5c619123a 0x71c3da87d30086) (w 0x252c02c813f19de 0x11fc2e0853d09ca 0x1b7445c4043890e 0x24fa36ec53d09ca))) (q (q (w 0x11c4239896707fa 0x71c09281290e52 0x10c4af89550dba 0x10e2e0848708fe) (w 0x1b762b284c3092d 0x33bc0e387b50fa6 0x247402c813f0252 0xf640c0493f8916)) (q (w 0x2cdc3bc83f508da 0x4fc39b826b012e 0x4a40e387290e3a 0x139449f88b9024a) (w 0x1704243847f0a7a 0x186418683170642 0x1f4c36e88b887b3 0x4a467781c70f6a))))) (q (q (q (q (w 0x1b7629e84e5027e 0xc1c2ed8c2d14b5 0x30400884b501b6 0x1b72008c35308be) (w 0x794008c01100b2 0x2a9447e887f0a66 0x10c185832307b2 0x16a409c88190b82)) (q (w 0x10e243847f024e 0x3062d4871115a1 0x30449983230eed 0x13941b085a10d32) (w 0xf6623f84870a7a 0x304499832312bd 0x121c23f804307b2 0x49409488488087))) (q (q (w 0x30629e84e50ac2 0x13521ecc04311c9 0x199c24985db98e6 0x191c46a4777914a) (w 0xf6446787771033 0x13941b085a10182 0x10c46584870a7a 0x1c042bd88d48eef)) (q (w 0x15046778bcf0992 0x14f427288d3127e 0x232446286191196 0x239432188ce91cb) (w 0x11fc29e84e50eee 0x190e02188cb090e 0x153c2718bab11a9 0x49409f884908ca)))) (q (q (q (w 0x304498884d00b2 0x17042d0888b0c62 0x14f427285a90d8a 0x14cc18588bf090e) (w 0x20240f2847f118a 0x49c43588cf064e 0x30400888c88183 0xc9c404853303ca)) (q (w 0x190c18583d9119e 0x121c2d483610272 0x11fc462812710d6 0x4602188bf06a6) (w 0x120c12083230cdd 0x4407a810106c2 0xba420184688087 0xa1c138824b0536))) (q (q (w 0x1d9c060c13b027a 0x3f439187210f1e 0xd84094810101ea 0x1c44384896e8483) (w 0x13143ba8b5907b3 0x2dca321c541092e 0x19be41e857b05ce 0x18f42ec47778eea)) (q (w 0x23943bb83d891cb 0x2c3da87f10c86 0xd8439687230e52 0xc5c34480f50202) (w 0x11fc1208129061a 0x25a438189668483 0x2de41918b590c87 0x1ca400588e50422))))))) (q (q (q (q (q (q (w 0x24c607a81010252 0x190a4a5c70312d1 0x3045bc83230cde 0x1fc43c7876711ca) (w 0x1c8c39087290016 0x4f40948cef050e 0x3f449880f50202 0xd8400880430482)) (q (w 0x106c2b88af28087 0x3040ee885c8183 0x234c22f81390d8a 0x3f442680f30b52) (w 0x326a008c0430022 0x10e1a2812f0c76 0x3032008c12b0021 0x2c7422483970616))) (q (q (w 0x245444183a31692 0xe8c48142419202 0x81c37c837d122e 0x190e13882730b96) (w 0x190c1928a310db1 0x190e1a3841b0e06 0x904321871510a5 0x190e09f81bb03a2)) (q (w 0x217638a86f5122d 0x18c425a49318e06 0x2d2458e85330676 0x245440f888315a2) (w 0x19449889011312 0x1e141eb864300b2 0x14f42a885610d42 0x442d483610d8a)))) (q (q (q (w 0x17042458127024a 0xcee2d084830a82 0x1e121ebc4131885 0x245a142c69d050a) (w 0x1b2c318c7030e2a 0xd8429d82850d42 0x218c0ed82408c87 0x190c0edc9151106)) (q (w 0x1d6419d80fd027a 0x33bc39087291092 0xd842d084870906 0x49c09481250022) (w 0x240c3608b1e8483 0xcee226870512a6 0xcec226c703122d 0x190e38889108677))) (q (q (w 0x1bdc21f8b2706e6 0x1b042248b1e86e7 0x1b3438a83729263 0x49c008833b0de2) (w 0x31dc27f87210f32 0x494094847f090e 0x220a1b9c5410482 0x254448089151262)) (q (w 0x49c00883731263 0xb8412542418482 0x21f21b9c26f04e6 0x1a641208361179e) (w 0x21f62d08483090e 0x24544adc70d12dd 0x21242bb895f8c62 0x121c241887d01ea))))) (q (q (q (q (w 0x441b085a10d32 0x13f43c048498482 0x2f3c2b288b90f92 0x113243ec53d09ca) (w 0x24345e389e18af6 0x27e629e84e5179e 0x2cdc47c8207169d 0x15ec2be833a946f)) (q (w 0x27e451b8bc70677 0x121c29e84e5179e 0x2f1c2be893093f3 0x139424389f912ba) (w 0xdca4fcc53d179e 0x4a43908767027a 0x2caa51bc0f50202 0x1b1448a8a4187ae))) (q (q (w 0x81c07e80f30272 0x212400889f9146e 0x2d744804a5f8482 0x28dc1038a5f0e2a) (w 0x21244fc80f301fa 0x90609580110482 0x904424cb9f1181 0x24342ed40118022)) (q (w 0x1fd403b8a088483 0x30b412089168bb7 0xb413782370b96 0x123c2498a43004a) (w 0x13942a08129024a 0x21c409588ef0a7a 0xa5c3c249f9824e 0xdcc3508a098436)))) (q (q (q (w 0x2f1c3b387610aa2 0x1ca43de806b091a 0x4ac6778a430e42 0x13942a08129024a) (w 0x185411b85e2946f 0x94016890704de 0x1b042d28a370902 0x24242a0848b1216)) (q (w 0x297e09588ef121a 0x4ac477835313f1 0x27e61b0853d14be 0x29ce37286c90de1) (w 0x1f0c2908c6f0c85 0x27e42b081c50f02 0x172c5a18493121a 0x290c012802d04de))) (q (q (w 0x4941b08a5f091e 0x150429e84e50252 0x1c444b449f9922a 0x240a53ec70314bf) (w 0x29f255cc8fd0e02 0x172c19184650dee 0xb45a1826f04e6 0x2af62478a43004a)) (q (w 0xb843b483170ee9 0xb4137837304e6 0x2d545ac8a37004a 0x28da576c1290256) (w 0x494095800b11ca 0x71c2b24a378252 0x1ecc24b84c315e7 0xdcc3b3876d0f96)))))) (q (q (q (q (w 0x1204012802d1686 0xd8455e8aff946e 0x4a4092812b0a82 0xd4c6164abd89ca) (w 0x2404441896f160b 0x172c23286f71617 0x2d0c1378273046e 0x123c5218025005a)) (q (w 0x27e455e8aff09ca 0x15041b0853d09ca 0x49c09481250256 0x244431a824093f3) (w 0x157c53986490caa 0x64c0b085da8483 0x203c58685710a66 0x290c26f84e90196))) (q (q (w 0x124c1858907015a 0xdcc139823b091e 0xf5c103822d04de 0x1d9c39d86c51482) (w 0x214c43885410e42 0xa5412545db9212 0xdcc625821b04e2 0x176e2ed89148c6b)) (q (w 0x1ca45ac8b790421 0x11a255ec1250252 0xa5c14a82bd0886 0x2c2a221cc4b0436) (w 0x9bc11b8aff94fa 0x176c1bb8abd0886 0x2c3cc876111ca 0x4ec09e87210e52)))) (w 0x27e407980fd0202 0x4ac00883610272 0xdde0938129024a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32038674289823494663454724),(4,594282856124500891624589729940),(5,220453289377796),(7,98966516727957),(8,6678478025947689558041),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,66498889919009148548358277),(33,2089338280267766676190562627928068),(36,14499618274628734648349),(42,235),(46,1739665035941931599254469437933486685456506884),(83,66800826099900788803485832),(88,67102135285160803283640455),(96,42041865968838363126800992145794859156),(97,67128589915632638437114098208506978321),(106,6494006103054195196039),(118,42208100642526010571310295726876237979),(127,15053043121985788936263),(142,1071984270166769830),(144,564556275180358766082282168468),(145,1031423831812808851),(179,76773873955536453938405523),(196,554003234286264358),(198,65289410679069454651039877),(199,56826191963905616159858828),(237,5111615385848874990932936051884040),(239,6789163014883583885457),(240,7969862735736350122120),(244,7674552683927042113669),(250,1121523865061089433),(251,7416419872882147139732),(252,7969898756287098986644),(253,69825565777970),(254,8191178623676855869582),(264,2150192929162064064865717887057924),(265,4685981958661636603942),(267,454892702778163205),(268,10773348923201055662084),(269,10773348927599370608644),(273,828762948495548575),(279,810742502202318980),(280,75264044833085625088704680),(281,1026919682362613892),(282,1026919682631049348),(288,2821355998167508713350287552233645715925499932),(290,10846928735012546469894),(291,10847144907794660253702),(292,10847144912192706764806),(293,10847144912193109417990),(303,609136625549358428175966994566),(304,1035923583082487942),(314,1062975418020470951),(316,8781695141208258961583),(317,468430992672546863),(318,454896551270432809),(319,4169450606598961078320),(322,1000283964893958972723050209298),(323,3837377666631099293704),(335,75564874335441879613825181),(337,1806001728584532012),(340,66497856775239681491280019),(342,4989943235025432809177219735035940),(343,2292169807571886829347683965222916),(363,38884422116383384638206448489983058068),(371,13503521126143398363185),(382,1107986675685302447),(388,71937838568131166416920721),(408,8633945523490613698722),(412,468429893160902701),(413,76471236271399372254085174),(414,1085497267937943716),(416,727945316943233637798138675225),(417,1080969475564830864),(418,495452590638030889),(424,14351828127814722674706),(431,1121499673590669476),(441,727940178934492589958258294790),(443,475423685177574589033653542937),(459,104465954168998),(463,1107989974287311029),(480,833231906056503320),(486,139098422493208),(491,1139514621720789020),(492,1974398),(498,9298023808193998979227),(499,549711270947254738864305225870),(501,140200686051509),(502,1108009767241474203),(514,1031430430090764457),(515,8633945525139679756445),(516,8633927506343123763357),(517,9335106447525834768546),(518,9335106447525364908189),(522,7084378484500895105049),(524,617050326306177060),(528,113260906021007),(540,572024229194063903),(545,432887690101111092669778090388451341090820),(550,139101106847808),(552,9408893424920318804130),(571,896305396087570564),(572,63777626210742465494925444),(573,124804368744580),(590,126457663258823),(591,113263121064070),(592,126457663250566),(599,1747447788750864412),(612,1837526928123871308),(614,923326993851793540),(616,932334193106534532),(617,8080394567646673240198),(618,3911128627875028762652),(619,986377388634980484),(620,38387305910401200653172764),(621,17114251318),(625,77077507326963115900526749),(637,2832407001667971904201335910723825202897256452),(643,69826572312649),(645,1144046262788169902),(650,27447975940),(653,43865984355344027380876936729304547332),(659,4746623650774252489188737853563013),(668,14631461010),(676,1121522214787014809),(686,1139548704904274066),(693,9335169515514481582200),(709,262474420123940274566078980100),(710,122105418945716624359235621),(721,213861857525859),(723,15436906723),(726,8191345279405808418961),(746,122106193749526507300593708),(747,122103906101030099490308114),(748,14757877198007464001554),(752,9150490359409638965264),(754,497706605884873588310320414736),(792,16979574848),(794,400220582430492951235215441899464352120836),(795,508963938873499696),(800,17114005528),(801,139101106733120),(802,1567303802917847068),(803,17114136616),(807,1639371844329701452),(808,1639371844329504812),(809,1639370194458083372),(816,1080994217999302828),(817,138554573168781),(823,549957119701187067130858567262036138795052),(824,38387490413869084560539692),(825,13503584177088541540430),(826,13503521126143398363182),(827,13503584177088541343790),(828,13503584176538181550126),(832,9408884439714182586569),(835,1144046262788145326),(844,544992186538991623),(851,1135032463845695593),(852,1112492474403037348),(856,8560320690526457495684),(858,1148519072331612326),(865,15053115179580162523212),(872,1751969532534800442),(876,67793183668256112895965507194083221545),(877,277700821169431406551924067374575217836072),(878,30830265024067379147112452),(901,8456634432),(910,213856219611140),(911,1148555905367113890),(912,216055242866692),(913,218254266122244),(914,8191210155471317229725),(915,1751958533056086060),(916,222652312633348),(917,3318039),(918,224851335888900),(919,945855437886095507),(922,3350793),(927,3318031),(928,3350799),(929,15717068780756244143063044),(930,3252501),(931,53882311630898),(932,3186967),(934,3252503),(936,833250047998459944),(942,3350817),(945,3350821),(946,3186983),(948,3252519),(949,3285287),(951,3350823),(952,1769972931565568044),(953,14646976032994075500562),(954,1783483730447679532),(955,4505289598187145591626515121654793243092959276),(956,1819512527466643500),(957,1842030525603495980),(960,1751958535203831884),(961,14499402080404399087634),(962,14905230450026009223186),(963,1769972933713313868),(964,1806001730732277836),(966,3219773),(970,3350845),(971,3187007),(975,1012673340068401136490722476062),(976,1067410293070250020),(978,3252549),(979,3285317),(980,3318085),(982,3187015),(984,3252551),(985,3318087),(987,1824016129241759820),(988,218259904036963),(989,1783483732595425356),(990,224307217989731),(991,222108194734179),(992,1801509128435875898),(997,3219805),(1000,3318109),(1003,3948071662766717739017),(1005,1837537925454839866),(1006,1819523526945357882),(1007,3219821),(1008,869295344739147911),(1010,756685010740740136),(1014,1026900988382969956),(1017,900800198816596040),(1018,864771401797632064),(1019,138548264091780),(1020,1143994578694602878),(1021,1080944183911415920),(1022,819735405523927094),(1023,1035908187637710950),(1027,8634116662475946909868),(1032,684627416702812184),(1035,8486263457566811160592),(1036,11275321384),(1043,1085494517279432839),(1049,810728206269186100),(1054,14905541226988472623148),(1060,11274813480),(1063,98966515687445),(1070,9372085467226695008318),(1075,1139543212447015138),(1081,711649014467035166),(1086,3911137600985865814020),(1091,2150079035656061487387155575750660),(1093,66527366520839),(1095,8523224525002509770911),(1097,1085493417767805061),(1099,3984965149811403989012),(1100,1837528577726980174),(1102,454893802491289620),(1104,6752269527285920596103),(1106,572019281996062790),(1107,9335097462319832539309),(1108,571992890025443359),(1109,905324690842787976),(1110,544994935452770340),(1112,35737282273297),(1114,4021840617514677665836),(1116,315267368756609028),(1121,110016271317446433922424869),(1126,1000293939048362538834831081501),(1133,1134992872366907445),(1138,1801498678444589074),(1144,262461424171356899302904479748),(1149,3468222088432792543236),(1154,314470925970268386223679070256),(1159,10201579544),(1164,1117012568181407864),(1165,1085495068042272904),(1166,1085495067035615368),(1167,8560329705973257527462),(1168,8560329705973257527465),(1169,455617247499249269109257183326),(1170,1116972980930379896),(1171,32989040254996),(1172,77077654905422054654574754),(1176,9297974220761556500510),(1183,2687555611858365149604551394885566260626751492),(1189,139104328073328),(1195,292768063861006357),(1197,16913014910),(1199,1032256),(1201,1416251145018575834748782870405611900423708676),(1208,8855473083358559150134),(1209,6936804533563372576901),(1210,8523332621290513440904),(1211,32989308690457),(1212,172881056695165467609009314812748277792772),(1213,631423777164660390964994629766),(1214,1071984270166614182),(1215,572024230469492798),(1216,8633995070234212688029),(1217,833265441161150488),(1218,1067452075250319412),(1219,2039872),(1220,138549270151198),(1221,972878685253345416),(1222,32039854985043497118449708),(1223,495453140528439366),(1224,119307280253000),(1225,119305065267224),(1226,12080578612),(1227,833265447134494760),(1228,508942496182009897),(1229,7969822186295729324062),(1230,1148519072331514015),(1231,1148519072331612319),(1232,8597047484457519939624),(1233,1270082716897075218),(1234,1121531562515046584),(1235,977386682523910208),(1236,1144033612632408136),(1237,977367990826237982),(1238,833250051756556328),(1239,572024229194113079),(1240,1992383481144800231428),(1241,1112492474403037332),(1242,30239925592079),(1243,8191070527389791625358),(1244,9335178522163913654413),(1245,977366891314610204),(1246,30240126828564),(1247,846777897163399315),(1248,8523472911),(1249,1148522370933645490),(1250,855785096552456327),(1251,571992890830749727),(1252,833250047327371304),(1253,6825997952930667626524),(1254,1053947328648847525),(1255,833250050884157480),(1256,833258850064728118),(1257,8855464059666629992472),(1258,571989054014914226403918758020),(1259,9334881264245931221140),(1260,855785096552505513),(1261,810736453880905780),(1262,1044936279962443912),(1263,8523301086745796616327),(1264,1139516265216991296),(1265,7969898751338826858641),(1266,4685941425712683999273),(1267,65289410679057909577621637),(1268,262474421636748946586841694212),(1269,3800484172986658922532),(1270,76171182126846890114564300),(1271,32040223973969267557728260),(1272,828762948898160788),(1273,1139538264443338957),(1274,34088551882790),(1275,62871706505693199774892168),(1277,609137228278080628430688477332),(1278,9224412492627606724791),(1279,3837377660034230853670),(1280,4169419059958408093734),(1281,631420149206582906963197501602),(1282,571992890495377446),(1283,125357748912192),(1284,8194816467083355486296141260275716),(1285,125357748813876),(1286,125357748830262),(1287,292763116058705949),(1288,846777897297813668),(1289,9076816013242425368754),(1290,8634116660276118233255),(1291,15302459397),(1292,8449437548707872874653),(1293,1121496924677243028),(1294,127558718603301),(1295,3837386668333064380454),(1296,869298644079460514),(1297,1130506872711053460),(1298,1080949679992283157),(1299,1121499673590669445),(1300,828761849185280148),(1301,29140413874201),(1302,136901949841589),(1303,9335097462319832473764),(1304,69825297104947),(1305,69827176177695),(1306,238708374114467845),(1307,2109623168774401838781535717892100),(1308,62870525954606529082695816),(1309,8523260544995784310824),(1310,136904701452472),(1311,8191075032088595030158),(1312,42041865879703355272616307409218437148),(1313,3689691127897217089540),(1314,8633913993345218396301),(1315,623979815286658158755778363540),(1316,8892303531561723437192),(1317,3837251556495415623705),(1318,819740897712480277),(1319,572024230469492830),(1320,262466865186095392525568417819),(1321,1121523316177813670),(1322,631419243840446821342454792354),(1323,7084401004151521427520),(1324,9076694401758298259591),(1325,1144046262788087982),(1326,1139548160517701693),(1327,139654956302448),(1328,7969822193993922060423),(1329,4685981958661636407358),(1330,552178688360620756272785014926),(1331,139654889455711),(1332,972878685320454277),(1333,1121523316177961144),(1334,6936804533563037032601),(1335,1139532214645030940),(1336,75564874335441879278280861),(1337,76473265944723366846775390),(1338,9076843046387409870919),(1339,66497856896837421320347796),(1340,1080973869248733255),(1341,62870636653088118829883528),(1342,16979574896),(1343,9076843046387410083975),(1344,1022420481855627428),(1345,77077581330140232613699719),(1346,1022418282630906004),(1347,1080989263015518249),(1348,1040432681274720391),(1349,8191210148874247463057),(1350,5152341176556097520720912282042516),(1351,9298023808193663434908),(1352,8449433044008532385925),(1353,9076874545743393079471),(1354,626473528607488226524638052514),(1355,4685981958109867147281),(1356,495453140528439334),(1357,1040435979876753589),(1358,4685765761686575513631),(1359,101167352037439),(1360,101167351193639),(1361,571992890360979485),(1362,1080943079768596521),(1363,1035933472311009344),(1364,8191183131675536392351),(1365,77077654905422054855901346),(1366,8892123365033083240584),(1367,941309501624598536),(1368,572019281995833382),(1369,9297726496392966553624),(1370,1135039057156775977),(1371,1035937877538168884),(1372,1139510769739497526),(1373,85772108734599),(1374,2576128494387630235082312911069188),(1375,1824016129577287711),(1376,1085495068914893005),(1377,977380085454143540),(1378,6912983113),(1379,869295895434543263),(1380,8855301925678172479529),(1381,1080973869852729385),(1382,1148519072331636895),(1383,16912924830),(1384,16913301704),(1385,125355601207437),(1386,8855473082259450224692),(1387,139653279187070),(1388,131953610063903),(1389,508942496181780497),(1390,824258248953766021),(1391,8855464075059792781364),(1392,9372026978707803414633),(1393,8855464076159304409142),(1394,1080989268317249641),(1395,1135039062794510441),(1396,1080990362527146085),(1397,4464621031974131597329),(1398,21103604056254313884186725765232271385),(1399,21103786615273720946204201115187200004),(1400,846777897163571333),(1401,105179977806236200443584537),(1402,262474420308376188456381071364),(1403,752191854459879465),(1404,33539064520742),(1405,3837206524347902402568),(1406,62129588469808),(1407,6678469021497750372382),(1408,495453140528414793),(1409,5963285945831363328468749115490310),(1410,1148518522441482399),(1411,617050326775963684),(1412,743169262042349609),(1413,9297974255950089338910),(1415,981897982156210240),(1416,69822679752751),(1417,1144034165945630846),(1419,1067415241476603984),(1420,4685981958661636636742),(1421,9408979012556504359090),(1422,58337607596435821894566047),(1423,1107991623957405877),(1424,6789163015433339699335),(1425,4685981960860727042128),(1426,69827176046639),(1427,69825296998447),(1428,8523702334),(1429,614076294861681134167680811156),(1430,4132561614353581309996),(1431,4132561614353581310001),(1432,69822948237350),(1434,1139516820879220884),(1435,58830852235300),(1436,262462330902642123870004674578),(1437,1107986125593821247),(1438,57181517660167),(1439,468430992873758767),(1440,9334921795542864658580),(1441,22542136057861),(1442,172882219891470141118145841943729028612100),(1444,106115557138460),(1445,54429382639636),(1448,6450120727607505751609721829572638),(1450,8523702366),(1451,69825297104955),(1452,69825297129531),(1453,8456593472),(1455,6936791021115223023769),(1456,19647221428669554555518988),(1457,3837283095438648746009),(1458,67077122334770),(1459,328785314934104084),(1460,9076838520244908998831),(1461,3837377657284981891077),(1462,106115557138606),(1463,105011884277854),(1464,70124486763719268796407943),(1465,69826370846779),(1467,15053047628335000698926),(1468,14905446628855839596585),(1469,70729207927946364633497759),(1470,626468995135826796303411855517),(1471,3837377684773309620260),(1472,131400163115070),(1473,4169459613798752714797),(1474,103366442524835),(1475,869295895300300828),(1476,1080983771162443888),(1477,846776246755033235),(1478,8412548563055132721192),(1479,463906499438460975),(1480,508963939276136496),(1481,1080994217999343788),(1483,74355948497810652570968233),(1484,3431364642826690428934),(1485,98966516703367),(1486,67102983767833649421090950),(1487,12953387048),(1488,579421832443704351003906195496),(1489,609131788111892360949530787975),(1490,8855464068462723014696),(1491,65288783476248604302254213),(1492,7969822189595405721735),(1493,572019281996005438),(1494,8560320675683117596820),(1495,38085074455495893286748190),(1496,9113515823514512384134),(1498,12027777091697191215110),(1499,9335178527112722612397),(1500,314470926044023834573084803116),(1501,8892375604550803300525),(1502,8855193826645483528232),(1503,136905037242597),(1504,6678478045741919027240),(1505,9187519006128649724039),(1507,3911115110478942248964),(1508,67102393580122876314640519),(1509,4169459613797343305745),(1510,508966138433806372),(1511,6376087572),(1512,8818543570815791923359),(1513,8449455562006669197445),(1514,74357719601440902302261449),(1515,8191286718315256610975),(1516,8449455562006065258644),(1517,8191345279406211408032),(1518,8191295734861366821023),(1519,32988906012701),(1520,8560320698772794704004),(1521,8449478083853298245780),(1522,7969898750789071044753),(1523,972878685253345428),(1524,292768063391268881),(1525,9335137996365948010660),(1526,292768063861006353),(1527,508942496181755921),(1528,534848433545741433865466085508),(1529,69826370871355),(1530,972865490711019612),(1531,127558852845732),(1532,8117540284314816872607),(1533,571992890830938160),(1534,9187586561223779877033),(1535,4169459613797343305769),(1536,999887088878043199),(1537,7969822201690503487641),(1538,564565947324812474809859645588),(1539,7969898751338826858631),(1540,70126220762165797121491079),(1541,76771438552926975259410462),(1542,752158315597078536),(1543,21761550277852453192908804),(1544,70126220762173494038659208),(1545,7969898764533436194951),(1546,1067415241073754160),(1548,1148524020201087142),(1549,1040432681274720425),(1550,98410317651988),(1552,4685981960860727042096),(1553,13503584176538181550119),(1554,7969898764534040232089),(1555,905324691513933977),(1556,14647174191377277050886),(1557,810740302977540228),(1558,1148518522240155807),(1559,846777347407683732),(1560,1031424932129874068),(1561,17614360193288141120020833650325110788),(1562,1144046262788145329),(1563,8449455565305607004329),(1564,8523251547150365376678),(1565,905324691513925785),(1566,855784545857093785),(1567,57179906842632),(1568,9408924972660920205478),(1570,727940178971584252433408524294),(1571,1040457421293019305),(1572,224853684822022),(1573,10773348927599706152964),(1574,42041906548524034904347471845721915551),(1575,1053962173599522951),(1576,1080990362527146057),(1578,579421832443704351003906179112),(1579,12027736547755672788998),(1580,311992930050048777951050612756),(1581,70124486763722567666942116),(1582,74357276694911356073320595),(1583,74356059178275094828277929),(1584,4990047236500344252625270697410694),(1585,77078245480481981489201327),(1586,247726568686919684),(1587,1139548160517439645),(1588,869295344739205279),(1589,508963937866604583),(1590,3984965149811403989017),(1591,279807698175908521207222878284),(1592,7969930299079226695815),(1593,8523726939),(1594,999886538786611342),(1595,30830486416546749686530052),(1596,999917878492004372),(1597,38387305910391852656607276),(1598,70124486763723117422649479),(1599,1121532109115932726),(1600,9150292209824074612856),(1601,30829305680793252013326340),(1602,1135008822264774680),(1604,44863351597381040143491275976083636230),(1605,9076870067985376010409),(1606,901254202360092743365554438185),(1607,344404972296493977741264959513837593444509),(1608,626473528607488226524034048162),(1610,30224768984008543076139012),(1611,262460819745340580137078677510),(1612,69826370986046),(1613,32039854985043494433767428),(1614,1220700),(1615,8560118009301034123397),(1616,8781690621112601616550),(1617,8744747577974843482260),(1618,1107986125795221657),(1619,247606143699950350403966746630),(1620,65289410719601851297374341),(1621,8523472969),(1622,3689794711241959579669),(1623,846777347407683748),(1624,1918587497650908610564),(1625,5172633493308538258687149508755618),(1626,35737685082141),(1627,32039854985041845166325764),(1630,1071983720276615337),(1631,113263121064073),(1636,262474119257666047147497807878),(1637,463904850171043881),(1638,32039854985043496916893700),(1639,6174449689),(1640,129757741858853),(1642,3837386668332997222408),(1643,1040435979809603750),(1646,1630302),(1649,7969822201690503454867),(1650,17614380569782094377957894817226833924),(1655,27447730180),(1657,824258248618221716),(1658,572008833883758630),(1662,1121515618052923526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49451b848f1485 0x176e27285410252 0x240444183a3158d 0x27e63b783728747) (w 0xb413782370745 0x14f438a85db004a 0x28de093812b06c2 0x4f40edc71503b5)) (q (w 0xddc22f8a3701fa 0xdde008812b024e 0x23945b184f90991 0x4ac677800b1486) (w 0x1e0251bc53f024a 0x1e02563c90d13c2 0x119453e857b1652 0x15943e48ac70646))) (q (q (w 0x2dcc2e386a0961b 0x15ec58545c787a2 0x8dc586895d09aa 0x14843338c6e9617) (w 0x2b1c38887c31222 0x71448a89e1089a 0x49c0958b0b038e 0xb4139826f0902)) (q (w 0x139451b8b43004a 0xd840088bcf0252 0x245a585c3770a7a 0x2c164778871160a) (w 0x15ec582832315fd 0x1d9c3b588e50f0e 0x4940958b0b06e6 0x9cc1378237024e)))) (q (q (q (w 0x139451b8025005a 0xddc5e781290a7a 0xe8a57fc3610022 0x2bfc13782370e2a) (w 0x49c51b8025005a 0x2f3c00883610256 0x14f4272812906ee 0xac405880a495ff)) (q (w 0xb4c0b081630fea 0x65c5208193006e 0x214c48a81dd0836 0x15444a88ef10e2) (w 0x1b342e3846c8163 0x312c5bc826f0856 0xd4c271442b8422 0x23bc4388853122e))) (q (q (w 0xc8419185228b8f 0x2d8c2e3844304e6 0x28dc52184c30aee 0x1f143cc853f024e) (w 0x1ca43b086350b82 0x4ac09487210ece 0x15c448a45c786c2 0x160421588530162)) (q (w 0x3cc2ba81390d8a 0x23943ea813b024e 0x1ca43b086350016 0x4a409e87210ece) (w 0x12fc26e83610256 0xddc00885c7097a 0x4ec07a810101fa 0x76a058caff027a))))) (q (q (q (q (w 0x4ac07e80b108be 0x2c657f813d024e 0x1a820edc44d1229 0x1d8431a43778fba) (w 0x10ae39087290ece 0x9ba2e3c47d18ed 0x1d8411f8cd51896 0x25ba51bc72918ee)) (q (w 0x188c48e4a4194be 0x2c1638a890095ff 0x240a585c71512b9 0x1672586c9010e0a) (w 0x9c258ac5170376 0x1d1a599c26f1896 0x1e1424785650f7a 0x33bc3948a430fa6))) (q (q (w 0x4a4092812b09ca 0x2bc4fb8018968f 0x1544048bc10bca 0x58404f8c5493ef) (w 0x16144fb8193032e 0x202429981dd0b06 0x61c06b49f780aa 0x2f042f280af0362)) (q (w 0x1b6c0fe41b19012 0x8a40b1809f0562 0x7f61c18193032e 0x202429989f70362) (w 0x94462813f0396 0x106c5a380210902 0x231c444836111a6 0x4ac45f83530abe)))) (q (q (q (w 0x2d6402a884d03ba 0x49c435853d0022 0x1f922f2c0b10a82 0x5845e0840917a6) (w 0x138c0d9825d04b6 0x235422b8c2d0b0e 0x222442681dd0bca 0x49c4358011118e)) (q (w 0x2c409588bf06a6 0x129c52145e580aa 0x71c2f246db804a 0x49409486db027e) (w 0x14f427280110a82 0x5940b08ba08bcb 0x20240d9825d0a5e 0x19c22b8c2d09c6))) (q (q (w 0x152c25588d518f2 0x128c27a84f90af6 0x1b146778a430992 0x139446580110272) (w 0x7745e785750a7a 0x4a4092812710d6 0x22fc1a985e50a7e 0x19e02a80b10256)) (q (w 0x1541a9888903f9 0x10242298a8a83fb 0x202429981b103fa 0x94462813f0396) (w 0x22fc03380210902 0x4446388890256 0x17942ba853d0abe 0x2c4093886b03ba)))))) (q (q (q (q (q (w 0x9409f406780aa 0x33bc36188d48363 0x4fc46980250e06 0x2f3c033884d038e) (w 0x14f427288cb0bca 0x19e05888490162 0x234c3888b23119d 0x31dc2e084e311aa)) (q (w 0x122425e84df09ce 0x1b2c40c44e386a6 0x1ef426482850d42 0x138c247847d091a) (w 0x22fc46583610a76 0x21342a087ab0e52 0x8a40fe80a489c7 0x106c1c18197045a))) (q (q (w 0xd4c26e88d30ae2 0x7f62ba886b03ba 0x145c2ce857111a5 0x290c25184ab0a96) (w 0x3cc46386c503fa 0x15d4426886b03ba 0x22fc43584e30a7e 0x4a4093813d19de)) (q (w 0x40400881390256 0x2c403380fd01ea 0x19e38688d48023 0xdc41a583390801) (w 0x27fa058c8d9041e 0x2de43c28c730b96 0x32320fec4c716b2 0x138e107837107f2)))) (q (q (q (w 0x1796436899f11d9 0x138c1fc8af51401 0x138e10783710696 0x7f427185e511ad) (w 0x168435083470162 0x130c263855118ee 0x2c639487930aca 0x49c094812b08fe)) (q (w 0x1fa43e9853d09ca 0x5bc092854119de 0x904176827083fb 0x74420a840d061e) (w 0x49c4848895122a 0x90602a82df02de 0x2de452582e908d5 0xd2c1b187790482))) (q (q (w 0x131c2a886a1068e 0x1d6467787d30aca 0x1efc246813f02de 0x123c1b982090e52) (w 0x1b6c39087671486 0x13942a08129024a 0x7f429e85db0256 0xe6c21286f883fb)) (q (w 0x28ac36083470d3a 0x83c22684ff1216 0x23bc48a84c913d2 0x9062a0890d11b2) (w 0x138e63b87d70991 0x2de42f2c8cd08e1 0x1c0c47647d796b2 0xdc2466c8eb1033))))) (q (q (q (q (w 0x23344fbc20f07f6 0x4fc27184c50fae 0x2c42b08241038e 0x14f427281270256) (w 0x1fa43e981290e52 0x11fc092854119de 0x90641e86f48163 0x1594381855110ca)) (q (w 0x138e42d885310c6 0x15840e3890d178d 0x8242718541091a 0x290c09f848f06e6) (w 0x7f405885db0db6 0x1c8439487d30ece 0x4a4092812b19de 0x2c629e84e50a82))) (q (q (w 0xadc20082a30f21 0x236451583710696 0x172c37b41fd921a 0xdc44668aed0547) (w 0x138e2a0846508ce 0x7f442dc17d06e1 0xb8429e84e311b2 0xb45a1826f04e6)) (q (w 0x2c60588487004a 0x238c46c8abd1199 0xf2c05881030202 0x2c636281390022) (w 0x1720fec71511d5 0x5bc2b0831113d2 0xd2c32884010ef2 0x28ac1b88639058a)))) (q (q (q (w 0x11fc0fe8c6d041e 0x33bc3f4845f0272 0x4a409287290f26 0x33202ec53d09ca) (w 0x1de4187827105d6 0x131c2a886a10696 0x138e2b2809903a2 0x10fc38186f912c1)) (q (w 0x18fc14e863b12ba 0x15840be8bc712ee 0x1efc1b9820909c6 0x4fc24784a5091a) (w 0x1742ed86db1486 0x1ca422f81270256 0x1d9c3ac8cef0fa6 0x1c7439b87210f32))) (q (q (w 0x13940948541024a 0x40c0fe405d8a7a 0x131c2b2405d80ba 0x1e2c3c987270fa2) (w 0xd2c0be82b70802 0x117c0fe8a2b06e2 0x176e2e5837289c7 0x138a525c4931319)) (q (w 0xb4137827305c2 0x18c5a1853d09ca 0x44058805d0202 0x23342bd8bc680bb) (w 0x13945e780b191c6 0x15ec20a44e38a7a 0x21f467783fb0992 0x28ac1b88639068e))))))) (q (q (q (q (q (q (w 0x13945e78c6d041e 0x1322271c4e30a7a 0x4fc27c81c7121a 0x290c45c806b16c6) (w 0x4a4092853f19de 0x138c29e84e5179e 0x4e4008805d0796 0x2c5409f44e38d8a)) (q (w 0x128c0358b630a96 0x4e4092853f1486 0x13942af81290aea 0xc4431b48b98a7a) (w 0x1de43f484c90ca2 0xd2c19c8cef0e52 0x16ac5158371069a 0x7f4636820f0c72))) (q (q (w 0x14f42728bcf0252 0x4427186c51172 0x1c4447344e380ba 0x1e1245cc3230c73) (w 0x7f446c4abd8e52 0x238c45c821095db 0x236408180f511d6 0x7f427180110206)) (q (w 0x84600884e30206 0x26740e384d911d9 0x238c09c83cb11b2 0x2f3c46b886d03fa) (w 0x1745a181a10256 0x9bc11b853d09ca 0x1b140088101005a 0x31ea26cc21100c6)))) (q (q (q (w 0x4e41e58415121a 0x1d9c2e68372882b 0xb844c687710a06 0x2522271c26f04e6) (w 0x21ec2e6844919ae 0x1054271863b11f2 0x1a7c1a58467056e 0x13645158371068e)) (q (w 0x9bc139823705c2 0x684272802d0a7e 0x2d0c29e8bcf0256 0x844000810100c6) (w 0x176362801100ba 0x1324637876f0bb5 0x1234264406384de 0x4a40928cef1486))) (q (q (w 0xfe410a83708343 0x1bdc2a880fe8423 0x1ca407fc83d0dea 0x121c1088cef042b) (w 0x4a409284e50206 0x23242128806882b 0x3fc24786f50566 0x6843948a430aa2)) (q (w 0x49427288cb19de 0x15409588bf0252 0xdc42318a3081ff 0x4fc07f802d1456) (w 0x191c46a84150db6 0x139446588c10796 0x150445e81030a7a 0x4e40088129024a))))) (q (q (q (q (w 0x1745cf805d0d8a 0x945798a3481ff 0x13243c08cef0f92 0x230432388d50af6) (w 0x2f3c29e84e51196 0x17445e810301fe 0x1441d044d98022 0x23240b086c10fca)) (q (w 0x1a7c0be8c45109a 0x28d45158371068e 0x33bc0108025005a 0x22fc09481030ede) (w 0x138e093886b0256 0x138c264857b00cd 0x79c22481b3036e 0x49c29f88bf10d6))) (q (q (w 0x15d45e784d90256 0x14f427288cb01fe 0x4402e88bd0206 0x19e14a84008023) (w 0x204441c825d19ad 0x30435081190b42 0xd4c0ee80df01ce 0x109441788251362)) (q (w 0x210c37a89af1466 0x1b1441688311046 0x3fe2d48541008e 0x1ec5698b8b0fe9) (w 0xf5c0178149032e 0x24544d381eb022a 0x19d226cc90710a6 0x1ecc3f78b7912c6)))) (q (q (q (w 0x39c35085a1092e 0x26bc51984331362 0x11c5ac86f518e6 0x2362271c4c30a82) (w 0x158407f84e309b2 0x13942af80110aa2 0x3fe23f84870b52 0x258c271c711107d)) (q (w 0x1e045bc812f0926 0x15943e487d10e3a 0x210c2a0804709ca 0x11ac143883c8bb7) (w 0x1f5c0e4817d00de 0x13243db873516f2 0x13ec41f467596b2 0x157c53986490e22))) (q (q (w 0x1b9c23f84870a7a 0x96c1a98cd689f7 0x13ec217840b105e 0x124c64c8839084a) (w 0x176c0b7867509fe 0x11c29e84e51086 0x20a423f84870a82 0x20b4418805516b2)) (q (w 0x63460987f489f7 0x23bc43883a703c6 0x176e06f812f025a 0x1b041cf84251931) (w 0x242c27f88ef074e 0x9b245cc5410926 0x10ec3bc820b16fe 0x326434d86cd071a)))))) (q (q (q (q (q (w 0x132427f88b90de2 0x269c2ed87290e5a 0x121c2a08047120e 0x19d425748b988fe) (w 0x304c3ff44af8f02 0x24b40f1854514d2 0xd4c1cd86c110f2 0xc8c4b14675874e)) (q (w 0x258e38888fc8fff 0x1ffc23f86751202 0x10bc21a89b101be 0x13fc2498c99084a) (w 0x139400888b9095e 0x11fc2438541008e 0x10bc3ff86388ceb 0x12bc27f84931932))) (q (q (w 0x13ec33a88d911d6 0x14f4272801101fe 0x11fc2438541008e 0x175c19186d881ff) (w 0x1a8407387290e5a 0x100c23544af8b42 0xa6c14a82e90807 0x1bc190826d0496)) (q (w 0x1dbc39a85af06e6 0x1ebc3da86a10f1a 0x12bc63b849701ce 0x12be2728541008e) (w 0x2de4136820b0805 0x8fc3508389069e 0x1ca463b87930b42 0x157c26c84af025e)))) (q (q (q (w 0x243c2d48541008e 0x130c2a88561119a 0x100e23f84870022 0x12be07f8011121d) (w 0x2a6226cc7031271 0x2cbc33b88ad04ca 0xfd41ed846b0646 0x11343508c590536)) (q (w 0x125c2b28ab30b42 0x1fac09780e7025a 0x1e1c39687b10f92 0x139426487bb0f02) (w 0x11fc24380470a7a 0x186429884b089f7 0x23dc33ac5450baf 0x300a3c6ca0d11fa))) (q (q (w 0x240c43281e3074e 0x15143c9c703110a 0x1f2438e812d09b2 0x2ffc53e47af8aca) (w 0x5dc5bc84688f63 0x15940df81ab02aa 0x1ca438e84250f92 0x1af41d3812d073e)) (q (w 0x25444b789011566 0x139400881db0f62 0x100c2438541008e 0x1c445ff896882ef) (w 0x26763d8844c8fff 0x16742988bff12cd 0x2b3c2a281e30b0e 0x267448a8ad112de))))) (q (q (q (q (w 0x16a42af8177070e 0x124c28084ff09ee 0x14f420184af09f6 0x23342a0801101fe) (w 0x175c4b440ff81fe 0x100e38a884282ef 0x53c087807b0fed 0x2b442a28ca90296)) (q (w 0x12be1db81f30e2a 0x4420181fd0b52 0x2676386884489f7 0x31da07fc4fb01fd) (w 0x39c00585d90086 0x1314263863d0d42 0x121c23f80ff0c7e 0x1504023853d09ca))) (q (q (w 0x125c2e286a081ff 0x1766261855118e6 0x1f5c31a81c900dd 0x17644f785650926) (w 0x1eb43b187350f9a 0x1eac3d487a50eca 0x290c24480e70f46 0x29ce2a0804709ca)) (q (w 0x1a8459987630f79 0x26c42f380e7046e 0x15446398a330cca 0x1d7c3b4863495e7) (w 0x2bcc58ac7810f76 0x123c41c85a50d82 0x20bc539848d094e 0x1504023848b09ca)))) (q (q (q (w 0x30fc3dd4af3906e 0x1c8c36d8a430aa2 0x1394579812f135e 0x138a579c541008e) (w 0x9401682730646 0x92a579c84315e6 0x243a597c26d0b96 0x4bc31a4af395e6)) (q (w 0x13243b1876f0e5a 0x1234253848f168f 0x2bce579853c969b 0x2bcc5a7c4031061) (w 0x241c4d385da95e7 0xe9c4eb45db9486 0xe2c5994b53822a 0x1ef43b08b5d8d42))) (q (q (w 0x23bc097872d0e52 0x15442b0885316a6 0x129c2478b4711b2 0x236448a85db091a) (w 0x18d22edc04709ca 0x168c3de875f0ede 0x129c24786a10edf 0x26bc4d88a7301ce)) (q (w 0x2d1e2a080471466 0x1394521812f14e5 0x15445a68541008e 0x150402384e5168e) (w 0x242a539c5410bb6 0xe7421286c10546 0x8dc1d38353072e 0x18545c0811c968f)))))))) (q (q (q (q (q (q (q (w 0x23bc1c6823f1216 0x23644848907168e 0x2d3611b85410916 0x1dcc12585d91495) (w 0x1dce3b887670eea 0x10bc4f28bb50ded 0xc5c5bc87b30ee6 0x9bc1708b4d16b2)) (q (w 0x1204012802d04e6 0x11c2728a730006 0x15843c947738a82 0x1514272849313de) (w 0xa6c581479389b2 0xc840e486d10886 0x130c03786a10f5e 0x1e4c24b86350f7e))) (q (q (w 0x2acc46687a901ce 0x11c521812f025a 0x1e8c3d687650f2e 0x12243d587350ec6) (w 0x154458a406f89ca 0x10ac073876f0d42 0x1cd61c586a08887 0x1ef43b0855116b9)) (q (w 0x1cb439484c90edf 0x129c2478443025e 0x13942ed806f091a 0xe9c35a406f808e) (w 0x176c55c89008bb7 0x1c0447346b59482 0x1ad23c9c8eb11da 0x1ad62a886a1068e)))) (q (q (q (w 0x6fc52884290355 0x1d042b281370156 0x13244c687c90e9a 0x1ef23a0c7810f76) (w 0x1d3613785c913f2 0x6fc21481550355 0x1dc43958565026e 0xdcc3b3876d0f96)) (q (w 0x1ad43a085010926 0x8dc17080470e9a 0xc8c18b832104de 0x1ecc3df46b584e6) (w 0x130c2a884970d42 0x24e44d481768e83 0x1c244b3417792a6 0x5dc3e5c7030f5f))) (q (q (w 0x1e4c35a823f0646 0x9cc13781db0646 0xc2408025005a 0x150424584e500de) (w 0x86c136406f8ee6 0x290c016826e82ef 0x1ad636d848f047e 0x1dce240848d1935)) (q (w 0x14f23c9c54517c9 0x4407f8af300de 0x1d8c2e48b3280df 0x39c2a887ab0d42) (w 0x139452189ef0912 0x1c6c4b349f9808e 0x1482525c7151483 0x9cc0318a73864a))))) (q (q (q (q (w 0x31cc3c087c31496 0x27e4016826f0b96 0x124c247804709ca 0x171463940638a82) (w 0x27bc07385510d42 0x124c03180250db6 0x150402384e5091e 0x1d943b1863480c7)) (q (w 0x27e624487a30f56 0x292c18d86530d19 0x1ecc24b8c5709fe 0xdcc3b3876d0fbe) (w 0x1f7e4fc802d04e6 0x1f7c240848d0885 0x24c2221c04709ca 0x27e622f87df8e2a))) (q (q (w 0x21b42a283ad03c1 0x4b44fc88dd11ae 0x110c02c84a70db6 0x150402384e500c6) (w 0x332427f8c9880c7 0x9bc1c6838b0e82 0x1ad436d8a43005a 0x7862728047025e)) (q (w 0x1dcc39687290edd 0x4bc35a86db0902 0x18c0f084e5008e 0x1c544b740638a82) (w 0x30620f0cb0d07d6 0x78447688d7075a 0x18c38a895a83c3 0x14f40088af300de)))) (q (q (q (w 0xc8c57e406381fe 0x1bc384895480df 0x110e5aa896101ff 0x110c35acb0b1219) (w 0x1cb410a406380c6 0x214c5a988ee842b 0x8ec4c64443922a 0x82c136476f8926)) (q (w 0x2d4c481495b8eea 0x9942da49f990ca 0xd3c1f0838f0d36 0x16d65bc846508ce) (w 0x1de423583d50d41 0x8e41c6838b0b5e 0x19442da827104e6 0x112c1cd45b5850e))) (q (q (w 0x2a845d54a4b875a 0x110c4184aa18426 0x2a5602a8a948887 0x1a8c3648b6f0735) (w 0x111c10082b09573 0x1541cd839d088a 0x15842b18c9a95e7 0x14ec0314afd820a)) (q (w 0x8c01482729617 0x210c1d38900961b 0xdcc21a82a2962b 0x1dd43958769026e) (w 0x9bc186831716f2 0x3840118029161a 0xd4c2ed42a3808e 0x243c38189f896bb)))))) (q (q (q (q (q (w 0x24045ae896e96e7 0x18fc31e86a096eb 0x2e063d7896e96ff 0x7c44024b8b94fa) (w 0x124c3de4b9583c6 0x1a8457e87750416 0xe343ee8b7f04da 0x11a4213842d0712)) (q (w 0x1cb42b0817f02f6 0x38408287290e46 0xd84585417b808e 0x13dc27f868c82ff) (w 0x2e7e2a289369617 0x5e40df8bfb026d 0x20c45ac87d716f2 0x10625d0c0e11076))) (q (q (w 0x123c4d3814d168e 0xe0436082071216 0x23bc1d38353151a 0x106602a86e7112a) (w 0x10643ebc1bf0fad 0x1ca41b088e51362 0x10662a080470016 0x269c3888be51591)) (q (w 0x2b262d4847f140e 0x16425389a717e9 0x1b2c3b94b478a82 0xe2c3de847d0d42) (w 0x312c137823f169a 0x1ca43b0872d1592 0x2d1c4868541008e 0x2b26099887103c6)))) (q (q (q (w 0x12225a6c6cb0de9 0x1cb43d587731172 0x1ca4390874b1742 0x11c0158cb101c2) (w 0x441b080630a82 0x12f42e348b9921a 0x33541c68b4d1172 0x78c5a38ac904e2)) (q (w 0x2e8420c813310e2 0x32c439487210e96 0x5fc0158541008e 0xd8403180f301c2) (w 0x2de44ab417f8022 0x171e5aa8b59085e 0x2e84079841902fe 0x38439487210e96))) (q (q (w 0x1504023802b1962 0x5fe008836100c6 0x23944d887d71229 0x1504023800b0e52) (w 0x10642e389148833 0xac3948cb102fe 0x441b0806301c2 0x1dd20bfc541008e)) (q (w 0x5b4600430f861e 0xd1c1aa8357071e 0x5b613682070706 0x24da20cc71502fd) (w 0x9942e3c373091e 0x2ccc2d48ad09173 0x51c2a280591172 0x150402381f30296))))) (q (q (q (q (w 0x81c4f88ace9173 0x7cc0a3805904e6 0x26c40cc88b9076e 0x1d84390876706c2) (w 0x11c42183b70e52 0xe345a648b98a82 0x11fc23e8b330ee6 0x150402387290ec2)) (q (w 0x151402c89371593 0x25740f9814b028e 0x106442183b71172 0x44070802b02fe) (w 0x5fe1b0806301e6 0x106610483f906e1 0xc8c4008aad107d 0x2eda45cc30b0642))) (q (q (w 0x114c37a82b10d92 0x2ee2556c055084a 0x20fc3d6883d0bb2 0x122457f87a30f52) (w 0x8dc13884a7106a 0x58c45c8aad072e 0xfc40ee8195106e 0x20940188035041e)) (q (w 0x4b408f836f06da 0x122c10a80df069a 0x20a441d8541008e 0x20b420c84e50abe) (w 0x11845184031801e 0xb41b7837104e6 0x28440847ad804a 0x84c41c880704ba)))) (q (q (q (w 0xe5c11b8711107e 0x64c0cb8163155a 0x83c1f881dd106e 0xdbc1b688251046) (w 0x37c1a6812d196a 0x10643d682150062 0x20ec2a0804709ca 0x1542af882d1052)) (q (w 0x9b417687748063 0x11ac37b836907f2 0x1ca44d88b79086a 0x28608480f90e46) (w 0x20bc05080310a79 0x20b441d8541008e 0x1eb410a403196b2 0x2fea408c41909ca))) (q (q (w 0x1ca43ba8b7907f2 0x4243d648b98e46 0x4bc50282391172 0x20c41e58b590062) (w 0x44362883b105a 0xc62a0804702fe 0x32c44d887290fad 0x2d6407080470546)) (q (w 0x31dc02c8ac88547 0x78c27f802b028e 0x27941e3886d0dee 0xa8c1c38133085e) (w 0x238c46c80f301c2 0x5fc00886c500c6 0xdc2151c541008e 0x10e23d6c209056e))))))) (q (q (q (q (q (q (w 0x2c9c3ba44398d9a 0x1b2c26447d78f5a 0x2ab637b86f509fe 0x9cc34f83390db5) (w 0x1dd4104836f06e2 0x10e43eb8aad087a 0x1cb4391853d09ca 0x11c4d88541008e)) (q (w 0x2b265aa87d78a82 0xfbc4fe816b0a71 0xe4c12d82b10dae 0x1a3433285e7072a) (w 0x192432e8907094a 0x16942dd85bd0c2a 0x15444a848b0d82 0x199c63989ee82d7))) (q (q (w 0x2dea57fc48f0926 0x16f432e880708a6 0x2bfc48585a502d6 0x21c448487111222) (w 0x5ae02a889511de 0xc34230877b1559 0x1b2c27f84d496f7 0x9c25d0c6f50dee)) (q (w 0x1224253848f0496 0x20f43ba87a90ed2 0x32d45bd8ba10866 0xfc40b58b7b96b2) (w 0xdb4103820f0412 0x37c1a6812d06de 0x2d542a080471592 0x2d320b5c53d09ca)))) (q (q (q (w 0x290c4bc8773086e 0x4bc4de820f0412 0x13942a080470692 0x2d540b58ac98a7a) (w 0x1da4527837282d7 0xb8438887751222 0x9bc34e834b056e 0x26f41b7837104e6)) (q (w 0xc10680251022 0x1504023853d02d6 0x19b4488416b96aa 0x1dd421e86f70e22) (w 0x10f45184b4d8412 0x1e3c200877506d6 0x2ece18d8642887b 0x190a597c295165e))) (q (q (w 0x159427584e10d1a 0x2d3421e8b2f18e6 0x2d542a080470872 0x2ecc13944e1820e) (w 0x2d1c21c8b4d087a 0x2d5442981eb09c2 0x2d64050443d820e 0x1c8c5aa89b1087a)) (q (w 0x1c843b38c490fa6 0x4242a0804701f2 0x32b40fd443d82d6 0x3e423f847d0ee6) (w 0x7ac0a589a709c3 0x2cbe08380f310a6 0x2d6450282391171 0xe1c1a483c7165e))))) (q (q (q (q (w 0x1504023817f0d8a 0xa8c07c810916aa 0xa8c0b5843d1173 0x10aa018c0110062) (w 0x12c20b5c02b08fe 0xa8e2a285310c46 0x2b22018c7150061 0x2832215c9bd041a)) (q (w 0x51c0a483ad0a8a 0x123c1b9443d83e6 0x33c6074ac9894e 0xb0c5a6c273165f) (w 0x1b3437c42c3856e 0x14041618401086e 0x1e3c62b8c7709fe 0xb0c1b546f98e46))) (q (q (w 0x10dc3ba80ad0412 0x137c63b8ccb0876 0x1eac2708489097a 0x424391873d1892) (w 0x2ece1a48b7f01f2 0x25e25abc43716ad 0x2ed610783490412 0x5fe018817f11d5)) (q (w 0x15040238b7b1229 0xdb45aa853d09ca 0x83c10487d7069a 0x24525bdcb55041a) (w 0x2dec1b7834d1022 0x14f42a0804716aa 0x129c5cf814e9023 0xc2c11b827100b2)))) (q (q (q (w 0xeb42248475072e 0x210c48088831312 0xdb41f88b7b88be 0x20442a0834d025a) (w 0x1dbc2b08400976f 0x1c9c3b4878b06e6 0x2ee617087ad0eea 0xdc413782730696)) (q (w 0x11c106802506de 0x2f0629e84e50a82 0x117c5e08bb70fad 0x24523ebc95d1022) (w 0x26c44ae84390142 0x286023810901f2 0x52c2a284e1126d 0x210c48081f3075a))) (q (q (w 0x11c4ae836701e6 0x10e62a087d70142 0x51c2a280590b8d 0x24040f983ad0296) (w 0x1d9c05084391086 0x3cc08480f90e42 0x2862a080470fae 0x28421588b91085)) (q (w 0x440bf803112ba 0x8fc25386f88873 0x100415b827304da 0xdac21c845f039e) (w 0x1d6c3c78b57176a 0x42462487230f6a 0xd24097842b020e 0x5fc4ae80a10266)))))) (q (q (q (q (q (w 0x442a080470062 0x28622188d88063 0x1dd43b7876906e5 0xf3c37a417f84de) (w 0xbb4348442b8d9a 0x251a21cc31104e2 0x10c423544438e06 0xd2c1b1877516f2)) (q (w 0x1dcc3df85510d42 0x1c8c3948a43091e 0x1394106820f1362 0x303c13945c7808e) (w 0x1d9c5bc88b11592 0x1c8c39087290eea 0x4da348c0471362 0x1cac26185531912))) (q (q (w 0x1184233817f0e7e 0x9cc1708b790642 0xd2c348802504de 0x10642e3836f06e2) (w 0x1c2a0bfc04709ca 0x194c1a587750872 0x12943df85510d42 0x290c3f4848f0ee6)) (q (w 0x1cb439187290db6 0x1394106820f0412 0x9b43b782ae8873 0x1dd420083110ac2) (w 0x290c44b83390ca2 0x1fa43c787671592 0x139439687230e42 0xdc42a080470a7a)))) (q (q (q (w 0xabe1b7834b0d3e 0x941378bb904e5 0xdbc1b8834b055e 0x14f4272817f0872) (w 0x252a0bfc541008e 0x252a157c4a50d2a 0xabc3a085c50d1e 0x110c2de86490caa)) (q (w 0xabe2a886a10b3e 0x12941388c6b1701 0x230c3474339894e 0x1ea415187e712ce) (w 0x1d0424489370b8a 0xabc42189450672 0x122c27285510d42 0xabe186820f040e))) (q (q (w 0x1e043d3848d0911 0x13942b287c90f9e 0x10e624784888673 0x1a843ba87b90f4a) (w 0xfcc19c8551055e 0x82410784e5196a 0x168c3d38438855f 0x1a84200878b0f22)) (q (w 0x1efa21cc4e50aa2 0x1186246848f0f6e 0x154e226870510b9 0xf3c2a98b7b1229) (w 0xfc419c85510872 0x11843db83768873 0x1efc3504377891a 0x1ea424986d108c3))))) (q (q (q (q (w 0xddc24489ef0f46 0xabc21c856107ee 0xdbc1b6820f0412 0x5fc001834d025a) (w 0x1504023853d09ca 0x292c07f890c82ff 0x25845bf86bf068e 0x18c0bf883b11f2)) (q (w 0x11a207fc0310022 0x9c42188c0f0386 0x1ca43918b790eea 0x1afc1d0417f95ea) (w 0xdde1d6814a855f 0x245c48189a903e6 0x15140a54439908a 0xc6c18887748aa7))) (q (q (w 0xc3e18c830e8b47 0xcf22e3c57110a9 0xb1c0bf433d8caa 0x1ca41a5836516f2) (w 0xfe41f98ce48da3 0x1cfe0ea8c888df3 0xe742258b470795 0x1d0636286bf055e)) (q (w 0x1e46417843d11dd 0x1d0441881eb10a5 0xdac15683470896 0x8dc13983610022) (w 0x20c2156c6bf04da 0x303c137444b968e 0x1c8c3ba830f05c2 0xf545b2824a85c3)))) (q (q (q (w 0x10c43ba47418536 0x303c13844298852 0x1dd40d580a905d6 0x6fc23483f502ea) (w 0x5aa3d2c7230852 0x243a0b5c48f094e 0x28605087d783c2 0x23644778b5d1061)) (q (w 0x242c4d385d69023 0x175e4188911120e 0x239c505867511c1 0x19d41f5878c8ceb) (w 0x20b41f5882e8ceb 0x92a2ebc5d70cea 0x2de4136846b0862 0xf8233ac34b06ca))) (q (q (w 0x19120c4c6770312 0xd942394645897a 0x303c2e481c30d42 0x11aa3c6c27304da) (w 0x1dcc21486cf16f2 0xd9c1b48b7f0d42 0x32b423e8ac90412 0x1c843b387290e46)) (q (w 0x66c0c4485d8212 0x11b414d82650646 0xda4214817f08d6 0x384391820906ce) (w 0xfe41f9869082ff 0x5fc368836b0313 0x130427384e918ee 0x26c442e8a43097a))))))))) (q (q (q (q (q (q (q (q (w 0x31243f880e10212 0x2de43c6417f808e 0xdac34e834b0cea 0x83c23f8b370312) (w 0x1d9c39489b102fe 0x38402381090e42 0xba417581aa82ff 0xb9417181aa8313)) (q (w 0x3222175c18904da 0x6aa175c2eb0882 0xc3c17282e303aa 0x1106065832885cb) (w 0x29cc34646758a3e 0x67c06746758cea 0x9c460780a905ea 0x57435085c505ca))) (q (q (w 0x1d4c3ed8af50eea 0x2a602387230eb6 0x66c348cb2f04e1 0x1a841f085c9034a) (w 0x67406646d1808e 0x344055419d83aa 0x173c133819d0356 0x1cf4368869b07be)) (q (w 0x11c63b87230eb6 0x172413840ab8536 0xf6c06786a1181e 0x19dc055819f0352) (w 0xa6c0238c770d2a 0x19dc192873e8157 0x1a842e783df07b6 0x66c1f040d18536)))) (q (q (q (w 0x6941f0419b833e 0xca40cd80cb0352 0x34434d85c50d1a 0xa6c055826504d6) (w 0xb8413640a98152 0x193c16340ab95ea 0xc3c0ea82ea81a3 0xd940ae80ab058e)) (q (w 0x1d4c39e879b0696 0x5765ad87230eb6 0xadc35085c904d9 0x6aa0cdc4010fb6) (w 0x9b4064c0c9018a 0x1a843a685c9181e 0x67e1ea83cf07a6 0xb94138819d0311))) (q (q (w 0x1a842ab86cf0eea 0x1dcc10483670132 0x1294656847d1592 0x1ce44d88107094e) (w 0x1c843b387230eb6 0x62607080470212 0x8241b383690151 0x1dfc3ad873d0fe2)) (q (w 0x3840238c770e46 0x1c8c3c7819a8153 0x2a40ae836b033e 0x137c27384e918ee) (w 0x62452184bd097e 0x11c08489b11892 0x15040bf8b5b01c2 0x19c12540a9820e))))) (q (q (q (q (w 0x1e44187826d055a 0x1e3c1b98059181e 0x3cc21c820f0b52 0x5fc5ad847f0a76) (w 0x42439187210ece 0x11c01880a9020e 0x4407f80e10a82 0xab402c879080cf)) (q (w 0x2ac16282bb04e6 0x10e410785a9115a 0x2d6c23f853b01e6 0x2a4083810902fe) (w 0x3842a080470062 0x19e033801101fe 0x27fc13780c9181d 0xdac3a083cf07a6))) (q (q (w 0x83c23f80670696 0x26c439087670152 0x38401880110212 0x19e2a0804701fe) (w 0x10a45bc83f508d9 0x6fc39487230f4a 0xc5c1fe84728153 0x2c0df88e50152)) (q (w 0x11c07088fb1362 0x440b5802b0a82 0x150402380ff01c2 0x6940c140a980ce) (w 0x9c460781bd019e 0x31dc3ed86a10b92 0x12f425f84df0f0a 0x290c14b82bd057e)))) (q (q (q (w 0x1d8439689b10436 0x6aa055c0470e52 0x303c17882f3037a 0x31dc57a82711532) (w 0x1c8c3ba84c302ae 0x124c34a85d68193 0x1a82067c48b09ee 0xa1406481578d9e)) (q (w 0x120c2d980cf0992 0x2ac2d4820b0b5e 0x2394394872d1362 0x1c2a055c0470016) (w 0x290c26f84e70d2a 0x10f441640c9808e 0x3242d4879107d6 0x9b402c82371022))) (q (q (w 0x2ae21c80ab04e6 0x2cfc14281570ee9 0x1c8c3968c770992 0x32600588e50e52) (w 0x13fc249868d0bad 0x120c2d980c909ee 0xad462585a90b5e 0x33e39487610916)) (q (w 0x303c3ed874d0d41 0x1c8c3968785061e 0x57600588e50e52 0xca459985cb0d19) (w 0x1d84391877f181e 0x3143a6417f8e52 0xf441ea81ab0d42 0x5fc0de8183079e)))))) (q (q (q (q (q (w 0x57414b829b02aa 0x137c27384e918ee 0x31652184bd097e 0x1cb42d186d90bad) (w 0x55624185a90e46 0x175c1b98325181d 0x3220aec7210ece 0xa5c0ae84930b42)) (q (w 0x3142d4848302aa 0x10e429d80ab019e 0x26c400588e502d6 0x122c07080f311f6) (w 0x282055c541008e 0x8c014826f046e 0xc400880ab020a 0x8e054806701fe))) (q (q (w 0x13943b987bf0e8d 0x2dfc4de853d041e 0x1dd2014c48f0692 0xbd2033c26d0472) (w 0x2de42168239136a 0x11f43b986cf000e 0x19cc0148cad0d42 0x1ca45bf848d091e)) (q (w 0x83c1a4872d0fe2 0x139452140a18412 0x8fc61940a98a7a 0x31625e8a428157) (w 0x3262a883d50fb5 0x26f2067c57110c9 0x2a207fc109041a 0x3fc394889d0052)))) (q (q (q (w 0x11ac2538afa82ab 0x3fc05083690646 0x286097813502aa 0xfe41f98b7900cd) (w 0x284033c34906d6 0x1ca4391834916fe 0x286097813501fe 0x9c20aec26713e9)) (q (w 0x1c11c89f505c6 0x129c23e84c90d9e 0x9ca0b5c48d0412 0x100415b817f894e) (w 0xd240b5836b07aa 0x2dfc65686a1020e 0x28423f878f0692 0x55407f87230e5a))) (q (q (w 0x19d2050c12f026a 0xbbc056416b8132 0x1a842e2868c8313 0x1c06583db0652) (w 0x13a43488a1f04d6 0x73c52184df09ce 0xd245bf82090156 0x62411f877f0eb6)) (q (w 0x41c0628c771996 0xb820c4c7230e7a 0xdac0cdc2b715f2 0x31dc11f818904da) (w 0x6261a48b7f018a 0x1a345a682690881 0x6761ea86a10b56 0x264200829b15f2))))) (q (q (q (q (w 0x120c27f85010586 0x19c63b8c57039e 0x62410789eb06d6 0x1ed4394834916fe) (w 0x1dfc3ad87390e5a 0x28408387230f1e 0x4bc00880ff02aa 0x60a050c1350266)) (q (w 0x28dc0af8c0f0392 0x5ec52184bd097e 0x4bc39187530266 0x151455b4155826a) (w 0x26740a38bf5076e 0x137c34881bb0896 0x170411f80591486 0x31dc51b80ad15fa))) (q (q (w 0x23ec07985410266 0x4d409787230e7a 0x15640ba846882f7 0x2ac0e4869d0712) (w 0x1dd41a7815682eb 0x1e4c40f41578cd2 0x62656789371086 0x26740a383b703f9)) (q (w 0x18c07980110896 0x8c01885410142 0x13ec0ed419f80b2 0xc401185410142) (w 0x31dc33b8344834b 0x1a820d4c72d0fe2 0x16bc0d5c38f07b6 0x6a20dec34f04ca)))) (q (q (q (w 0x60a0eacc77167e 0x11ac35081d31346 0x2ccc066838d0716 0x2b457e84a7094a) (w 0xaf415f82950532 0x1d4c39e817f0436 0x1ca43b087230eb6 0x2de4367877282ff)) (q (w 0x2ccc1c58b7f0d42 0x5fc3b084a708fa 0x1234394848f0f7e 0xc4050806311f6) (w 0x4bc09981350a82 0x60a10dc0110046 0xadc15c824b83a6 0x268c3678775061e))) (q (q (w 0x2ccc11c838b0d42 0x2bf4253847d0ee6 0x1efc0bf821b16b6 0x23ec099848d091e) (w 0xc42a080a100c6 0x1d84391875b0ea6 0x4d4008812f0e52 0xaf40aa417f8046)) (q (w 0x9b45bf877509d2 0xe2421684271486 0x4bc3918957071a 0xa540bb4155826a) (w 0x13a463b817b047e 0x150452184bd0982 0x4d409787290ec2 0x55647d854102aa))))))) (q (q (q (q (q (q (w 0xc8460780c5146d 0x5fc0aa8135025e 0x8c2a080a100c6 0xc44af80110062) (w 0x1a740b9855882ab 0xbc4179838f0d22 0x1cb43e381a90a3e 0x55c63b8345047e)) (q (w 0x82c0ba819f0376 0x10c136863b181e 0x8fc1a285a119aa 0x23ec23f872318ee) (w 0x14ec008812f026a 0x8c2a080a100c6 0x10e0aa84830062 0xe34216842712b5))) (q (q (w 0x1a4c385815792ae 0x10c26284f709fe 0x18c47d81550e46 0x4d42a080310142) (w 0x10e0088023025e 0x1a2c3ba81bd1159 0xd1459f831b0c76 0x5ce3918c7703aa)) (q (w 0xfd423681710b69 0xc8c5bc8c0f084e 0x1cb43f487290642 0x120c0b984c5034a) (w 0x18c47d815508fe 0x4d42a080310142 0x10c0088023025e 0x150405080630056)))) (q (q (q (w 0x2442011c0230062 0x240a018c907067a 0x10e4b788ed166a 0x3342031c34b16f1) (w 0xd34372836f0d56 0x157c5cc813707e2 0xfc25584888143 0x139429f80a10002)) (q (w 0x11f424887728143 0x13240988c4882ab 0x15f42bc847d02e3 0x1f9c3e8864482e7) (w 0x13943288b2d07f6 0x225c5e7841906e2 0x211a0bac20f0a7a 0x15e40b8417783c6))) (q (q (w 0xfc13741718afa 0x18c235417b808a 0x1f3c2b283fb196a 0x18e3db8789107a) (w 0x18c4aa871112b9 0x5fe29e841909ca 0x12ac1b480c30a45 0x1f140aa805f02f6)) (q (w 0x1edc3c389ef1892 0x30e07c81090992 0x11ac23683210399 0x67e1048369107a) (w 0x2f6a0bbc1eb02ed 0x11f45c489330a8a 0x7ac4aa80c309ba 0xb5c0b2810710be))))) (q (q (q (q (w 0x217c43f857103d6 0x15d4388883f115e 0x5fc08380f30afe 0x2e2c01185770af6) (w 0x3c20d2c0550022 0xe4422987f702ce 0x52c4c086b100f6 0x151415188930292)) (q (w 0x137423e89370c46 0x1b9c22f83610186 0x259c4a2895d01e6 0x1540f1810710c6) (w 0x69453388431202 0x15dc373801102fe 0x30e5c580230af6 0x3e439684830991))) (q (q (w 0x5d459b817b0212 0x15dc2bd80c3041e 0x2442061c0231716 0x2452078c7110e2a) (w 0x5d607881679482 0x68c23540c38186 0x18c1fd8a0f0b02 0x13943c387d509aa)) (q (w 0x1bc29e8bcf0832 0x1a52031c3230c6e 0x27bc0bfc4df09ce 0x42431b81730347) (w 0x13ac13f41a58af2 0xdc61541a989aa 0x65c35585bd037b 0xd9c35041d58dca)))) (q (q (q (w 0x1a42558273195a 0x114c0db80b31042 0x1a5432481d5081a 0x219445d80f306c2) (w 0x26c20eac055020e 0x12a4138820b808a 0x3e408481d50437 0x1fe20eac8851206)) (q (w 0x26a401e8149010a 0x5840ea8a4309b2 0x221443281e305ae 0x3cc38188451176) (w 0x110c07c8109020e 0x1c0c06741d580aa 0x15d425f855503aa 0x1e1a067c1070646))) (q (q (w 0x33c2c087d502fe 0x6a2067c3230c6e 0x30320d4c6370a9e 0x1abc49b82af0952) (w 0x19942ce86ff0a8a 0x1afc34a868f0a2e 0x16f457b82ae83ab 0x24da132c6ab0d5e)) (q (w 0x145c2ce85450436 0x99437f866517fe 0x115c19181d50c92 0x210c44189010d7e) (w 0x1fc4bd82ae83ab 0x12c13887f7046e 0x7542c9814900b2 0x7ac0db81b302c2)))))) (q (q (q (q (q (w 0x218c44184570d7e 0x25bc42189451202 0xc8c2ba81a5019e 0x3e4084810701e6) (w 0x22d41fc846a8097 0x2ffc34a86ef09ce 0x5ea067c3230c6e 0x1edc3ae8c49033e)) (q (w 0x15dc06784df0992 0x18c08381a50096 0x44191806f0c6e 0x2452025c0c30046) (w 0x82445a40638e1a 0x696025895e819f 0xa7431d879716a1 0x13543e4863f0542))) (q (q (w 0x17c25541d58aca 0x197452e836c8437 0x1bcc158869d0d92 0x154212844f08a6) (w 0x1a3c067827284cb 0x31ec1fb8180819f 0x33c3d68311012e 0x74c13281b302a6)) (q (w 0x269c24084a90a3a 0x15d4637851718f2 0x13942af857b0aee 0x242448688950a7a) (w 0x20c42bf887103c6 0x8241ff8370819f 0x1ee41a586a082a7 0x19b4374866718f6)))) (q (q (q (w 0x1eec39b8757019e 0x54c477890d158e 0x15ec29e84e503aa 0x4438a857f0aee) (w 0x30c0d280230096 0xc443668c7a819f 0x8241b382710d42 0x31240bd805f008a)) (q (w 0x15dc4f78b450992 0x54e07c81090af6 0x2c3c48389a717b5 0x15d40a984dd08fa) (w 0x15fc43881e3121a 0x29bc0f182d702ca 0x20c444a887110a6 0x41c079857f0aea))) (q (q (w 0x44067871500aa 0x30c0d280230096 0x16f41678474819f 0x9c20a9c36d07e2) (w 0x51c02c807f156a 0x1fdc115815301e6 0x201c1cd834706b6 0xbfc13085a50d82)) (q (w 0xe5c0db823700a2 0x299c4c483ad0892 0x245442189451202 0x694373857f019e) (w 0x8c2ba80110096 0x12e02a80c30d12 0x121c44c834d0e59 0x83c29e889706de))))) (q (q (q (q (w 0xd342be89b080ff 0x83c1b7807f090e 0x120c0b889b080ff 0x1fc07c8109166e) (w 0x44025820f02f6 0x4bc38e404b8046 0x1fe27285650f92 0x1a8428185d30f7d)) (q (w 0x1f0401484c90472 0x2a43968bb5000e 0xfdc097800b0e52 0x2f3c09a8b7f01fe) (w 0x14f4272834906da 0x2f3c03f89bd0412 0x1e09a80ff0a7a 0x314213815d0955))) (q (q (w 0x16043ed84fd09f2 0x1a840cf85550fb2 0x19c10480ab0f7a 0x31240838b7f0266) (w 0x1c743ab87230e52 0xd2409a800701f2 0xf6c3ed402981fe 0x27d42e987bd0d42)) (q (w 0x1b341f0407f8692 0x8241b48979086e 0x1bbc2e940c38692 0xb0a067c23f1996) (w 0xf542008295015a 0xdac06787bd0d42 0x132423e84df0186 0x2ecc2bb857b02b6)))) (q (q (q (w 0x2dfc09981cf12be 0x1d5c62481070692 0x2c3aa871d0f16 0xa407c87210e76) (w 0x4d407f8023000e 0x2422003c0110096 0x9a40b540298062 0x147c1618099169a)) (q (w 0xc638e877d0e6e 0x1a3429083250d1d 0x8e461180ad0062 0x1c8439d820f13d6) (w 0x1d5c0e7847f0906 0x66c4ff40318e3a 0x16ac01840c3841e 0x1f1c26485550d42))) (q (q (w 0x11fc06184830fe2 0x1002018c34916fe 0x140c1618099033a 0x8e401884f90a0a) (w 0x120c09981cf0186 0x83c1a48b7f08fe 0x1d5c39b8c49020e 0x3e438e878b0efa)) (q (w 0xc42bb86c28063 0x31241a48b7f0906 0x3e4394872300ce 0x1c10789bd06d6) (w 0xd2407f8b7f026a 0x1e01180110096 0x13243a7857d026d 0x3e40848c490016)))))))) (q (q (w 0x12e11f85d28063 0x4da033c0e70e59 0x176c48b4099837e 0x1f5c46c88ef1062) (w 0x30c2bf81368187 0x1d2c2b281810132 0x8dc3c487cf0f0e 0x1e141ee83d104de)) (q (w 0xc0168025004e 0xd1c3db84c900ce 0x19e29e84e5179e 0xb4012876b06e5) (w 0x39c09b89b10e9e 0x13f4281857d0b9a 0x33c69f00ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,756671264831479849),(4,594282856124500891624589729940),(5,220453289377796),(7,98966516727957),(8,92367097757721),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(17,756671264831815721),(20,76471642379001518019379264),(23,66498889919009148548358277),(24,2150170653798176376842518299582470),(33,9371815265544851341364),(36,14499618274628734648349),(37,4058752127206894788649),(42,235),(46,756671264831381529),(49,17114824768),(51,17614380549973844971177673575928856582),(55,508965588744806441),(63,67793183641019014032415395459281362982),(80,1986322268371869531774442286498651360819352265811602636820),(83,66800826099900788803485832),(84,3689673084911405285380),(85,17614360193288141120020835299592552452),(88,54405167169398069071650820),(96,42041865968838363126800992145794859156),(97,53803323859372210890637336),(98,3689704638696099201028),(100,1837537925454864445),(104,7383074424523957625205679032926220),(106,6494006103054195196039),(118,42208100642526010571310295726876237979),(120,16979460160),(142,1071984270166769830),(144,564556275180358766082282168468),(145,1031423831812808851),(170,477431043424051218),(171,65798935984293378732432208410970398741),(179,16912351296),(182,20280766255115334781528161363639987372493759651878),(185,3911137625726756577301),(186,917568),(187,88520953937948),(189,57177356402695),(191,62129386922032),(196,9297978749650487934992),(198,65289410679069454651039877),(199,56826191963905616159858828),(208,32040223973968167710171140),(209,2292174759936728322686270711398404),(212,34156065582283494900760604),(213,441385202766725158),(216,17593863929861),(222,98967322140813),(237,12885934144),(239,6789163014883583885457),(240,7121190894111126110260),(244,7674552683927042113669),(250,1121523865061089433),(251,7416419872882147139732),(252,7969898756287098986644),(253,69825565777970),(254,12953485364),(261,1992424016840384200708),(264,454899300049461268),(265,4685981958661636603942),(266,172881056573557672137484679695647142625284),(267,454892702778163205),(268,10773348923201055662084),(269,3837283095438648745991),(273,828762948495548575),(279,810742502202318980),(280,75264044833085625088704680),(281,1026919682362613892),(282,1026919682631049348),(288,122106193803569703835672620),(290,10846928735012546469894),(291,10847144907794660253702),(292,10847144912192706764806),(293,47854073988414967400974215048947957772),(303,609136625549358428175966994566),(304,1035923583082487942),(314,1062975418020470951),(316,8781695141208258961583),(317,468430992672546863),(318,454896551270432809),(323,3837377666631099293704),(335,75564874335441879613825181),(337,1085493417768173721),(340,66497856775239681491280019),(363,38884422116383384638206448489983058068),(368,1182081064950990600054872032084091945642672132),(371,13503521126143398363185),(382,1107986675685302447),(388,71937838568131166416920721),(391,14610298719827592028177),(408,8633945523490613698722),(412,32040223987486663173701636),(413,76471236271399372254085174),(414,1139543212245459108),(416,727945316943233637798138675225),(417,1080969475564830864),(424,14351828127814722674706),(431,1121499673590669476),(441,727940178934492589958258294790),(443,7969862735186661417108),(459,104465954168998),(463,1107989974287311029),(465,9298028307394639347742),(480,833231906056503320),(486,139098422493208),(491,1139514621720789020),(492,1974398),(498,9298023808193998979227),(499,549711270947254738864305225870),(502,1108009767241474203),(513,12953255960),(514,1031430430090764457),(515,8633945525139679756445),(516,8633927506343123763357),(517,9335106447525834768546),(518,9335106447525364908189),(522,2576128493480935996488625955446809),(524,292763115857453076),(528,113260906021007),(532,14610298723676822274079),(533,69825297096763),(550,139101106847808),(552,9408893424920318804130),(560,1819521326512898098),(571,896305396087570564),(572,63777626210742465494925444),(573,124804368744580),(590,126457663258823),(591,113263121064070),(592,126457663250566),(599,125357279060121),(612,1837526928123871308),(614,923326993851793540),(616,932334193106534532),(617,8080394567646673240198),(618,3911128627875028762652),(619,986377388634980484),(620,139101643718728),(621,17114251318),(624,314468809206250796973058859014),(625,139098422378520),(643,69826572312649),(645,1144046262788169902),(650,27447975940),(653,43865984355344027380876936729304547332),(659,4746623650774252489188737853563013),(668,14631461010),(676,1121522214787014809),(681,905324690909896852),(686,1139548704904274066),(693,9335169515514481582200),(709,262474420123940274566078980100),(710,122105418945716624359235621),(721,14610330271413866733609),(723,15436906723),(726,8191345279405808418961),(739,1139532215181967388),(746,122106193749526507300593708),(748,807175292440344968573776969734),(749,9408663735841429176473),(752,9150490359409638965264),(754,122106193731489566722097181),(792,16979574848),(794,400220582430492951235215441899464352120836),(795,508963938873499696),(796,139100301426740),(800,17114005528),(801,139101106733120),(802,191321265004572),(803,17114136616),(808,1639371844329504812),(809,1639370194458083372),(816,1080994217999302828),(817,138554573168781),(823,549957119701187067130858567262036138795052),(824,38387490413869084560539692),(827,13503584177088541343790),(828,13503584176538181550126),(832,9408884439714182586569),(835,1144046262788145326),(844,544992186538991623),(851,1135032463845695593),(852,1112492474403037348),(858,876608),(877,3689691127347461300230),(878,30830265024067379147112452),(892,144297005627672252234122056335389779705860),(910,213856219611140),(911,1148555905367113890),(912,216055242866692),(913,218254266122244),(914,8191210155471317229725),(915,1751958533056086060),(916,222652312633348),(917,3318039),(918,224851335888900),(919,945855437886095507),(922,67076786413607),(929,15717068780756244143063044),(930,3252501),(932,3186967),(936,833250047998459944),(942,3350817),(945,3350821),(946,3186983),(948,3252519),(949,3285287),(951,2150190460838805019490860472279079),(952,1769972931565568044),(953,32039854976034649468452870),(954,1783483730447679532),(955,4505289598187145591626515121654793243092959276),(956,1819512527466643500),(957,1842030525603495980),(960,1751958535203831884),(961,14499402080404399087634),(963,1769972933713313868),(964,1806001730732277836),(969,905310946544746641),(970,3350845),(975,1012673340068401136490722476062),(976,1067410293070250020),(979,3285317),(980,3318085),(983,17114824816),(984,76469207165585009091813417),(985,3318087),(987,1824016129241759820),(989,1783483732595425356),(990,224307217989731),(991,222108194734179),(997,2089072),(1000,3318109),(1005,1837537925454839866),(1006,1819523526945357882),(1007,7121258420063829409822),(1008,869295344739147911),(1010,756685010740740136),(1014,1026900988382969956),(1017,900800198816596040),(1018,864771401797632064),(1019,138548264091780),(1020,1143994578694602878),(1021,1080944183911415920),(1022,819735405523927094),(1023,628950009164138764657846919209),(1027,8634116662475946909868),(1035,8486263457566811160592),(1036,139100301541428),(1043,1085494517279432839),(1049,810728206269186100),(1054,14905541226988472623148),(1060,11274813480),(1063,98966515687445),(1069,3431333108283651366932),(1075,1139543212447015138),(1081,711649014467035166),(1086,3911137600985865814020),(1091,2150079035656061487387155575750660),(1093,66527366520839),(1095,8523224525002509770911),(1097,1085493417767805061),(1102,454893802491289620),(1104,6752269527285920596103),(1106,572019281996062790),(1107,9335097462319832539309),(1108,571992890025443359),(1109,905324690842787976),(1110,544994935452770340),(1112,35737282273297),(1114,4021840617514677665836),(1126,12080627764),(1133,1134992872366907445),(1138,1801498678444589074),(1144,262461424171356899302904479748),(1154,314470925970268386223679070256),(1159,10201579544),(1164,1117012568181407864),(1165,1085495068042272904),(1166,1085495067035615368),(1167,8560329705973257527462),(1168,8560329705973257527465),(1169,455617247499249269109257183326),(1170,1116972980930379896),(1171,32989040254996),(1172,77077654905422054654574754),(1176,9297974220761556500510),(1183,2687555611858365149604551394885566260626751492),(1195,292768063861006357),(1199,1032256),(1201,139100435644470),(1208,8855473083358559150134),(1209,6936804533563372576901),(1210,8523332621290513440904),(1211,32989308690457),(1212,172881056695165467609009314812748277792772),(1213,631423777164660390964994629766),(1214,1071984270166614182),(1215,572024230469492798),(1216,8633995070234212688029),(1217,833265441161150488),(1218,1067452075250319412),(1219,2039872),(1220,138549270151198),(1221,972878685253345416),(1222,32039854985043497118449708),(1223,495453140528439366),(1224,119307280253000),(1225,119305065267224),(1226,12080578612),(1227,833265447134494760),(1228,508942496182009897),(1229,7969822186295729324062),(1230,106113073659928),(1231,1148519072331612319),(1232,8597047484457519939624),(1233,1270082716897075218),(1234,1121531562515046584),(1235,977386682523910208),(1236,1144033612632408136),(1237,977367990826237982),(1238,833250051756556328),(1239,572024229194113079),(1240,1992383481144800231428),(1241,1112492474403037332),(1242,30239925592079),(1243,8191070527389791625358),(1244,9335178522163913654413),(1245,977366891314610204),(1246,30240126828564),(1247,846777897163399315),(1248,8523472911),(1249,1148522370933645490),(1250,855785096552456327),(1251,571992890830749727),(1252,833250047327371304),(1253,6825997952930667626524),(1254,1053947328648847525),(1255,833250050884157480),(1256,833258850064728118),(1257,8855464059666629992472),(1258,571989054014914226403918758020),(1259,9334881264245931221140),(1260,855785096552505513),(1261,810736453880905780),(1262,1044936279962443912),(1263,8523301086745796616327),(1264,1139516265216991296),(1265,7969898751338826858641),(1266,4685941425712683999273),(1267,65289410679057909577621637),(1268,262474421636748946586841694212),(1270,76171182126846890114564300),(1271,32040223973969267557728260),(1272,828762948898160788),(1273,1139538264443338957),(1274,34088551882790),(1275,3726535066004918345748),(1276,76776124413265903276703772),(1277,609137228278080628430688477332),(1278,9224412492627606724791),(1279,3837377660034230853670),(1280,4169419059958408093734),(1281,631420149206582906963197501602),(1282,571992890495377446),(1283,125357748912192),(1284,8194816467083355486296141260275716),(1285,125357748813876),(1286,125357748830262),(1287,292763116058705949),(1288,846777897297813668),(1289,9076816013242425368754),(1290,8634116660276118233255),(1291,15302459397),(1292,8449437548707872874653),(1293,1121496924677243028),(1294,127558718603301),(1296,869298644079460514),(1297,1130506872711053460),(1298,1080949679992283157),(1299,1121499673590669445),(1300,828761849185280148),(1301,29140413874201),(1302,136901949841589),(1303,9335097462319832473764),(1304,69825297104947),(1305,69827176177695),(1306,238708374114467845),(1308,62870525954606529082695816),(1309,8523260544995784310824),(1310,136904701452472),(1311,8191075032088595030158),(1313,3689691127897217089540),(1314,8633913993345218396301),(1315,623979815286658158755778363540),(1316,8892303531561723437192),(1318,819740897712480277),(1319,572024230469492830),(1320,262466865186095392525568417819),(1321,1121523316177813670),(1322,631419243840446821342454792354),(1323,7084401004151521427520),(1324,9076694401758298259591),(1325,1144046262788087982),(1327,139654956302448),(1328,7969822193993922060423),(1329,4685981958661636407358),(1330,552178688360620756272785014926),(1331,139654889455711),(1332,972878685320454277),(1333,1121523316177961144),(1334,6936804533563037032601),(1336,75564874335441879278280861),(1338,9076843046387409870919),(1339,66497856896837421320347796),(1340,1080973869248733255),(1341,62870636653088118829883528),(1342,16979574896),(1343,9076843046387410083975),(1344,1022420481855627428),(1345,77077581330140232613699719),(1346,1022418282630906004),(1347,1080989263015518249),(1348,1040432681274720391),(1349,8191210148874247463057),(1350,5152341176556097520720912282042516),(1351,9298023808193663434908),(1352,8449433044008532385925),(1353,9076874545743393079471),(1354,76473819184913246393303202),(1355,4685981958109867147281),(1356,495453140528439334),(1357,1040435979876753589),(1358,4685765761686575513631),(1359,101167352037439),(1360,55617339782623201795563614),(1361,571992890360979485),(1362,1080943079768596521),(1363,1035933472311009344),(1364,8191183131675536392351),(1365,77077654905422054855901346),(1366,123315119551120140694773822),(1367,941309501624598536),(1368,572019281995833382),(1369,9297726496392966553624),(1371,1035937877538168884),(1372,9261094287950891442270),(1373,85772108734599),(1374,17531416866987303042596868),(1375,1824016129577287711),(1376,1085495068914893005),(1377,977380085454143540),(1378,6912983113),(1381,1080973869852729385),(1382,1148519072331636895),(1383,16912924830),(1384,16913301704),(1385,125355601207437),(1386,8855473082259450224692),(1387,139653279187070),(1388,131953610063903),(1389,508942496181780497),(1390,824258248953766021),(1391,8855464075059792781364),(1392,9372026978707803414633),(1393,8855464076159304409142),(1394,1080989268317249641),(1395,1135039062794510441),(1396,1080990362527146085),(1397,4464621031974131597329),(1398,12080119860),(1399,21103786615273720946204201115187200004),(1400,846777897163571333),(1401,9076667380160534036652),(1407,314470926044064372467289350148),(1408,495453140528414793),(1409,5963285945831363328468749115490310),(1410,12953501750),(1411,617050326775963684),(1412,743169262042349609),(1413,508966138500735047),(1414,468400752277233669),(1415,981897982156210240),(1416,69822679752751),(1417,1144034165945630846),(1418,1135008823070081048),(1419,1067415241476603984),(1420,4685981958661636636742),(1421,9408979012556504359090),(1422,58337607596435821894566047),(1423,1107991623957405877),(1424,6789163015433339699335),(1425,4685981960860727042128),(1426,69827176046639),(1427,69825296998447),(1428,8523702334),(1429,614076294861681134167680811156),(1432,69822948237350),(1433,722988418703555085364703068164),(1434,1139516820879220884),(1436,262462330902642123870004674578),(1437,1107986125593821247),(1438,57181517660167),(1439,468430992873758767),(1440,9334921795542864658580),(1441,22542136057861),(1442,172882219891470141118145841943729028612100),(1444,106115557138460),(1445,54429382639636),(1446,9500652770468108066122534918915171811626902929412),(1447,10201071640),(1449,1139511323186667673),(1450,8523702366),(1452,69825297129531),(1455,6936791021115223023769),(1456,19647221428669554555518988),(1457,3837283095438648746009),(1459,328785314934104084),(1460,9076838520244908998831),(1461,3837377657284981891077),(1462,106115557138606),(1463,105011884277854),(1464,70124486763719268796407943),(1465,9334867722102443835416),(1466,9297974255951901868086),(1467,15053047628335000698926),(1468,14905446628855839596585),(1470,626468995135826796303411855517),(1471,876594),(1473,4169459613798752714797),(1474,103366442524835),(1475,869295895300300828),(1476,1080983771162443888),(1478,8412548563055132721192),(1479,463906499438460975),(1480,508963939276136496),(1481,1080994217999343788),(1482,88520953937936),(1483,74355948497810652570968233),(1484,3431364642826690428934),(1485,98966516703367),(1486,67102983767833649421090950),(1487,138553028976712),(1488,314468809981113139906455519260),(1489,609131788111892360949530787975),(1490,8855464068462723014696),(1491,65288783476248604302254213),(1492,7969822189595405721735),(1493,572019281996005438),(1494,8560320675683117596820),(1495,38085074455495893286748190),(1496,9113515823514512384134),(1501,8892375604550803300525),(1502,8855193826645483528232),(1503,136905037242597),(1505,9187519006128649724039),(1507,3911115110478942248964),(1508,67102393580122876314640519),(1509,4169459613797343305745),(1510,508966138433806372),(1511,6376087572),(1512,8818543570815791923359),(1514,74357719601440902302261449),(1515,8191286718315256610975),(1516,8449455562006065258644),(1518,8191295734861366821023),(1519,32988906012701),(1520,8560320698772794704004),(1521,8449478083853298245780),(1522,7969898750789071044753),(1523,972878685253345428),(1524,292768063391268881),(1525,9335137996365948010660),(1526,292768063861006353),(1527,508942496181755921),(1528,534848433545741433865466085508),(1529,69826370871355),(1531,127558852845732),(1532,8117540284314816872607),(1533,571992890830938160),(1534,9187586561223779877033),(1535,4169459613797343305769),(1538,564565947324812474809859645588),(1539,7969898751338826858631),(1540,70126220762165797121491079),(1541,76771438552926975259410462),(1543,21761550277852453192908804),(1544,70126220762173494038659208),(1545,7969898764533436194951),(1546,1067415241073754160),(1549,1040432681274720425),(1550,98410317651988),(1552,4685981960860727042096),(1553,13503584176538181550119),(1554,7969898764534040232089),(1555,905324691513933977),(1556,14647174191377277050886),(1558,1148518522240155807),(1559,846777347407683732),(1560,1031424932129874068),(1562,1144046262788145329),(1563,8449455565305607004329),(1564,8523251547150365376678),(1565,905324691513925785),(1566,855784545857093785),(1567,57179906842632),(1568,9408924972660920205478),(1570,727940178971584252433408524294),(1571,1040457421293019305),(1572,224853684822022),(1573,10773348927599706152964),(1574,42041906548524034904347471845721915551),(1575,1053962173599522951),(1576,1080990362527146057),(1579,12027736547755672788998),(1581,70124486763722567666942116),(1582,74357276694911356073320595),(1583,74356059178275094828277929),(1584,4990047236500344252625270697410694),(1585,77078245480481981489201327),(1586,247726568686919684),(1587,1139548160517439645),(1588,869295344739205279),(1591,279807698175908521207222878284),(1592,7969930299079226695815),(1593,8523726939),(1594,999886538786611342),(1595,30830486416546749686530052),(1596,999917878492004372),(1597,38387305910391852656607276),(1598,70124486763723117422649479),(1599,1121532109115932726),(1600,9150292209824074612856),(1601,30829305680793252013326340),(1602,1135008822264774680),(1605,9076870067985376010409),(1607,344404972296493977741264959513837593444509),(1608,626473528607488226524034048162),(1610,30224768984008543076139012),(1611,262460819745340580137078677510),(1613,32039854985043494433767428),(1614,1220700),(1615,8560118009301034123397),(1616,8781690621112601616550),(1617,8744747577974843482260),(1618,1107986125795221657),(1619,247606143699950350403966746630),(1621,8523472969),(1622,3689794711241959579669),(1623,846777347407683748),(1625,5172633493308538258687149508755618),(1626,35737685082141),(1627,32039854985041845166325764),(1630,1071983720276615337),(1631,113263121064073),(1636,262474119257666047147497807878),(1637,463904850171043881),(1638,32039854985043496916893700),(1639,6174449689),(1640,129757741858853),(1646,1630302),(1649,7969822201690503454867),(1655,27447730180),(1657,824258248618221716),(1658,572008833883758630),(1662,1121515618052923526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86a04cc7611411 0x1edc24484fd09f2 0x40bd80990f52 0x2f3c2728067000a) (w 0x1c01180110a7a 0x19e38a890c800b 0x2574388895500de 0x2d82002c0050133)) (q (w 0x8ec18b8b7914a2 0x9c1b9826f04e6 0x4b4396802d004a 0x1db43ea8581037e) (w 0x1edc3c384c909aa 0x1ec455940cf89ca 0x33c27c85030afa 0x31d42ae8c4c819f))) (q (q (w 0x3fe02a80af036e 0x206c0a9c1c90bc9 0x2a443fd80ff154a 0x250443f835303c6) (w 0x1c4441f88af11fa 0xc840a9415b82de 0x576001813682a7 0x1c2ba815b0c71)) (q (w 0x1cb406f84d50abe 0x1edc3c3874b02ba 0x8c2bd84c90afe 0x11820adc4e50022) (w 0x9ca0b5c6e90cce 0x1a3c25488b50582 0x1edc191816b17fe 0x114c522417196fe)))) (q (q (q (w 0x35c0db80db089e 0x1fdc00b8075015e 0x2e541a985351522 0x240440f89671106) (w 0x56c4758843128a 0x27bc39680df02e2 0x13543a5815302ba 0x15ec3db87870992)) (q (w 0x15d400880cf0afe 0x2f3c0028b7f000e 0x15429e84e50046 0x12243d48760819f) (w 0xfc02284ab1666 0x56e00084fd09f2 0x1d8402f80451665 0x40ad87b713de))) (q (q (w 0x23ac1a9890080bf 0x9bc11b80c30c62 0x4b4396802d004a 0x25c0c040c38b02) (w 0x1bcc21f8297079e 0x74c11d80e50d36 0x147431a8b330b9a 0x5ac63784a9094a)) (q (w 0x1d8439689ef01e2 0x1d643db879d0eda 0x30c2bf87810e6e 0x132426a87870faa) (w 0x14f45bf84e500be 0x15fc3a5815d179e 0x13243c387d50186 0x14f45bf84e500be))))) (q (q (q (q (w 0x1445d840e5979e 0x11240db83a3163e 0x240444189151312 0x30c2bf80e511d6) (w 0x15d43c384c90faa 0x14f4272805f019e 0x1c0028b7f179e 0x782028c0110046)) (q (w 0x27842e9899d046e 0x15f44668ab30676 0x14427e85030af6 0x2f3c272805f019e) (w 0x8c0088b7f0a7a 0x2aaa002c005000e 0xd4c4f88a2903fe 0x23ac480896f162a))) (q (q (w 0x17c64d405180aa 0x142061c5790afa 0x30a067c0f314fa 0xc8c0bf802b01c2) (w 0x26c2061c0cf00de 0x2c240a340e58056 0x22141d381e313e2 0xc8c38188451206)) (q (w 0x14406188cd019e 0x3cc028863101e6 0x17c07080e48187 0x2c340d180cf88fa) (w 0x238c31c80e58646 0x30c2bd85770afe 0x27c4103817a82b7 0x2dfc1d380e3157a)))) (q (q (q (w 0x38e07982a11076 0xe9c0aec1e30aa5 0x1c4441f887f1266 0xac07980e3019e) (w 0x30c2bb857f12c6 0x1bc07240e382b6 0x15ec2bb857f01c6 0x2b0c1bb40e38186)) (q (w 0x235c46c89db019e 0x396079882d11c6 0x33c0f189a70295 0x20c44868871074e) (w 0x3cc072871511de 0x56e38a88d881cb 0x15dc2bf80e301c9 0x33c49b40e38186))) (q (q (w 0x2c540f1814b0a8a 0x257447588431106 0x30c2bf857701c6 0x1c011801101e6) (w 0x1c1446c4005800a 0x5f423840c391da 0x38e30885b6819f 0x254c4b485a50caa)) (q (w 0x18da072c703128e 0x140c02580e50646 0x1c044aa417189fa 0x5c46058baf00de) (w 0xc8c3378b7880df 0xb40128273062e 0x1edc26487ef0e5a 0x2ca40bec57b00be)))))) (q (q (q (q (q (w 0x1bc21789e5025e 0x941c5826e80df 0x4bc350872d005a 0x94137417f8f7e) (w 0x66e097872d005a 0x94139831b01e1 0x1b343968c7b005a 0x8e411f817f025e)) (q (w 0x17c3db84c90336 0x1bc31880670af6 0x4cc29e84e5179e 0x259c5ff806280df) (w 0x2ebc27c85030e12 0x602078c95d12de 0x9cc15b831903a6 0x31ec0168025004e))) (q (q (w 0x1b344d1817d0e5a 0x8e411f817f025e 0x13243ac87550336 0x13543db87870f12) (w 0x257402f80f10af6 0x2f3c272813300de 0x255c3a1406f8a7a 0x1c820bfc323161a)) (q (w 0x1974117419d826a 0x16dc2dd8085033f 0x23742a2861502a2 0x23840be85a508fa) (w 0x20642bb812f13ca 0xf1c471806f01e6 0x237c362838708be 0x14099886d03c6)))) (q (q (q (w 0x1c008882d0046 0x1a841c4817e82a3 0x39607087bd01ca 0x6dc0b680b30815) (w 0x2ac4108425062e 0x2ccc34f8069071e 0x22ec079823f0ba2 0x22140f180e500aa)) (q (w 0x5bc3af8703108a 0x3194396871d1486 0x155429f80e1026a 0x4426384bf0a9a) (w 0xac00380230aea 0x1f54097819c80d3 0xac01180690b02 0x14099806f02e2))) (q (q (w 0x5440088023000e 0x13e428187b080d3 0x1ddc31f86f28157 0x255c186831705ce) (w 0x31940bf87230e52 0xac0ce87eb026a 0x2794217812f0af6 0x18442dd40e580de)) (q (w 0x5fc1368967040e 0xd3c1c5838916f2 0x25443de85a50d42 0x546070894512ba) (w 0x18cc1918c150b6d 0x1c242cf84a912ce 0x170411f85d11666 0x155424484a302a2))))) (q (q (q (q (w 0x1eac3af8581097e 0x1cb438e87290faa 0x14fc0708135033a 0x25144b781330d8a) (w 0x1bc01580e500d2 0x440118007000a 0x140c5ff87ae82a3 0x1a44b7815109f2)) (q (w 0x8c003800501ca 0x169407140698022 0x237c470898511ce 0x39602a82b081c7) (w 0x27ea0a8c055100d 0x154206416d80aa 0x5f602a840882e3 0x101a0bfc05513d9))) (q (q (w 0x1544c041a380aa 0x73e02a89cc834b 0x102a0eac05508a1 0x15454641e180aa) (w 0x8ee02a8aaa8437 0x4a132c0551251 0x15400c401380aa 0x7602a801c8033)) (q (w 0x3132135c0550a4d 0x154198426f80aa 0xa1602a8c4e84ff 0xb5a14bc05516f9) (w 0x154647429980aa 0xa8602a8cb28537 0x280a156c0551429 0x15464842af80aa)))) (q (q (q (w 0x98c034863080ab 0x5ac1a785a28563 0xc3a15cc68d0d2a 0x1c8c60782691662) (w 0xc3c15b824a84d3 0x1a8436689a305c2 0x312c1348b330716 0x1d7c00587550e46)) (q (w 0x5e4163424b8e3a 0x99c0568779169a 0x1b34376838f0472 0xa20bcc7290d42) (w 0xe2c13682071682 0x3340e94267868e 0x8e415e80ad0306 0x268c139827112f2))) (q (q (w 0x99c35081790d9a 0x139c27482b90496 0x19c26484df08fa 0x1c8c396853b01e6) (w 0x38400587550e52 0x139c15c400b8056 0x238c07184c909be 0x1cec3ac87bd0016)) (q (w 0x67439687230e52 0xac070813518ca 0x1c002813300de 0x15ec2bb806900ba) (w 0x2e13180230562 0x14fc1c786ef0095 0xa42098383068e 0x9a415c826d040e))))))) (q (q (q (q (q (q (w 0x132426f847d09ce 0x15dc079806900ce 0x1c8c0cd82b10af6 0x1c743af8b330e52) (w 0x2c11f812f026a 0x8c003806f0056 0x56c131800500ba 0x2e1318069000e)) (q (w 0x1cb2014c34f0355 0xaf4581404b825e 0x2b607089b080cf 0x12071c6c102d9) (w 0x12c264415b84c6 0x25bc2bb857b00be 0x1c4ae89150e1a 0x56c00582630046))) (q (q (w 0xedc2a9405f8056 0x210c48a8989126e 0x1c02f847d11d6 0x3cc005826300ba) (w 0x2092005c15b0266 0x1202fc1f303ce 0x174003802300de 0x1a52002c00b04c6)) (q (w 0x1a4002400b8646 0x121c085400584c6 0x38429e40698e8a 0x42e3188ab280df) (w 0x23ba021c70d0085 0x10c46c883119e6 0x1eec391817b040e 0x10e085857d0af2)))) (q (q (q (w 0x235c505854506ed 0x17e02f87df105a 0x21c448583a701c5 0x2364418889511de) (w 0x1eec391869900be 0x10c2bf85770af6 0x8c243848300de 0x16a4131805d000e)) (q (w 0x10e29e80f3000a 0x333202fc0c311d5 0x4bc4af85770af6 0x8c02184870906) (w 0x2672021c00504c6 0x16a402f81db095e 0x98c02e8007000a 0x1be257884280bf))) (q (q (w 0x1fd2061c1fd0e2a 0x304c0c6814b021e 0x21c44d383a703c6 0x236441888ef140e) (w 0x15fc2d4847f0186 0x8c003805d00be 0x1ba02fc00504c6 0x98c02e80050b52)) (q (w 0x98c00381fd0e2a 0x16c11e827080df 0x4bc407872d064a 0x1c4463c89110a66) (w 0x14ec50389a70992 0x15d4243847f0906 0x17c021854f0b52 0x78c48a857b000a))))) (q (q (q (q (w 0x8c4af857f10e2 0x1bc131805d1062 0x13c465186608087 0x106c0cb87010dca) (w 0x279c3fb405b8da6 0x1a443180df03d6 0x210c2a288eb162a 0x3dc098872c80bf)) (q (w 0x1eec2648ba300be 0x15e41a986bf0a8a 0x25bc58a89370afa 0x23ac4218ab31202) (w 0x11fc02e80070046 0x120c243853d01e6 0x301202fc00504c6 0x240c037c353074e))) (q (q (w 0x13641e685450e06 0xa8454981e08187 0x16a402e80c281c7 0x98c29e80f308fe) (w 0x1c466805f000a 0x57449b405f84c6 0x23ac4218b1514ce 0x3060ee80c08187)) (q (w 0x96c197867f0611 0x2cac00581e1107e 0x1a6410385b31072 0x1c8c290880102f6) (w 0x30441180f702a6 0x20a4416882f104a 0x121c22f85a90d8a 0x1f0c3db87bb0afe)))) (q (q (q (w 0x15dc241857b0f02 0x3cc02f86e70186 0x14021847f0a7a 0x98c02e8023000e) (w 0x17407080688217 0x56e1318005000e 0x5ec2d9800b12c5 0x3dc0a987230a42)) (q (w 0x1edc3dd848702b6 0x120c2bd87810f86 0x17c37380c30aee 0x10c23f853d01e6) (w 0x1740118007000a 0x26ec602415b84c6 0x5ec39180f710aa 0x2d4c1d38381040e))) (q (q (w 0x121c2d4815b06a6 0x15dc241857b0f76 0x3cc02f86e70186 0x1c002847f0a7a) (w 0x42c131805d0046 0x20cc06f806882b7 0x202c03d808502a6 0x78c2a28be50292)) (q (w 0x42c0ad886d11ba 0x15dc2bd87bb0f6e 0x3cc241805f0afe 0x1c011853d08fe) (w 0x98c021800500ba 0x1a6096872280bf 0x121c24181310f76 0x153c0028ab30afa)))))) (q (q (q (q (q (w 0x174003802300be 0x1c0c481410b84c6 0x2dcc2b18bae82b7 0xf403441798a9e) (w 0x301408781170ff2 0x11fc3dd89a91272 0x1c0c4fc8563090e 0xd4c1d380ab02f2)) (q (w 0x142d4810b02b6 0x17c487854f0086 0x2334131805d0046 0x1352085c263000e) (w 0x5ee2a781798906 0x2b442a2808b1315 0x158c3db8153103e 0x210c58a8a6702f6))) (q (q (w 0x16a402e800711d6 0x1b9c02f854f000a 0x42c13180230af6 0x33c235417b8086) (w 0x20fc067c323120a 0x1402e81790e22 0x8c2bd805f0a9e 0x5ec021810b04c6)) (q (w 0x63627284d48307 0x98c00280cf0045 0xe9c1a98120819f 0x24cc2a28ba88243) (w 0x1c4443f87fb1036 0x11fc090810f022e 0x2e540678963074e 0x6342b187b702a6)))) (q (q (q (w 0x153c00285a90306 0x8c2bd857f00be 0x5ec021810b04c6 0x13ac005863882a7) (w 0x18e2005c4d509be 0x5ec0a9800b019e 0x17c2a7810b0af6 0x98c0218023000e)) (q (w 0x17e0998bae8017 0x4c067c01d0fed 0x42e2958525050a 0x624391832102ad) (w 0x121c097813518ca 0x1c29e847f01e6 0x2c1c38043000a 0x6320a9c26300ba))) (q (q (w 0x55e13180230a9e 0x5ee25e857d01e1 0x55c2b1813301e1 0x8c0a9854f02f6) (w 0xf32078c00b04c6 0x17613180f100ba 0x1a6413687290b19 0x14945894153847e)) (q (w 0x1c632417b8a56 0x98c243853d0016 0x2ac5d74007800a 0x10c24180f10046) (w 0x9c2055c00504c6 0x12cc02c8287110e 0x16742b68b130932 0x109c0a9895302f6))))) (q (q (q (q (w 0x78c1918957085a 0x22144d4893914be 0x15d4055854d0e06 0x11fc078800b0046) (w 0x3dc02e8005090e 0x98c021853d000e 0x2a003c00b0266 0x140c3ff405d8266)) (q (w 0x1c0c0ab80ab89f2 0x8c02180f1000e 0x2ac5d7415384c6 0x17438181530ac6) (w 0x10c07880070a9e 0x3332003c2630046 0x15dc00284870906 0x1c09780230af6))) (q (q (w 0x1604c800b04c6 0x1e00280111055 0x2e2438483178d 0x8e12a861b1881) (w 0x2112021c10311d5 0x312202ec8ed199e 0x18b448d4099826a 0x10c42140ab811e)) (q (w 0x80c0ff83808087 0x88432c85be81e3 0x25ec0db41538c4a 0x228422b899f03be) (w 0x19a42e941578d7e 0x60e65687bf0486 0x62625e84bf0b01 0x1f920cdc27f08e9)))) (q (q (q (w 0x6da0cec013003a 0x20ba05cc0b907ce 0x220a0d5c8d70206 0x18ac5d641d382ae) (w 0x76e4a28937044a 0x79e1d383a5000d 0x24020fec1271085 0x92e421823d8256)) (q (w 0x24da133c0891025 0x51c0fb8059187e 0x234c2be888303c6 0x5bc6324269800a) (w 0x16f41aa82d90846 0x8945ec8a850702 0x220c0f181f715a2 0x2404134805f0af2))) (q (q (w 0x117c002824b11a6 0xac079836112be 0x3cc0ed426d8a7a 0x9b4469847d0906) (w 0x16ea0edc53d000a 0x12d2136c3830d66 0x185c5fb4287811a 0xac609588428543)) (q (w 0x76c46989010772 0x6406741db800a 0x15140fc40138026 0x329c15a846a819f) (w 0x90c3df41f986d6 0xfe43ee87750d42 0x1fc1c681f907e6 0x140c0678ad10b52)))))))) (q (q (q (q (q (q (q (w 0x14469805f09fa 0x4cc0c487290e46 0x19da03fc7d90692 0x11cc2e981cd15d6) (w 0x7e415a82c1071a 0x90e1a4836b194e 0xae61f983f90ef1 0x16a43df8b8f0486)) (q (w 0x14fc0678ad1126e 0x1fc26185550d42 0x1ca409981eb0eb6 0x210c43187f10e46) (w 0x3e404c81350692 0x24044758103020e 0xac079800511a6 0x1fe4af81db0a7a))) (q (q (w 0x15e40edc127175d 0x120c56688830afa 0xb0e03f81e712de 0xb1604785450299) (w 0x144698ad1193a 0x23c52442c783ce 0xb1c42142d78a8a 0xb0e03f85a90586)) (q (w 0xb0c4a28c9d1861 0xb0e00288d300fe 0x7dc4418173126d 0x321443181eb02ae) (w 0x3cc08181071086 0x25bc16188eb0a7a 0x1403f838711a6 0xb7c0f0407f8aea)))) (q (q (q (w 0xb1e381807e8587 0x243c163812b1205 0x189432a85be85c3 0x9b6315826c85c7) (w 0x3cc6178a2901c5 0x20a436986bf0a7a 0x79c1a98007108a 0x275c381886481c7)) (q (w 0x38c29e80f301fa 0x1fc2ba82e103ce 0xb8620d8bd881c7 0xb96002870311a9) (w 0x78c0fb42e780fe 0xbbe047898a85d7 0x1c0c4d48ad7110a 0x16a41dc847f0afa))) (q (q (w 0x211c175885485e3 0x2b5c175888485e7 0x17c2bc870305d7 0x1fc079815b05e2) (w 0x16a424182e70772 0x1514055415b81c6 0x56e0ad853c8157 0x2f6454286e30b79)) (q (w 0xee43818947044a 0x56c29e80f305ca 0x30120adc0e300fe 0x251c23f8ad71352) (w 0xb9e1a981e71862 0x56c1728703193a 0x239a071c07f01c6 0x20b20adc83f0206))))) (q (q (q (q (w 0xb964278823020e 0xbc646f8103106d 0x38c03f870300b9 0x27404f86608613) (w 0x318a186c1970dca 0x1dd2187c6bd08b2 0xc7c2d582470052 0x18dc346898f062a)) (q (w 0xa627e84f90a06 0xc544fa82ed0d1d 0xfcc1fc8775085a 0x1a842d585af06d6) (w 0xd240148baf0aaa 0xc4631285b68053 0x18dc61f832700d9 0xfe43ba406d800a))) (q (q (w 0x1efc0c1824307e6 0x2ebc2aa86a10a7e 0x1fc4083800500da 0x2643ec81890e46) (w 0x1d5c39883490266 0x3e409a87290e3a 0x1c8c0148a5e8307 0x3e401587290eda)) (q (w 0x60c52f40298a7a 0x4cc0c480291486 0x26409a80f90fb2 0x4e4163890311da) (w 0x1429e802b0612 0xa6071807f12be 0x24cc0c1c3af03ed 0x2b6c4014189919e)))) (q (q (q (w 0x90e0dd81eb03e2 0xa6404181610ff1 0x24e40b98885028e 0x7ac2b888a103ee) (w 0x14f4079810710ca 0x22ec02e88ed075e 0x38c01482c711aa 0xa62ba800500fe)) (q (w 0x26c04f80190ff9 0x59404980cb101a 0x1760c9819702c2 0x2aca03fc7030495) (w 0x24e03f81390e06 0x234c49b83b903ed 0x16e170805a8197 0x38e2a784e5175d))) (q (q (w 0x2143f241738052 0x15142ce8149050a 0xee402d8268858f 0x16e00281150c8e) (w 0x16c170c70310c5 0xa42af817702e6 0x1c0c441405b80fe 0x1c0c031417383c6)) (q (w 0xee438182688613 0x1eba134c0050c8e 0x1204390873300da 0x1e44c58545126e) (w 0x4d409c88830fee 0x1432383b9025e 0x1c0c1348117021e 0x16c2b18baf0612)))))) (q (q (q (q (q (w 0x1fc014854f0126 0x894315828e80b7 0x24e11282a080ff 0x143234269940e) (w 0x7cc3818914862b 0x16c09984da862f 0x5f40ea8b9680b7 0xe7218ccc2f082e)) (q (w 0x94c2ed431b8402 0x49c4cf8882863f 0x79c1a9890f0e06 0x4e41c38050864b) (w 0x45c18f87f68653 0xc541a98329021e 0x16e02d83250e06 0x16c18fc70311d5))) (q (q (w 0xa42a781da80b7 0x122c6238ab683b7 0xcb419a80e4864b 0xcb609787228653) (w 0xd2404c836f005a 0x74c469432f826a 0x74e09c88d3190a 0x220c48a87e10fed)) (q (w 0x44c3fb433191a6 0x267c0e989c506b6 0x220c64281d708ae 0x26320e9c13911a6) (w 0x11b41a582b50862 0x41c65a837108e6 0x1f3219dc1bf07f6 0x38c32287d3065e)))) (q (q (q (w 0x33415b8400865f 0x1e543ae81d10696 0x1f4c09f836f06e2 0x1914012802d004e) (w 0x21f407184f90a0a 0x38e02d80290206 0x1d94393824905e9 0x1734233846307f2)) (q (w 0x141428187c90696 0xdbc5a5837109fa 0x426a8565027e 0x21f42728025005a) (w 0x14487810301c6 0x602d80290a9e 0x4071c1270c81 0x18c382844c8003))) (q (q (w 0x7461898a0e80c7 0x60415f88f1012e 0x1c8c39c875302be 0x71c4bb8371005a) (w 0x4a4092806307f6 0x16c083854f121e 0x38c01480010ac6 0x269c61289068003)) (q (w 0x9262a285ac81c7 0x74a15bc809118a 0x15f40c641d38e06 0x15d400284db03a6) (w 0x74e01480010a9e 0x55c4cf80f31839 0x74e0e982e082af 0xcea17ac3170001))))) (q (q (q (q (w 0xbd40b983138afa 0x158c02d80010a9e 0x21e20b9c02903a6 0x13f428185cd1836) (w 0xebc0ab8313175e 0xd1c34f831509b6 0x5cc18483fb196a 0x15d400081d30ac6)) (q (w 0x602d80290a9e 0x40148133065d 0x16bc10c415780b6 0x1c743ed875f0d42) (w 0xfdc1ff812f0e5a 0x41c4de836d005a 0x409a834902ae 0xa42a7800500b6))) (q (q (w 0x16e1128cae8003 0xe144d9821d15e5 0x114c22780e482af 0x251c1cb8a1902e7) (w 0x254c2e9898f046e 0x140c2be88851836 0x74e1a988bb09fa 0x24e217ac5a11889)) (q (w 0x254a184c9a9184a 0x12040344313988e 0x18c44b740698262 0x6321a2c001062f) (w 0xa42a7816f03a6 0x79c000800511aa 0x914161805a83a7 0x1d9c1a085d3128e)))) (q (q (q (w 0x9460d872112a6 0x13f42818129024a 0x3f40e381db027e 0x79c0e988650ac6) (w 0x22ec00288d506a6 0x21141a2890312de 0x25a20e9c0290002 0xdc438884670352)) (q (w 0x21f4012802d027e 0x40c000802912de 0xafc06380968587 0x57c212818108d2) (w 0x95439c87530742 0x944a987230d82 0xd2c09f83710b9a 0x71c1fd83470d3e))) (q (q (w 0x4a409282c3196a 0x13940ed84fd0a06 0x74c4768103024e 0xa42a78845068a) (w 0x4481800511aa 0x31e0b1819a812f 0x15c2928303017d 0x1fc4a340bf8966)) (q (w 0x2fc2458c450b42 0x1fe401e8253138a 0x24e404782c5021e 0x306c4a980691352) (w 0x1446a8353075e 0x2b7403fc8851206 0x7c4481800511aa 0x1db42a7857d0f76))))))) (q (q (q (q (q (q (w 0x158c0f18885157e 0xa404b896f13f2 0x1a449c419b8002 0x6643b4807f0492) (w 0x157c2ba87bb175e 0xa44fc85630a9e 0x235404b896f15ba 0x66c0008903000a)) (q (w 0x66e22981e080d3 0x251c11b805b187a 0x221445d898f0ba6 0x254c27e85030afa) (w 0x23541a983af1836 0x25c0348903000a 0xcea034c00112de 0x21942be81d38ac6))) (q (q (w 0x153c0f181eb110a 0x25c318806911da 0x76e014800112de 0xb0e2a784e51815) (w 0x153c16181d30319 0x25bc318806911da 0x25a20e9c0290002 0x11fc38880a1162e)) (q (w 0x1d243d38ad70a76 0xc243e487cf0946 0x240c1d781390c8a 0x15f428184f903b6) (w 0x25c03488ed03a6 0x400288d512de 0x306c4a940a18052 0x2e641a3869f167a)))) (q (q (q (w 0x15f405083fb196a 0x18c403488ed03a6 0x240c04b8139075e 0x25bc00288d50052) (w 0x89418640698002 0x106c1bf83850d5e 0x40958844812f 0x4cc44240a180d2)) (q (w 0x4050806903c6 0x1b9427880a483a7 0x1abc10e8711061a 0x2d7c5ec8197070a) (w 0xee420d811512e6 0x158c2a7805e83b7 0xa42af81db10ca 0x23544b781d30142))) (q (q (w 0x17e0348001000a 0x74e4d482ef1271 0x1cc4171806d12d1 0x9456b871d044a) (w 0x4d40e984a3187e 0x17c2be8885025e 0x1446a83b90c62 0x4e4034800112de)) (q (w 0x32d4318405f8142 0x23b41a48133065e 0x44b7806900be 0xed447740018052) (w 0xeac46c402983ce 0x27a2014c02911ae 0x27a4485405f805a 0x241c4d08621090e))))) (q (q (q (q (w 0x1b608480ac80d3 0x1a82050c1d5055d 0x32639685af0192 0x3220edc1650531) (w 0x3261b7836d042e 0x15a10bc21d195d 0x1b92157c24f016e 0x293441742c39946)) (q (w 0x30c41628a0685df 0x2a9a181c53d01e6 0x9a6251854104d2 0x220a186c1610531) (w 0xd4c4cf870303fa 0xa1a0fec8cd09b6 0x79c26d432f8a66 0x243a0fec1fd119a))) (q (q (w 0x7a0fec1fd0256 0x22404188150246 0xd6c419401f80f2 0xd1630b85ba8677) (w 0x8942478a8512a2 0x1c0c1a7cad1126e 0x3cc32383b9058a 0x7f4002853d0a82)) (q (w 0x1fda1b2c31f0002 0x4e4028436784a6 0x2dd2028c1fd0e06 0x45c381890106ce) (w 0x7f418a8051021e 0xee4162834e80a3 0x262a1b3c0050c8e 0x158403c8773173e)))) (q (q (q (w 0x45c43187f709ca 0x2b3c1b38115021e 0xd9e00286470772 0x12dc259862b1725) (w 0xd9a1b9c08f0a8a 0x4bc09a85410e06 0x40fe8051070e 0x15840aa405186ca)) (q (w 0x146028831e83fb 0xdba18fc02d0151 0x270c3918347005a 0xc7a1b2c4250852) (w 0xd9e29e836f0192 0xe0665383f30ef1 0x19021c4c51d1795 0x1c21c5c0510206))) (q (q (w 0x844399877903a2 0xb436d87210e52 0x71c1a58371027e 0x1c665a83fb03fa) (w 0x30b414182810969 0x24dc1a3810b133e 0x311c4a841d186ce 0x128c247828195a2)) (q (w 0x115c0d9816503a2 0x218c44181dd0b0e 0x11c00387030916 0x136c09281270a82) (w 0x4028838b121e 0x1394487812500e2 0x11c002838b0a7a 0x402880630a82)))))) (q (q (q (q (q (w 0x1c4095864080e3 0x7461ad8c1a80e3 0x11cc236831d0851 0x15144f142838386) (w 0x2134462880903d6 0x33606681cc8717 0x90c42c802310bd 0xacc42a8429091e)) (q (w 0x214442580a1058a 0x8e24581eb1396 0x73645882b90505 0x51c0448703103e) (w 0x191c01184db075e 0x41c0798005015a 0x11c08487230e52 0x2952011c13901f2))) (q (q (w 0x394156830f0d56 0x308c21689f48507 0x28e4141430f8cf2 0x16642c9829902c6) (w 0xe2440f80890292 0x33c49b88b70f96 0x12344a8830f0b0e 0x122c5678937091e)) (q (w 0x1fc438180cf070e 0x1432380471892 0x8c099817701e6 0x41c00080630a82) (w 0x41c170807100a2 0x1c4442f402380a2 0x28415983650486 0x2144431884b025a)))) (q (q (q (w 0x7ac00281771396 0x844214846c8487 0x55401687230152 0x15841a683711732) (w 0x191c1218cb507f6 0x11c09c80050376 0x640ce42438a7a 0x321461389368033)) (q (w 0xa0e381819d8272 0x1c0c140c2811201 0x122c14184a3091e 0x42a08243062a) (w 0x144031802300e2 0xb41fc8c9480e3 0x26f41b680c90487 0x14f40388349025e))) (q (q (w 0x18c2a080470046 0x8e000800500a2 0xc5a028c44501c9 0x121c64d40638046) (w 0x32601289e880e3 0x3cc07e89d710c9 0x22b4324829a8507 0xdf44a38207043a)) (q (w 0x254c45d841b00b6 0x4fa14dc3531836 0x21940e385610192 0x14f42af84e50536) (w 0x306c4a9896f0506 0x235447681e706a6 0x8c0958903000a 0x32603180010252))))) (q (q (q (q (w 0x22b432886690d25 0x11ac0e583630a42 0x1de459f827b08e2 0x1ca43e387e90422) (w 0x333c2728cef0152 0x40c1b3834b0d3e 0x124c0648129024a 0x18c01188450a82)) (q (w 0xa1c41042838002 0x4fc4a381cb0c56 0x2b5a143c025090e 0x122c251848f0626) (w 0x5ec14382828537 0x139424584d50a9a 0x4ac481829b1272 0x124c081800511aa))) (q (q (w 0x18c0648ccf0a82 0x5ee0008023108a 0xfec2b0805f06e1 0x1394000812902f6) (w 0x21140648103199e 0x1a1a02fc0630046 0x121c63b893f09ea 0xe844a3811d08a6)) (q (w 0x1b0462382550c42 0xd9c1a3805f12a6 0x333c272829b1272 0x150424580c90206) (w 0x49c0948125110a 0x4422812b1206 0x18c011800511aa 0x3261a98c1a80bf)))) (q (q (q (w 0x17c00281d311a9 0x5ee0118133110a 0x254c099809305d5 0xee4079817b091e) (w 0x150400288d500be 0xb9a0bdc0230002 0x1446a890301e6 0x5ee011817b00be)) (q (w 0x235402f83b903a5 0x8c0998885000a 0x2b5c04989528507 0x150414184a3091e) (w 0x1401188d50002 0x5ee0bd853c8507 0x1edc3dd876d00fd 0x3244a985410926))) (q (q (w 0x45c0f881d31206 0x158c2b08939058a 0xee418481eb10ca 0x17c141800511aa) (w 0x2b140bd80230002 0xa0c48180c912a6 0x8c46a80010772 0x235203fc05f000a)) (q (w 0x75c0798005019e 0x219402f8133110a 0x8c03f88ed020e 0x1954346896882f7) (w 0x185c2d285b70c92 0x74e49c84a515ae 0xa0e0b88a7701c9 0x74c4b7428785be))))))))) (q (q (q (q (q (q (q (q (w 0x123c2468953061e 0x1446a817b1272 0x15040238c490fe2 0x1fc476800100c6) (w 0x7443fc417b8046 0x51c247808312a6 0xb140f589391142 0x21940bd8903075e)) (q (w 0x1446a80f3020e 0x1fc476854100be 0x24820bdc0010046 0xb8660d81d38d66) (w 0xc9c50742e78c42 0x25a4432882105d7 0xb5c0dd81eb03e2 0x235448183af0612))) (q (q (w 0x1504245805f000a 0x4031807f11da 0xd9a02fc0231272 0x11c02f8349025e) (w 0x8c03f88ed0a82 0x26f202fc17b0002 0x185c2d28063943a 0x2b5c4a98903061f)) (q (w 0x17c251848f0536 0x1fc476854102f6 0x14000802311aa 0x8e00288488003) (w 0x87405286af1371 0xe140cb837f012e 0x95461c405f92e6 0x25e388805e80ff)))) (q (q (q (w 0x1c54480835315e5 0x5ee1c289b3043a 0x240414dc24d0745 0x5ee0bd841316da) (w 0x2f1a189c7151311 0x2c741858b91090e 0x1c6c441894512ce 0x15ec2bb857f0e2a)) (q (w 0xc5602d84030002 0x1c5418a829b16d9 0x42bf8313160a 0xa6e201812b0046) (w 0x30bc189c22303c1 0x2c4844315912a 0x42bd857700b6 0xc4c418812b11de))) (q (q (w 0x20c409588ef112a 0xc5e000857f10e2 0x27143fa80e90365 0x32bc578821d02e6) (w 0x27621b1c353112a 0x24521b2c1e102e6 0x2bb4011829b062e 0x1409589828537)) (q (w 0x8c14d802915da 0xc5e09584028537 0x24c463482370425 0x1c6c38a89671106) (w 0xa6c0118001160a 0xa6c09384028537 0xfbc072429b862e 0x1fd412680e9062f))))) (q (q (q (q (w 0x5cc02a89c5072e 0x22546578af1043a 0x2254189831506a6 0xc56194829080ab) (w 0x245402a812710e1 0x20c4095802911de 0xa657680230536 0x7dc02ac71515a1)) (q (w 0xd9e0f9829b97c6 0x41407b8135196d 0xd9c2098b490196 0x15dc00280f302f6) (w 0x42bf81f30af6 0x12e240804a81ef 0x14f42b184c9026a 0x5ec2098b490196))) (q (q (w 0x15ec2bb800506ce 0x3dc000857f03e6 0x2c1438a833082f7 0x18ac13f82928663) (w 0x13221b3c225080a 0x158c49b804b8096 0x1e44cd853d0a8a 0x1c5443187f7007a)) (q (w 0x42bf857b0aee 0x45c087811501ee 0x43c08b833102f6 0xa43a8802302f6) (w 0x3de000857f000a 0x1fd40bdc083028d 0x2c840fb8a070246 0x42bf887103c6)))) (q (q (q (w 0xd8c0cd89c48663 0x43c08b87f5112a 0x14f42b1804a8337 0x23bc000857b0aee) (w 0x1fd401e80e30336 0x454087811710a6 0x78c48a833101e6 0x1d4401180f710e2)) (q (w 0x15fc2ba8029000a 0x142025caed0002 0x7cc0144051888e 0x7dc1a7854081ef) (w 0x12c07b829b0826 0x8c01480050ea2 0x123c09782808337 0x2fc42a2893702aa))) (q (q (w 0x218c3fb856100f2 0x1c5429e85410916 0x3cc08a810f022e 0xa401180f70336) (w 0x4cc43840f78096 0x66e61788ef03c6 0x150448381fd0605 0x4cc09682c511de)) (q (w 0x66c1eb81e310e2 0x122c05f8a068337 0x150402d89c504a6 0x23ba14dc13311de) (w 0xa2417c89d90266 0xa6c1bd81e1049e 0x1fd44cd81e303e2 0x43c08b81430282)))))) (q (q (q (q (q (w 0x1d4401189150336 0x225402580050052 0x9a4071414181ee 0x1d4401180f70282) (w 0x2bb402580050052 0xa617682468047 0x86c45f81350659 0x3de3608ca48097)) (q (w 0x12e44489b30095 0x7845548515117d 0x120426487bb0096 0x57446288d308fa) (w 0x15d4444845f0dce 0x21ac0f1857b0aee 0x1400080070afe 0x5062a28c128097))) (q (q (w 0x233c404816b0711 0x11fc463871101fe 0x4dc0a080e7118a 0x78c2ba8889117e) (w 0x231207fc86b007a 0x4bc39684810282 0x1324469874b01fe 0x158c01e87b70f0e)) (q (w 0x14f442687e50abe 0x3cc08a810f022e 0x15ec2bb80110096 0x1c2bf886b03c6) (w 0x301a025c0050002 0x15c418640ff8a8a 0x1c44467414383c6 0x21340cdc1c915b6)))) (q (q (q (w 0x202404287e50286 0x15143c980ff0292 0x32da134c1e31112 0x9a4462829b8902) (w 0x15dc2ba800711a6 0x42bf886b0af6 0x66c4694269800a 0x21342af829b056e)) (q (w 0x9a407981150a7a 0x2724217812f026a 0x15ec43581e30096 0x8c2ba857f0aee) (w 0x12e00380050002 0x5740dd89c710d5 0x232424788c50aa6 0xdfc10d83f10d82))) (q (q (w 0x1b9c4e488bf06a6 0x1c820aec88908be 0x91c3b38787090a 0x1b2c27f85cb05da) (w 0x26bc09786f719ea 0x15040238005085e 0x9bc54d419b8002 0x123c23f88c9118e)) (q (w 0x22240f18141118a 0x33241fe8670848f 0x1bdc0aa846d09fe 0x21ac21a812d037e) (w 0x158427288d3048e 0x14f442687e50abe 0x45408781171572 0x22fc0ae835301e6))))) (q (q (q (q (w 0x1504023819b1392 0x14003804b16b2 0x33ba025c0010046 0x404396415d890e) (w 0x89413640f581ea 0x25a080c48311ea 0xd9204bc41b0ae2 0x210c123cc2f1452)) (q (w 0x2162134c3531052 0x324136c95113ae 0x25144eb885685db 0x9a613488248607) (w 0x132414d810111e5 0x20bc17780f50836 0x71c0d8432d9202 0x13541a7ccef0663))) (q (q (w 0xd8e29e84e50992 0x20bc0928129065a 0x15ec2bb804b0046 0x222c17a432d8002) (w 0x1e0a17ac8371072 0x1ba4350846d07a2 0x263c2d087670dde 0x3f4181826d0682)) (q (w 0x79c29f80050276 0x3241348363024a 0x8c19681e71862 0x15ec2bb857f0096) (w 0x2c8c41c42698002 0x16ec19e85a5107e 0x139c41b82250c56 0x20d4264848309be)))) (q (q (q (w 0x9b6015829b0e5a 0x4bc2bd85770096 0x4ac4218001026a 0x2c6441c432d84d2) (w 0xcf42cf85a5107e 0x20dc112862b0b76 0x132441a872d090e 0xcb429e84e50536)) (q (w 0x14fc09581351086 0x15dc0258269025e 0x16a134c0010af6 0x121c41b832d8626) (w 0xcb417a43419052 0xd4c0f3853f1836 0x20a4412882f1086 0x1edc3b6857f000a))) (q (q (w 0xd3c000857b0aee 0x14f427284c909aa 0x4079857b0aee 0x1744374873485eb) (w 0x167c2d288390b9a 0x20dc31582250b76 0x1cb414d8487106a 0x4ac097853f026a)) (q (w 0x14f427284c905ea 0x12c011826901e6 0x9a6000857b0aee 0x1fca17ac1f711e5) (w 0xee416281470106 0x1fcc00d830c865b 0x114c1628874869f 0x3c461781e113b2))))))) (q (q (q (q (q (q (w 0x78c17a43638772 0x30e061836310de 0x78c55481e1185d 0x3c46188ad110ee) (w 0x147440642f58772 0x11fc25182f486cb 0x48c0bd87fc85eb 0x21bc50681e31642)) (q (w 0x5ee1dc84a305ea 0x30a17ac1731879 0x15fc2ba86e702f6 0x9a41dc81390002) (w 0x78402d40c38096 0x5ee49d88a312a2 0x94c14482cb02e5 0x89402d8079138a))) (q (q (w 0xee445b89450fee 0x32bc10e81728597 0x1fb41c6c1e1138a 0x45c08783b9113e) (w 0x2c0434d897e871f 0x22bc61e8667084a 0x16c17181e10402 0x3240bd838f044a)) (q (w 0x43c08b82cb0772 0xa22111c3b90446 0x94c165c1e105f2 0x89402d8079138a) (w 0x220c434887710e6 0x45c08783b90446 0x95c30b828e8447 0x25fc2198244871f)))) (q (q (q (w 0x3114333869b0ba6 0x23f41c788f7091e 0x89401e807905c6 0x88c50689010ffa) (w 0xee400284a308fe 0x6721d1c117021e 0x5c1c643ad83c6 0x30ec3f9438d8772)) (q (w 0x2714229838c879b 0xe361dc83ad079a 0x308445283fd0ca5 0xc9c43c848b08de) (w 0x21fc21280c9017e 0x94c0dd81f1172a 0x23c60980ab138a 0xe3443a89ab10e6))) (q (q (w 0x30ec47940bf8772 0xe8c05f83cf90de 0x1edc3b687e709aa 0x43c08b853d09ca) (w 0x15fc01180c301e6 0xee4000857b0aee 0xa6a061c2690096 0x24aa1e8c135025e)) (q (w 0x2c8419643d3858a 0x2f641f8846d0376 0x132424183d30246 0x4d41dc802b0e5a) (w 0x6ec59087f2865b 0xfc42dd846d0c56 0x8940918bd9150a 0x1cb4010848707a6))))) (q (q (q (q (w 0xcb429e84e50992 0x10bc097804b0772 0x30c01183d1026a 0x42bb857b04d2) (w 0x21544dd8c248043 0x298c496432d82ee 0x894171838f1266 0x1e44558937142e)) (q (w 0x2e521e6c3b9079a 0x53c43f81bb15b6 0x21d44d580ab011e 0x1394264872d079a) (w 0x3cc08781170a7a 0x14fc09a83d10042 0xee4061842f025e 0x15fc2bb857b04d2))) (q (q (w 0x8602580010046 0x150402384811361 0x30e010813901c2 0x30c51986cb0535) (w 0x32ac0708541008e 0x30e01180210002 0x20c3fe8c310fd9 0x78c1dc81471642)) (q (w 0x21bc618887684d3 0x4e44d880df04d2 0x4b40fe8ba084d3 0x11c13481fd886a) (w 0x14f4272848108fe 0x8c01085410186 0x1d9a061c04b0002 0x88c1d188510092)))) (q (q (q (w 0x14f427281151956 0x7f400080f308fe 0x3cc29e84e50a82 0x8c01080c30002) (w 0x25c06540498096 0x26c4082832d02ee 0x4e42a08047000a 0x23ca061c0e10772)) (q (w 0xee41e98c31058a 0x1324015872c8197 0x1bdc27f80cb0906 0x30c51984350d96) (w 0x1242a080470096 0x4011802101c2 0x4161d688828187 0x4120fec2c51419))) (q (q (w 0x1cb4556422386c6 0x7f41118435025a 0x11c06585a9090e 0x32e27283b90a82) (w 0x10cc37582451531 0x30c065853c83fb 0x12c00080230042 0x124c3c040c38092)) (q (w 0x2fc1c687e310f2 0x15841e783b90192 0x2fe1dc8001065a 0x15140ce871114f1) (w 0x206a065c3b9029e 0x32c0f8881305ae 0x11bc18e801f0916 0x121c5d5867107fa)))))) (q (q (q (q (q (w 0x13fc0df872d1992 0x1b2c37b8ba1155a 0x2fc5198435025a 0x42a0804716b2) (w 0x43c08b853d09ca 0x12406180f3022a 0x7e01180210096 0x322024c1dd012d)) (q (w 0x25e417883903ce 0x2af405fc7bd03f5 0x120423f815519de 0x12c2478097024a) (w 0x842a0804716b2 0x30e00f80010046 0x124c2d081fb0015 0x2e61882ed0606))) (q (q (w 0x21bc480804905dd 0x11c05680fd0016 0x124c136400b81e6 0x28cc42180970d96) (w 0x172024c001024e 0x125c62b84f51382 0x32e0fe855880bb 0x290c556805d13d2)) (q (w 0x77420d85710202 0x21bc48088f305de 0x3cc002800b03ce 0x1d9c39687b50a76) (w 0x56409e813b0e42 0x1c8c3a980ad01fa 0x150402380490056 0x2af40008b5901c2)))) (q (q (q (w 0x2d6402580e10056 0x40118541008e 0x2e01080c3003e 0x23f2024c22517ed) (w 0x24fc62b84ff1706 0x121c3da821518ee 0x188402488f502ba 0x13942a0804711ee)) (q (w 0x12647980010a7a 0x21e40bd826f13b1 0x32449d89511146 0x210c1a0882480bb) (w 0x2ce43f180d0815b 0x293c2e286a106a2 0x118c23286cb18e6 0x71c5d084d50866))) (q (q (w 0x17424980ad027e 0x94243802d004e 0x2ae4272855f16b2 0x146c36e402786a6) (w 0x17642b289e907fa 0x26c43da87d30e66 0x1cb43908abd042a 0x1762a0804716b2)) (q (w 0x71c540841b10a1 0x894315813f0b76 0x23d4417890111e6 0x7c2a0804b004e) (w 0x139402e8487004a 0x84061800b0a7a 0x9e00280010046 0x124c52786cb09a9))))) (q (q (q (q (w 0x12447e81c7015b 0x20bc48082e3027e 0x9c5c681e7044a 0x1402e8025090e) (w 0x30c00f85410096 0x2c29e84e50042 0x138a013c0010046 0x10d442180971756)) (q (w 0x7c0258027024e 0x9e00080230042 0x126417892309c5 0x20dc41f82250679) (w 0x20d40f3804915fe 0x4944178843012e 0x150402580270006 0x139401080c3003e))) (q (q (w 0x66c000800b0a7a 0xc42001c0230042 0x2cf447389850b3e 0x306c25588e10a3a) (w 0x37c1ad829b02aa 0x202c02c80831066 0x3cc0ef81471142 0x11fc505857b0aee)) (q (w 0x27240f18c2711ba 0x42bf886d11ae 0x2e0018005117a 0x554255851d0c71) (w 0x164041883301be 0x77c0a388a11016 0x7e0f18c2711ba 0x1b046238a5b1915)))) (q (q (q (w 0x2d1459e88e10043 0x1b9c14d86390e22 0x12040018005117a 0x9e000847f08fa) (w 0x1a3c17a864904e9 0x202c06e830b0666 0x5ac63783890a2e 0xd401c82e311ce)) (q (w 0x37c07388330106 0x5bc00f8b9b004e 0x2c29e88eb09aa 0x282c23e847f0f6e) (w 0x78c5548c2711ba 0x1445e80231392 0x15dc2ba88d7111a 0x42bf886d0af6))) (q (q (w 0xcbc405400b8006 0x199465e8ad4803f 0x137c27388df0d1a 0x18e434480b10906) (w 0x235c00288bd0056 0x2c41680010aee 0x2c2013c00311d6 0x14f427284d50662)) (q (w 0x15ec005882d004e 0xc00080230aee 0x9e59186388017 0xb1201ac3251415) (w 0x12600288bd01e6 0x248c639851718dd 0x15144738ad50966 0xb9c470808f05ae)))))))) (q (q (q (q (w 0x124c024853d09ca 0x122c4e482e711c2 0x235c0008541006a 0x2c0018005117a) (w 0x72c315801e8093 0x94243813f11be 0xd4251848b00ba 0x49c45e88d70a82)) (q (w 0x7e272853b024a 0x1d9c63b80cb0991 0x74c1d0404b8e42 0x238436082550c42) (w 0x2ab4212804b0926 0x56407a848b0906 0x11c01587230ea6 0x128c00f853d01fa))) (q (q (w 0x22f446b8541006a 0x20b40928127000a 0x2c5ac80030092 0x9a025c0010046) (w 0x122463b84df09ce 0x3d43d5804b018a 0x49400f853d0056 0x128c4758049105a)) (q (w 0x2c2a08047006a 0x22f4000802311ae 0x1592005c0050006 0x202c3e78adb0392) (w 0x14c4299878911ce 0x3cc29e8c7909ca 0x23742a281e3019e 0x15ec09583d1105a)))) (q (q (w 0x66c43685750aee 0x22f4005842f0266 0x400280230006 0x242c38a89508007) (w 0x7e38a88ee8017 0x21d40a38083069d 0x22841d781f705e6 0x8e079810702ee)) (w 0x51a013c71501c5 0xae079810702ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69277353590888),(1,66527567872052),(2,8121024553),(3,92369178271848),(4,594282856124500891624589729940),(5,15435874368),(7,98966516727957),(8,92367097757721),(9,138553096519884),(12,981897982156013608),(14,119860593524883),(15,139100435251254),(16,76775645023141753464930473),(17,4503239680942548337393772934709269),(19,76471347253640728639242304),(20,10847185470977632165894),(21,6789090944638450384917),(23,66498889919009148548358277),(24,2150170653798176376842518299582470),(33,138550545940501),(40,869299743725289634),(42,15302459585),(45,1031427681043259561),(47,42041703689753284469790917725640695956),(49,8560320698764405153812),(51,48851238468252644228370257188305051654),(52,2598298180568704455863116963442118672037126150),(54,1992487067235167412230),(55,68916741616797848047919252),(56,32040260867457414976389126),(63,8523251547150365376681),(73,127008962420905),(76,224853819301909),(80,9408668240540165546146),(83,66800826099900788803485832),(84,3689673084911405285380),(85,132504641413273),(86,2576145826152975312239782777118748),(92,549711271537550549223010877575),(95,15053115177381474820146),(96,42041865968838363126800991596039045268),(99,32071479521656860845919319636179132571),(100,1040432681274745001),(102,47853830559877482074510055438421164040),(103,905316444572688532),(106,6494006103054195196039),(114,102266259734690),(118,42208100642526010571310295726876237979),(120,101167217795220),(123,1040432131384664217),(127,905311496300560519),(130,9297920205604111433758),(133,138553096544457),(142,1071984270166769830),(144,68915524041608742923608212),(145,1031423831812808851),(160,905324690909896839),(161,626464761238852269562731331731),(168,1040435979876753580),(169,132506520494249),(170,477431043424051218),(171,477901681466904751056946012308),(173,1080962876816883733),(174,27448352793),(179,16912351296),(181,122106193763040056371306546),(182,74355727132377067843477652),(184,1139514621251829917),(185,860288145685758111),(186,917568),(187,88520953937948),(188,3911164658322120491036),(190,851279847053607069),(191,9298240004618901536972),(193,7416415369282519769236),(196,594266533116877136937743876136),(198,477432693832400924),(199,56826191963905616159858828),(205,4464589504579126173751),(206,9297920209457838096438),(207,76473302878739515617616004),(208,32040223973968167710171140),(209,869298643609600157),(210,918843738142531741),(212,34156065582283494900760604),(213,819754098428919829),(216,17593863929861),(222,98967322140813),(230,122116118079801222796402705),(231,105015844151461),(232,1040432681274646675),(234,1148522920622260386),(237,4503239691822622491081436701073556),(239,6789163014883583885457),(240,1139514621721690274),(243,833266548525178984),(244,7674552683927042113669),(250,1121523865061089433),(251,7416419872882147139732),(252,2028401911310838193864330094723078),(261,1992424016840384200708),(264,454899300049461268),(265,4685981958661636603942),(266,172881056573557672137484679695647142625284),(267,846777347407716521),(268,10773348923201055662084),(269,628947895979257966596365500564),(279,810742502202318980),(280,75264044833085625088704680),(281,1026919682362613892),(282,1026919682631049348),(285,9408668240540769550498),(286,16912924697),(288,122106193803569703835672620),(289,247607655152386282469445484550),(290,10846928735012546469894),(291,5131905246973364407657438331003028),(292,8191345271156719689873),(293,16912924824),(303,609136625549358428175966994566),(304,1035923583082487942),(306,9408668240540568223906),(307,7379458821942680289296),(309,539803519761609985081052635269),(311,5132068668962635908014202881851551),(316,8781695141208258961583),(317,468430992672546863),(318,454896551270432809),(319,869296994543542434),(320,9298059841938081497142),(321,5131994375935777747448446611333268),(322,119860794826887),(323,5131994375330945893751908688101423),(331,76473265944715673285705885),(332,4503239674595355770091976782979220),(333,3911115110478740865030),(335,75564874335441879613825181),(336,127008962322596),(337,1085493417768173721),(340,66497856775239681491280019),(342,1040433780048076967),(343,7305698876043176247431),(344,16912678967),(347,549711874561614315484080308240),(348,14905446628856040955950),(353,626473225859542497703018864788),(354,905324691513876628),(355,36890539552946830690262018119471087656),(357,42040709774929214065692443350622552200),(363,1085478024403820697),(368,8560329690579155214505),(369,1139543212245196964),(370,98966516727829),(371,8523301094442914996393),(373,4169256923773343604753),(376,1026919681288339477),(378,55314702688530248192221337),(382,1107986675685302447),(385,68915560944111235617292316),(388,76773578708544385933361224),(390,4503239674595355770091976715829395),(391,8523427179280904658964),(393,626454788412605287701530558623),(394,596757223496108491664774152328),(395,619027450555899340452879679642),(396,42374132294023941251523539854007967892),(397,1107986675685277859),(399,3689673094257388437510),(404,1085469776657326242),(412,32040223987486663173701636),(413,6752319077325906935860),(417,1080969475564830864),(418,1040457423171952804),(431,1121499673590669476),(434,6715263423304461525046),(435,567037293636411775320296013960),(441,72544293838901077106565273),(443,7969862735186661417108),(448,549913919243582615682515474374730478403590),(453,50780529794073310414471184),(455,69823915520285844989608071),(459,104465954168998),(463,1107989974287311029),(470,9297920208908082282550),(480,833231906056503320),(488,477431043759611959),(492,1974398),(498,9298023808193998979227),(502,1108009767241474203),(514,1031430430090764457),(522,2576128493480935996488625955446809),(524,292763115857453076),(528,113260906021007),(532,14610298723676822274079),(533,69825297096763),(571,896305396087570564),(572,63777626210742465494925444),(573,124804368744580),(590,126457663258823),(591,113263121064070),(592,126457663250566),(612,1837526928123871308),(614,923326993851793540),(616,932334193106534532),(617,8080394567646673240198),(618,3911128627875028762652),(619,986377388634980484),(624,314468809206250796973058859014),(625,139098422378520),(643,69826572312649),(645,1144046262788169902),(668,14631461010),(676,1121522214787014809),(681,905324690909896852),(693,9335169515514481582200),(709,262474420123940274566078980100),(723,15436906723),(739,1139532215181967388),(746,122106193749526507300593708),(748,807175292440344968573776969734),(752,9150490359409638965264),(801,139101106733120),(802,191321265004572),(817,138554573168781),(832,9408884439714182586569),(835,1144046262788145326),(851,1135032463845695593),(852,1112492474403037348),(858,876608),(877,3689691127347461300230),(892,144297005627672252234122056335389779705860),(910,213856219611140),(911,1148555905367113890),(912,216055242866692),(913,218254266122244),(914,8191210155471317229725),(916,222652312633348),(917,3318039),(918,224851335888900),(919,945855437886095507),(945,3350821),(948,3252519),(949,3285287),(951,2150190460838805019490860472279079),(952,1769972931565568044),(954,1783483730447679532),(957,1842030525603495980),(960,1751958535203831884),(963,1769972933713313868),(964,1806001730732277836),(969,905310946544746641),(975,1012673340068401136490722476062),(976,1067410293070250020),(985,3318087),(987,1824016129241759820),(989,1783483732595425356),(990,224307217989731),(1000,3318109),(1010,756685010740740136),(1018,864771401797632064),(1019,138548264091780),(1020,1143994578694602878),(1021,1080944183911415920),(1022,819735405523927094),(1035,8486263457566811160592),(1043,1085494517279432839),(1049,810728206269186100),(1054,14905541226988472623148),(1060,11274813480),(1069,3431333108283651366932),(1075,1139543212447015138),(1093,66527366520839),(1095,8523224525002509770911),(1097,1085493417767805061),(1102,454893802491289620),(1104,6752269527285920596103),(1106,572019281996062790),(1107,9335097462319832539309),(1108,571992890025443359),(1126,12080627764),(1133,1134992872366907445),(1138,1801498678444589074),(1164,1117012568181407864),(1166,1085495067035615368),(1167,8560329705973257527462),(1168,8560329705973257527465),(1169,455617247499249269109257183326),(1170,1116972980930379896),(1171,32989040254996),(1195,292768063861006357),(1208,8855473083358559150134),(1209,6936804533563372576901),(1210,8523332621290513440904),(1214,1071984270166614182),(1215,572024230469492798),(1217,833265441161150488),(1219,2039872),(1221,972878685253345416),(1224,119307280253000),(1225,119305065267224),(1226,12080578612),(1227,833265447134494760),(1228,508942496182009897),(1232,8597047484457519939624),(1234,1121531562515046584),(1235,977386682523910208),(1238,833250051756556328),(1239,572024229194113079),(1240,1992383481144800231428),(1242,30239925592079),(1243,8191070527389791625358),(1246,30240126828564),(1247,846777897163399315),(1250,855785096552456327),(1255,833250050884157480),(1256,833258850064728118),(1257,8855464059666629992472),(1258,571989054014914226403918758020),(1259,9334881264245931221140),(1260,855785096552505513),(1262,1044936279962443912),(1263,8523301086745796616327),(1271,32040223973969267557728260),(1273,1139538264443338957),(1274,34088551882790),(1275,3726535066004918345748),(1278,9224412492627606724791),(1279,3837377660034230853670),(1280,4169419059958408093734),(1282,571992890495377446),(1283,125357748912192),(1286,125357748830262),(1288,846777897297813668),(1289,9076816013242425368754),(1292,8449437548707872874653),(1293,1121496924677243028),(1294,127558718603301),(1296,869298644079460514),(1297,1130506872711053460),(1298,1080949679992283157),(1299,1121499673590669445),(1300,828761849185280148),(1301,29140413874201),(1302,136901949841589),(1303,9335097462319832473764),(1304,69825297104947),(1305,69827176177695),(1306,238708374114467845),(1309,8523260544995784310824),(1310,136904701452472),(1311,8191075032088595030158),(1313,3689691127897217089540),(1315,623979815286658158755778363540),(1319,572024230469492830),(1321,1121523316177813670),(1323,7084401004151521427520),(1324,9076694401758298259591),(1325,1144046262788087982),(1328,7969822193993922060423),(1330,552178688360620756272785014926),(1331,139654889455711),(1332,972878685320454277),(1333,1121523316177961144),(1334,6936804533563037032601),(1336,75564874335441879278280861),(1338,9076843046387409870919),(1341,62870636653088118829883528),(1343,9076843046387410083975),(1344,1022420481855627428),(1345,77077581330140232613699719),(1347,1080989263015518249),(1348,1040432681274720391),(1349,8191210148874247463057),(1351,9298023808193663434908),(1352,8449433044008532385925),(1354,76473819184913246393303202),(1355,4685981958109867147281),(1357,1040435979876753589),(1358,4685765761686575513631),(1359,101167352037439),(1360,55617339782623201795563614),(1361,571992890360979485),(1362,1080943079768596521),(1364,8191183131675536392351),(1366,123315119551120140694773822),(1367,941309501624598536),(1368,572019281995833382),(1372,9261094287950891442270),(1373,85772108734599),(1376,1085495068914893005),(1378,6912983113),(1381,1080973869852729385),(1383,16912924830),(1384,16913301704),(1385,125355601207437),(1388,131953610063903),(1391,8855464075059792781364),(1392,9372026978707803414633),(1393,8855464076159304409142),(1394,1080989268317249641),(1395,1135039062794510441),(1396,1080990362527146085),(1399,21103786615273720946204201115187200004),(1400,846777897163571333),(1401,9076667380160534036652),(1408,495453140528414793),(1411,617050326775963684),(1413,508966138500735047),(1414,468400752277233669),(1415,981897982156210240),(1416,69822679752751),(1420,4685981958661636636742),(1421,9408979012556504359090),(1424,6789163015433339699335),(1426,69827176046639),(1427,69825296998447),(1429,614076294861681134167680811156),(1434,1139516820879220884),(1437,1107986125593821247),(1438,57181517660167),(1441,22542136057861),(1442,172882219891470141118145841943729028612100),(1447,10201071640),(1449,1139511323186667673),(1450,8523702366),(1452,69825297129531),(1457,3837283095438648746009),(1459,328785314934104084),(1460,9076838520244908998831),(1461,3837377657284981891077),(1463,105011884277854),(1464,70124486763719268796407943),(1467,15053047628335000698926),(1474,103366442524835),(1475,869295895300300828),(1476,1080983771162443888),(1484,3431364642826690428934),(1485,98966516703367),(1486,67102983767833649421090950),(1488,314468809981113139906455519260),(1490,8855464068462723014696),(1491,65288783476248604302254213),(1492,7969822189595405721735),(1493,572019281996005438),(1501,8892375604550803300525),(1502,8855193826645483528232),(1503,136905037242597),(1505,9187519006128649724039),(1508,67102393580122876314640519),(1510,508966138433806372),(1512,8818543570815791923359),(1514,74357719601440902302261449),(1515,8191286718315256610975),(1518,8191295734861366821023),(1519,32988906012701),(1520,8560320698772794704004),(1522,7969898750789071044753),(1523,972878685253345428),(1524,292768063391268881),(1525,9335137996365948010660),(1526,292768063861006353),(1527,508942496181755921),(1529,69826370871355),(1532,8117540284314816872607),(1533,571992890830938160),(1534,9187586561223779877033),(1540,70126220762165797121491079),(1544,70126220762173494038659208),(1545,7969898764533436194951),(1549,1040432681274720425),(1550,98410317651988),(1555,905324691513933977),(1556,14647174191377277050886),(1558,1148518522240155807),(1560,1031424932129874068),(1562,1144046262788145329),(1563,8449455565305607004329),(1564,8523251547150365376678),(1565,905324691513925785),(1566,855784545857093785),(1571,1040457421293019305),(1572,224853684822022),(1576,1080990362527146057),(1581,70124486763722567666942116),(1582,74357276694911356073320595),(1583,74356059178275094828277929),(1584,4990047236500344252625270697410694),(1586,247726568686919684),(1587,1139548160517439645),(1588,869295344739205279),(1592,7969930299079226695815),(1593,8523726939),(1594,999886538786611342),(1595,30830486416546749686530052),(1597,38387305910391852656607276),(1598,70124486763723117422649479),(1599,1121532109115932726),(1600,9150292209824074612856),(1601,30829305680793252013326340),(1602,1135008822264774680),(1611,262460819745340580137078677510),(1613,32039854985043494433767428),(1615,8560118009301034123397),(1616,8781690621112601616550),(1621,8523472969),(1623,846777347407683748),(1626,35737685082141),(1630,1071983720276615337),(1631,113263121064073),(1636,262474119257666047147497807878),(1637,463904850171043881),(1639,6174449689),(1640,129757741858853),(1646,1630302),(1649,7969822201690503454867),(1655,27447730180),(1662,1121515618052923526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306c25683590629 0xd6316825505ce 0x392024c10309c5 0x31a025c1730e4a) (w 0x1a3c291405d8346 0xfc0e486ef0956 0xad415f818108d6 0xa6c0aa815f0582)) (q (w 0xdc41a6834b0432 0xc00283fb196a 0x1e1c3e2853b0afe 0x13243b187890eaa) (w 0x42bd857709ca 0x245204bc47f0902 0x2a058c71b0e22 0x30e245848f188e))) (q (q (w 0x11412282e90de5 0x199c58085d30d36 0x1b9c06180210016 0x15450340458d12) (w 0x154022817480ab 0x1d9c00284d5012e 0x15ec2bb84e50f0e 0x78c5548c270002)) (q (w 0x24b2022c3af0aea 0x306c4f787231116 0xdc41a3834d005a 0x14ec00183fb196a) (w 0x135401384e50f76 0x78c6138045075a 0x15dc2bd84e5075e 0x1c5443840458002)))) (q (q (q (w 0x13942bd84d5012e 0x42bf88830aee 0x31ec592846a80ab 0x27bc062c211107a) (w 0xdc434e834b005a 0x1c5443883fb196a 0x11426a888300aa 0xc29d84e50f6e)) (q (w 0x42bd85770afe 0xc3438887f6808b 0x5cc0d9405583c6 0x2b443fb815302c2) (w 0xebc61380550ae2 0x227a02ac1e31142 0x1540ff88b705c6 0x22bc0a187fa80ab))) (q (q (w 0x78c450805512ce 0xb8c13b82f480ab 0x218c42b885f02a6 0x15604180551096) (w 0x2cf440a8021102d 0x1543448b450a3a 0x77c0aa80590956 0x3e4083802b1892)) (q (w 0x4373853d01e6 0x78c55481390006 0x11fc23e8481075e 0x15fc2ba847d0992) (w 0x42bb857b008a 0x41c2e3802280ab 0x309c02a83ad0a7a 0x15fc2ba800303c6))))) (q (q (q (q (w 0x8e02283af0002 0x201428e871110fd 0x55402c80890956 0xc29e80f90056) (w 0x5dc0fb88751106 0x8c29e80f3020e 0x15dc2bf8003008a 0xbaa011c3af0002)) (q (w 0x92447e880d0392 0xc04b88f30156 0x15fc43781e30aea 0x15ec26a855f0046) (w 0xae000857709ca 0xb8c04d836511f9 0x20c11384ab0076 0x283401e87fd007e))) (q (q (w 0x15dc251829b02aa 0x21440a180f90af6 0x3cc2ba8003020e 0x240400f802b0a7a) (w 0x2244000857f10de 0x33c47940458046 0xac29e80f3008a 0x21bc0f18901003e)) (q (w 0x8e000857f0046 0xd2c01680c50911 0xfec65a83710d3a 0x1edc29d8003012e) (w 0x15ec27287810f46 0x28d2015c0010aee 0x33bc012802d10b6 0x1394264853b0006)))) (q (q (q (w 0x116000857b0aee 0x139426a802b169e 0x156000857b0aee 0xfc55740978046) (w 0x128c0aa854b0b3a 0x32f441c40c58d8a 0xbc434686650cce 0x31e24184df09ce)) (q (w 0x114c0b981710585 0x32e35586b30742 0x177c52d845317a1 0x188406580d19242) (w 0x222c41c86c104aa 0xc406289ef106a 0x20a42bd85770dce 0x77408480f901e6))) (q (q (w 0x15c40248689104a 0x14f4421836105ca 0x15fc0118097199e 0x31c00185750002) (w 0x333c421853d0092 0x40018361012e 0x1140c640318046 0x8c018882f199e)) (q (w 0x42bd85770006 0xc638a88c08047 0x15dc272802b09a9 0x65a015c0010af6) (w 0x7a404d80b302e2 0x1c44467851d1012 0x1f9401f84ab0a2e 0x231414d8155007a)))))) (q (q (q (q (q (w 0x50c14c8165058e 0x3e4083884d0ae2 0xc4015853d01e6 0x1c43581e311a6) (w 0x15dc2bd80231112 0x400285750afe 0x95400540238006 0xc638a89068017)) (q (w 0xfe1018c1b1145 0x2d3a022c61b05c1 0x1ef435040498206 0x26c41fc834d0ef6) (w 0x10d421986cb1732 0x11c2728ba10672 0x123c23f848116b2 0x2a8c1fd8b98812f))) (q (q (w 0x4dc1a685d88137 0x124c39587b30f6e 0x309c1fc892d107a 0xe5c0bb8b9904aa) (w 0x2e8404b8425086a 0xebc09c84e50136 0x281a062c541008e 0xa0438a84a30186)) (q (w 0x30e24584a3091e 0x9e1d780270339 0x244448589231341 0x23c16b82e7096e) (w 0x9c0f98907134e 0x150424580c50186 0x8c0018001000a 0x2ddc63940c5875e)))) (q (q (q (w 0x25c19c843319de 0x11fc24084e51742 0x68404d40c7891e 0x120402384e50ac2) (w 0xb0434a40dd88fe 0x854231846506e2 0x25c0638125027e 0x32ac25380dd1742)) (q (w 0x14ec0008481094a 0x8c2a0804709ca 0x118c1b840978006 0x1b6c054813f005a) (w 0x139429d8415024a 0x138c42140c7808e 0x3762728ba1018e 0x32d404d80c71461))) (q (q (w 0x191424b40df808e 0x1ecc3e8821301c3 0x2e641fc883d192e 0x37421a8433018e) (w 0x2d6404b80df1742 0x13940018001000a 0x31e0118541008e 0x59a061c0c30a81)) (q (w 0x2c2c63b40dd8e2a 0x311c484848715de 0x441881251216 0x1504023848b0006) (w 0x1b34159877a81bf 0x1bd455680e50cda 0x109422284470dee 0x37c1d58397007e))))) (q (q (q (q (w 0x40ba80ad0016 0x2e2a084e50a76 0x23409f81c5101d 0x241c034891d00b2) (w 0x150424588311222 0x1a62a0804701ba 0x293c26482e90f3d 0x49c5d584930426)) (q (w 0x14ec000883101be 0x376011854109ca 0x95421f81271071 0x10943b883970f32) (w 0x1bdc59382bb0d9a 0x13fc58586930de2 0xeac5508cc909ee 0x2c2b0806901ba))) (q (q (w 0x150402380c70186 0x14ec0118001000a 0xb9a005c0c509ca 0x1c4c499406993aa) (w 0x7a061c907126e 0x3160058901012e 0x9ec12287690f75 0x2eac10985a10ac2)) (q (w 0x23dc47a8493015a 0x11c25b86210c56 0x2ac47e85410916 0x8c00080050a8a) (w 0x314479808f09ca 0x31c00f40c58016 0x2e00580c51202 0x2ab434e81a70ab1)))) (q (q (q (w 0x11f465584e10536 0x15040238c4901f2 0x734133401f8a7a 0x21540f58027028e) (w 0x1b43918729003e 0x41628541008e 0x3cc1d78ccf0046 0x14f4084810701f2)) (q (w 0x12d2013c0030016 0x14cc04682f10c56 0x73455688010906 0x122c1b08049086a) (w 0x1c8c394801f106a 0x15040238c4900da 0x429e80f90212 0xc0058ccf0046))) (q (q (w 0x7ac0674027804e 0x7c046c8f30093 0x21442a0804700da 0x429e80f3020e) (w 0x333c013882f0046 0x2122005c0030016 0x9e002800b012e 0x2b43d987d101c1)) (q (w 0x1c441fc88cf107a 0x26c5d084351732 0xc00088d309ca 0x8c2a080470022) (w 0x21240058005004e 0x2302013c0050016 0xe2c2a281cd06ee 0x1ca400f81eb118a))))))) (q (q (q (q (q (q (w 0x424036884d0e46 0x14f407980f9020e 0x440018001004e 0x150402388bf000e) (w 0x1e01180050016 0x42bd857707a2 0x26d406684708017 0xe02008c42f1622)) (q (w 0x24da00fc1f907f2 0x8e0bb80cf0062 0x326a013c0f3020e 0x9c1b784e5005a) (w 0x15ec005812f0056 0x4cc09a83490aee 0x2e00380030002 0x9e4fa80290ded))) (q (q (w 0x11fc14d872d017d 0x10ec55640298902 0xaf439687230eea 0x2e641b7842b005a) (w 0x1504097853b09ca 0x4d41a481390016 0x1c00180010266 0x4ac0cd8b4e8017)) (q (w 0x2e003800b00aa 0xd242178011003d 0x7e0b5868c8023 0x2d3c0bb80cf0185) (w 0x137c2738011003e 0x1324039848309d2 0x142bb857b0536 0x333c00081330692)))) (q (q (q (w 0x1ca404c810701e6 0x1c7439887230eb6 0x14f407c81350212 0x4600180070016) (w 0x8e0798023169d 0x442a0819b09c2 0x2c667853d020e 0x409981350692)) (q (w 0x2122005c0070006 0x4600580050056 0x139c388801f119d 0x1324469848309be) (w 0x3e408480990e52 0x15dc2bd80110a7a 0x409a8349000a 0x600580070006))) (q (q (w 0x2c000819b1091 0x8a000c007000a 0x109403f4003820e 0x18fc58086f31292) (w 0xd4c0f3863d0c76 0x1e00280011196 0x18fc379842f0d69 0x2522005c0010c76)) (q (w 0x1dac12285cf0192 0x18f431d829d11ca 0x4a447c88e31196 0x21ec61d883b024a) (w 0x18ec31f86f10afe 0x24bc0f380051196 0x238c00588f9000e 0x173c4a440078002))))) (q (q (q (q (w 0x18f431d823704aa 0x2584381895c8017 0x1bca003c001000e 0x18fc3818961153e) (w 0x232c47c800b0c76 0x1a841a4800512ba 0x4003863d0c7e 0x173436089488023)) (q (w 0x1bcc212853f0742 0xd1c31d870312c2 0xd2447c895d0016 0x14465863d0d42) (w 0x7e000863f000e 0x7c3788c2d12c1 0x273c41d812710f6 0xd2447c800b0022))) (q (q (w 0x18ec31f86a1068e 0x1400088cb0c7a 0x286c4594001800e 0x1b1a002c1ff111a) (w 0x2102003c62f0a86 0xc62005c86101fa 0x461a9896d0d7e 0x7e0f585470295)) (q (w 0xea011c70712dd 0x44ca402b8cc6 0xc64eb896a805b 0x32841cb830514b5) (w 0xee12a82e71836 0x9341cc845512dd 0x4435d837f02fa 0x461a9800113ae)))) (q (q (q (w 0x245202acb3512d5 0xd4c1bf89d70822 0x28a4579821a80db 0x317c510407386a6) (w 0xc60008030812f 0x114c0b9817d042d 0x26e09388808133 0x445983970132)) (q (w 0x464420892504a6 0x401881150222 0x2fe23f89348063 0x46188943058a) (w 0xd4c123896a8187 0x30c420809b1166 0xdec16540c38002 0x16843d086e4818b))) (q (q (w 0x11fc49a8c270b2e 0x16c6578943040e 0xe74351896b018a 0x253c03c89c504a6) (w 0x45c08780c9124a 0x31e00088b306a6 0x2562b180950309 0x5cc54a89d9062d)) (q (w 0x32bc08d821d01d2 0x22cc1a9831315e2 0x26c000896b018e 0xc406180c71082) (w 0x8741be40318002 0x31e17e817c8187 0x117423c847b1425 0x1cc04c81110232)))))) (q (q (q (q (q (w 0xbf41ce820104a6 0x117c1a986e7145a 0x4204cc0310d76 0x8ea002c001000a) (w 0x5f43fc835f043a 0xbf41ce820104a6 0x26400281110232 0x1601886bb06a6)) (q (w 0x1334268870f0025 0x1c5c4b3401189ae 0x45c08780108133 0x24dc55889668023) (w 0x1aec4a880070e2e 0x3ac54a86b6819b 0x16c08d821d0b4e 0x3340f08a2706be))) (q (q (w 0x80412980730022 0x32417e839d046e 0xc435d83530dce 0x1c49b4011800a) (w 0x3360f0802280e7 0x3761bf81e1148d 0xbf41ce82010199 0x1fe2066c3530d76)) (q (w 0x169c05080e518ba 0x289c1af805b043a 0x80412980dd019a 0x32451682fd073a) (w 0xc435d80050022 0x55a002c35308be 0x874028401186a6 0xe741cb86a90063)))) (q (q (q (w 0x44088892504a6 0x22cc489841112e6 0x2252008c3530002 0xc43fa40a1970e) (w 0xe740be825306be 0x4640508a2d05fa 0x4435d806d0222 0x46002835302de)) (q (w 0x103c510805113b1 0xfbc07489248063 0x27641cb80e504a6 0x87457980510d46) (w 0x1540188af1195e 0xd4c00088b31226 0x1561a980968063 0x169c0758a1301c9))) (q (q (w 0xd7c02d87f5043a 0x32406e8a57144e 0x94c10082fd145a 0xd4c01886bb073a) (w 0x2bcc10e835e80db 0xe74100806d00aa 0x1400880310d76 0x32fc148400586a6)) (q (w 0x39419a80350023 0x1b1c1828a5b0a22 0xe5c30f897d1242 0x1aec1ce83590d66) (w 0x16002802c8063 0x934112862b18b5 0x250c49a805b03c2 0x28ba01ac8b312d6))))) (q (q (q (q (w 0xe9447440558442 0x1600080050762 0x2462036c67f0bbd 0x5a426940978b0a) (w 0x210461d80be8143 0x33600088ff0256 0x249206ec70312d9 0x2e608781170172)) (q (w 0x220206fc12b1081 0x33400088ff0266 0x38638a8912819b 0x2492066c0050199) (w 0x38e59081470106 0x6da073c41b14d9 0xabc062849d0a1e 0x3160f0824f016e))) (q (q (w 0x2dc14482f9036d 0x19742c780e5049e 0x2e448c40f58dca 0x3d42b3856d0b12) (w 0x31461b837d0d5e 0x249403c838f1316 0x30ec0f180e3022e 0x89407381231166)) (q (w 0x31651780e48173 0x220442080010171 0x250c4b581330256 0x1400088ff019a) (w 0x3363108c088173 0x78461b8a810189 0x18ac147829305ee 0x220a062c225011e)))) (q (q (q (w 0x1fdc03c81331316 0x2b3a073c10f022e 0x151c48080e717ce 0x1fda073c0b9000a) (w 0x39a07ac08300f2 0x2e2073c0b90e1e 0xc9c54e40b98e1e 0x39c002824a8203)) (q (w 0x4b635c8bfc81cf 0x167205cc0b901cd 0x1f406640e7850a 0xbec2858974819b) (w 0x95c4ef849b023a 0x874072413780fa 0x4ee1bf838506aa 0x4f62b4856f0039))) (q (q (w 0x23a438780b911d5 0x37a05cc0010172 0x1447f8263135a 0x1600080b90776) (w 0xb205cc1651231 0x15ec2a04005800a 0x43c492402d8926 0x51e32b85be8287)) (q (w 0xd6c63e8c9f1249 0x22cc17a8c1b066a 0xca4008415584aa 0x1141ac897d0a22) (w 0x25aa008c2551836 0x7ac18440458002 0x41c00f886282af 0x15fc527415981e6)))))))) (q (q (q (q (q (q (q (w 0x4b44a8847f020a 0xdb2082c54712de 0x4cc4418be701e6 0x4162a381050692) (w 0x41434e815906d9 0x43407a4105800a 0x7ac2a3814f003e 0x1408288db01eb)) (q (w 0x12ec28484a0820b 0x11fc0394159896e 0xc2039c0450d76 0x1cc11e403184aa) (w 0x1c5c4b381051086 0x92a039c0450e0e 0x11403983b1078a 0x7ac42f4073928a))) (q (q (w 0x416079815b0312 0x16fa0afc3c51085 0x24920b3c62b044e 0x14ac48c416982c2) (w 0x163c186416b8a4a 0x22cc0a580e30b26 0x3cc081884103ba 0x89c015816681c7)) (q (w 0x218c1a48cb48057 0x151c0fa80f51202 0x3d63148005078a 0x15ec0b3c5770535) (w 0x4a40bac48f0a82 0x26944a88937024a 0x22dc35d83b10062 0x8f44b780f51086)))) (q (q (q (w 0x11438380f51086 0x124430404580e6 0x2492039c0f3020e 0x44c0c5816501ce) (w 0x25f2073c0e903c6 0x95460d83970df6 0x5ee52c847681eb 0x108207ac61f01e9)) (q (w 0x6cc0d783370b0a 0x27640d1805d08ea 0xeac0f7844918d2 0x44c3896a80bb) (w 0x2a5c4a74045808a 0x20741ad83271836 0x1e603c8089124a 0x84044c4530741))) (q (q (w 0x1acc2f3417d84aa 0x41c07188608303 0x61600080be81c7 0x8dc4bf84251879) (w 0x123c58085d30d36 0x2aa4010894f0cce 0x2594381896d0b1e 0x6260f180010e22)) (q (w 0x6244c58a6900f1 0x244c381896d03c6 0x438889650e2a 0x84182839680f3) (w 0x253c0c4c255197a 0x1e4440857f158a 0x4381871112da 0x1e600089351082))))) (q (q (q (q (w 0xa6c2bb86cb149d 0xb409a812f0317 0x6862bb83d08337 0x66c0d1c30f129d) (w 0x1c444b2894301c6 0x1402281331102 0x1e447f8001126a 0x402281851286)) (q (w 0x1e6000804501ba 0x218440e83fb0201 0x309c0dd81eb03e2 0x25940028c3b1102) (w 0x1c5438889130002 0x3372071c0450002 0x166c44084b90afe 0x23c2a28c271876))) (q (q (w 0xc7c1b741018c56 0x69e3158a828337 0x402280e301b9 0x1e6000884100f2) (w 0x15dc2bd81350535 0x1352071c00501f2 0x15ec071853d08fa 0x10bc01340e38aee)) (q (w 0x424013c7210ece 0x14097813504c6 0x185c031842f1756 0x38c5d5894f0b4a) (w 0x1c444b2800502de 0x25b413183c1085e 0x24d403c89d10e06 0x40c289431082)))) (q (q (q (w 0x32d44304063808a 0x98c1e0806301c7 0x210403c89d10692 0x14f2031c001000a) (w 0x1c20bcccb502f2 0xd240bc40718906 0x66a0c2c5770af6 0x6140d7c135025e)) (q (w 0x128c002834900e6 0x98c01341c58002 0x4d400284871756 0x1cc0cd842f025e) (w 0x25940e28135025e 0x114381871112da 0x27441a482630782 0x18c251800500f2))) (q (q (w 0x2462013c0011082 0xd34038406383b6 0x14081807182f2 0x15ec01380e10252) (w 0x114381896d0aee 0x63429e40738002 0x386394883c80f3 0x40c1b682431455)) (q (w 0x40c14d819a82f3 0x25b42bb857b000a 0x49403980450e06 0x5f20e2c001004e) (w 0x2c644a7417d8d82 0x7141a3869f02fa 0x9c095853f11fe 0x15fc440871112ca)))))) (q (q (q (q (q (w 0x250c022870312da 0x9c094800100e6 0x19ac3e885d480e7 0x15920c6c18d0aca) (w 0x121c67787d3196a 0x1c425e81030a7a 0x71600281030252 0x19ac0e2869d0de1)) (q (w 0x4a4002810300e2 0x1ca4108824080e3 0x4a40928103090e 0x1c600280710d96) (w 0x1c4002826302f1 0x1c54489871112ca 0x1cc022870312da 0x40138129024a))) (q (q (w 0x5f4527894e800b 0x23fc00283470d3a 0x250c09388810256 0x244c388896500e2) (w 0x114381896d0e2a 0x16000802700e6 0x3042013c49f0bcd 0xfc40cb40718c42)) (q (w 0x38e2b880e280e7 0x132409f806119dd 0x71c1fd8103012a 0x392030c5770af6) (w 0xe84359835900da 0xdc2036c6c102e6 0xec40184095863e 0x11438780048063)))) (q (q (q (w 0x5e6130839c808b 0x3920e2cad31445 0x1b840cb41cd94e2 0x74e2dd85b7006e) (w 0x74a0edc25d1249 0x67c2dd41d38226 0x8b42dd419f8b6e 0x43c09b892483bf)) (q (w 0x4cc4124137822e 0x181c5f5889e83cf 0x17a40ff82051112 0x7be5438ba483d3) (w 0x217a0facacb1189 0xa420fcc84d0c16 0x25a20fdc9dd04fe 0x27720fec8d50c16))) (q (q (w 0x177a0ffc89b011e 0x182c41f42138d06 0x182c45e42159056 0x182c4a6421791ce) (w 0x89c15042199192 0x88617d8278843b 0x1b041d0825b0399 0x88e37085b6839b)) (q (w 0x182c13181e9115d 0x6c60d88a4283d3 0x24ea113c5b11379 0x211dc9410be6) (w 0xab41094227844e 0x2c3a109c6bd01ca 0xd7435b853713e6 0x20c44c180c48483))))) (q (q (q (q (w 0x190a121c8c1112a 0x1c3c48980010bfe 0x40c00142458e2a 0xe82001c133061e) (w 0x126c18287f506b6 0x311c65e80210d82 0x1b9c00188ef1476 0x23042f9890b043a)) (q (w 0x244430489070c16 0x1fd2001c9130002 0x69c34082130482 0xc48b86d30d7a) (w 0x242c2d2821d00aa 0x18242f988c1120e 0x242438889110c16 0x17a444a88d9048a))) (q (q (w 0x1c3c38a89130002 0x430586428007 0x69e38787151226 0x1b8c02d812b11dd) (w 0x89412185a50b72 0x17cc48489071216 0x1c4448885ff0c12 0x17a400181a71182)) (q (w 0x1c3c38a89130002 0x69e0b981cc8007 0x65c0b280a31231 0x2f520e6c56b0326) (w 0xa7c07242418cfa 0x9160e384728487 0x542123c2370b9d 0x9ac08f424b82e6)))) (q (q (q (w 0xb6c0ca80e902ca 0x3a60ec865f059e 0x2ae20ecc3b3029d 0x72c09f424f8d5e) (w 0x6a429e406580ca 0x94e11c8a008353 0x4d439482b906d5 0x94e1298349041e)) (q (w 0x1b9432e81730485 0x294153845a8487 0x11c45a180e084cf 0x12542a040e18646) (w 0x9ae2c18b8884d3 0x2812123c2470741 0x8e639482b90472 0x222136c1ed01b5))) (q (q (w 0x15dc03c408984b6 0x16f213bc57b04eb 0x1b8c2db427b85a2 0x10c461484288503) (w 0x14b404f84f2850b 0x372144c65b0ae6 0x10414242938e1e 0x11c4500827307f2)) (q (w 0x180c107832308e6 0x9ce1b486f88083 0x2740cb80e918cd 0x6a4125824f083a) (w 0xc191816f0ae2 0x2182074c1e50c06 0x207407481a993ee 0x117c42083cb00ca))))))) (q (q (q (q (q (q (w 0x227447f89351166 0x259414988d112b2 0x1c3c00188e90e22 0x39c16d819481d3) (w 0x12cc05b85910096 0x1ec24d825d00ae 0x16a445980091902 0x35c1a1405783c6)) (q (w 0x65416e807b035a 0x24640e680a31902 0x78c2c885850b06 0x2da414b40a38ae2) (w 0x1672073c6c102e6 0x1b5407380a302d6 0x8cc02b8c670d5e 0x78c2d488b3005e))) (q (q (w 0xfc41b840578ae2 0x83c49a845f00ae 0x3a444e88ff1322 0x1c3c47488d10006) (w 0x23a446881a90e22 0x31c202bc0030e1e 0x22c0a48c810936 0x1040e1881d0a66)) (q (w 0x7ac44085c112b2 0xdc41fd88610083 0x220409388411326 0x24d4107889d00ae) (w 0x23a4468800312ca 0x47a02bc70f0e22 0x65c0ca80a382c2 0x39e517822b05a6)))) (q (q (q (w 0xf2c09588ff0496 0x1694459845f1082 0x24d402b89430c2a 0x21840ee857107e2) (w 0x1c3c474800307f6 0x47e0e9819e81d3 0xfec43081dd01d2 0x1694474800307e2)) (q (w 0x24d402b89430c2a 0x107407340e98e1e 0x71c43085710496 0x4ac23988ff0376) (w 0x22cc22f88410796 0x234400189650646 0x250c30a85a50e22 0x3a4387893500ae))) (q (q (w 0x52401c85ba81cf 0x16940cf80e9810a 0x26440b5c1e30c2a 0x24d402b894301ce) (w 0x16940cf40e78e1e 0x1cc1b8419f8c2a 0x44c2dd8207006e 0x23a42b881eb033e)) (q (w 0x11aa01bc6150b4a 0x210401b886107f6 0x39c4408127086a 0x24d419180571286) (w 0x2344001829312ca 0xde387871111d2 0x22946398bf30edd 0x27fc5e6864d0c96))))) (q (q (q (q (w 0xc1918959041e 0x199c46885f711d2 0x1c3c4b28037129e 0x91a02bc2930e22) (w 0x1acc2cf824308a6 0x1ce2b886a50d56 0x20f43e88c730ac9 0x9dc29e84e51756)) (q (w 0x199c00183fb07f2 0x1394056854081cf 0x27ba056c2770a7a 0x15840168371041a) (w 0x2b44ac853d09ca 0xdc4a7805701ce 0xa4c47488d112b2 0xde388870f12ca))) (q (q (w 0x58407f802f1249 0x7ac1f881930082 0x424079895904a6 0x2184081884101f2) (w 0x185408f4041820e 0xfc402089430b4a 0xc388896511a2 0x7ac2b88993126a)) (q (w 0x41c43081031082 0x10638788e9006e 0x15e0798b070291 0x2204056c43508d5) (w 0x40c02b884081cf 0x14ac292806280af 0x15d42bf859d1102 0x21040f5805680c7)))) (q (q (q (w 0x67e08388610206 0x6a6191820f0c06 0x6a44a1816b01cd 0x24d446883230082) (w 0xc38889650526 0xdc08188411326 0x2eaa020c70f11d2 0x18c1348729107a)) (q (w 0x253c2fb819f0412 0x264c2b881eb0082 0x42407c884110c2 0xdc0798103020e) (w 0x22cc4ac89350526 0x1c444b2832311d2 0xde38788d10006 0xa94020c24f0485))) (q (q (w 0x22cc22f83cb0496 0xa4c2b883f11286 0xfec430803708fe 0x18e38788e90006) (w 0x6942f386650d1d 0x192432d845304b6 0x16942b88c670486 0x1b0404440e78d82)) (q (w 0x5ae16985bc8113 0x320412e8b6f0741 0x39436f816b032e 0x1abc36486d70112) (w 0x22cc0ee806301ce 0x1834149857107e2 0x218438889650646 0x11fc4a185a507f6)))))) (q (q (q (q (q (w 0xdc00188e911a2 0x14e2031c6c10e1e 0x28ca077c0ef0ab6 0x141c4ac80790d96) (w 0x1b24519419f8006 0x18c0cf88808353 0xc01b829307f6 0x1c3c474871112ca)) (q (w 0xc1fd827680c7 0xa60978028833f 0x18c47f8349026a 0xa4c0cf85070b82) (w 0x23a43888965006e 0x253a031c70f12b2 0x25640cf8063158a 0x1c3c149803711d2))) (q (q (w 0xa9420e804080c7 0xf2c09388810496 0x250c459845f1082 0xdc149857108fe) (w 0x222020c70f0006 0x39e0738171183a 0x1b7c0b58c81032d 0xe840b880e504ba)) (q (w 0x39c35786d70112 0x11ac21284351102 0xc8c459804103d6 0x250c2d289650c1a) (w 0x21842b886c108fe 0xc01b829300c6 0x1c3c38888e911a2 0x2594283895904ea)))) (q (q (q (w 0x1c4438780370526 0x161407781b28083 0x15b41a389190d6e 0x38e00180e30ace) (w 0xd644fe80ef07dd 0x2241a38cb481cf 0x1b9432e80e701ca 0x9c20cfc5a50006)) (q (w 0x3ac2c7814900b2 0x8dc0d985830a72 0x169435b83a101de 0x9ea02cc1e30d82) (w 0x1641ac841f0cba 0x22cc22f80e3033e 0x11fc4a185a50c1a 0x78c212816f0d82))) (q (q (w 0x210423584351102 0x25941918041048a 0xc01b829300c6 0x1c3c38888e911a2) (w 0x15842b187b680b3 0x394159883d0a7a 0x16435786d70112 0x256423584351102)) (q (w 0xc8c02085071166 0x1c444b2829300c6 0x1c3c001803711a2 0x266420c883c8083) (w 0x2b142bb847d0f6e 0x249c47f8041129e 0x2564149850700c6 0x234401b800311d2))))) (q (q (q (q (w 0x106388870f12ca 0x246202cc47f1285 0x196c2c7845317ae 0x15c445986e50486) (w 0x39436f816a80c7 0x38e2d286af0112 0x52405280751249 0x18c32e865b005e)) (q (w 0x5840b280e30dca 0x7ac0c981971166 0x4c439440638ae2 0x197407282df0572) (w 0xfb400183f10dca 0x18c44081a901de 0x1b0402c85a507da 0x3e408488b312b2))) (q (q (w 0x21040f5819301de 0xc2b883f10206 0x38e083886101e6 0x253a098c1350471) (w 0x4c447f80e304e6 0xc19189590526 0x259446880370c1a 0x10407c81090e22)) (q (w 0x2b2071c70f11d2 0x58c03140ad8646 0x7ac2b8819300b2 0x163c668805680c7) (w 0x160c2c289190cb6 0x96c065860d0646 0x21842b881eb0d82 0x210407988b3020e)))) (q (q (q (w 0xc05688810206 0x2dc183802680af 0x15c0db40278176 0x96c0658059004e) (w 0x18c20e817102e6 0x3cc25188b30d82 0x41c43081eb0ae2 0x2b444081031082)) (q (w 0x15e00188d112ca 0x38c02b8bfb11fd 0xdc38889650646 0x104001829311a2) (w 0x2a4202bc70f11d2 0xebc4e2405986a6 0x3261d280c880c7 0x2dc2098c623028d))) (q (q (w 0x7c41244147875e 0x67e1d78c3a82d7 0xd9a0d4c6190481 0x5405041ad876a) (w 0x3d61d880f48143 0xaa062c3b90189 0x2e1409d402b810e 0x5b6078816c8277)) (q (w 0xdca01ac3a50069 0xbfc01341cd85ae 0x74e078821a804f 0x17a104c5f113fd) (w 0x186c008405f8836 0x32e35280ca8023 0x90a106cb551559 0x814065421b82e2))))))))) (q (q (q (q (q (q (q (q (w 0xa9400a81788197 0x289c1bf82310236 0x561a986bb0752 0x1aac36b805501c9) (w 0x1b04068411b8436 0x21c05140d184aa 0xb5416d828d032a 0x32c63381a7059e)) (q (w 0x95406886ab0d66 0x1bda051c1dd0ae2 0x1acc33283a1084a 0x15042458921023a) (w 0x222065c2550d82 0x28c06881710d66 0x29ec14640a383ba 0x1acc1d081730666))) (q (q (w 0x207429981e501a2 0x28c43080610bc2 0x17a413188e91166 0x25644208003000a) (w 0x15d412a86c112da 0x256400285e90196 0x4ac47f87110082 0x21044b681271102)) (q (w 0xe82030c7030e1e 0x25a065c6a30d5e 0x2ec05c40978b06 0x196c04b81b70366) (w 0x93422980cb18ce 0x21842b881dd0236 0x2e645983f107f6 0x17a40928129012a)))) (q (q (q (w 0x256400285eb1286 0x49c440812b11fe 0x2594251870f0006 0x104030894f0e1e) (w 0x1c3c38888e91082 0x2ee388896480c3 0x256400280d18c02 0x30741d0411b8e1e)) (q (w 0x169402a81730172 0x17a445986c104aa 0x250c4ac8003000a 0x17d405d40b98e1e) (w 0x46c05c8171929e 0x2564020800511d2 0x26c3878061126a 0x1c3c420812b11fe))) (q (q (w 0x253c0aa896480c3 0xebc2f485ef0c02 0x169402a824a8137 0x24d404d894302e2) (w 0x18445983af033e 0x256402080050bd2 0x337425b409b8e1e 0x17a40478545030a)) (q (w 0x1844ac8041000a 0x26c47f800311d2 0x34449a40b98e1e 0x256402080050172) (w 0x2e638780dd0e1e 0x4bc25181350335 0x23fc47483490172 0x68a068c70f0136))))) (q (q (q (q (w 0x1406889350bea 0x250c388896512b2 0x23a404d88ff0172 0xb5a04dc70f0082) (w 0xec4a740b999ba 0x24d405c89650bd6 0x18447f89d108fe 0x15fc4ac8041000a)) (q (w 0x1c3c04d888112da 0x4cc4e881008173 0xc1403140d192da 0x311c0108685093e) (w 0x24d4562894f197a 0x2e44a1871101a2 0x25b42bf813311fe 0x26c44080610082))) (q (q (w 0x2342020c7030e1e 0x43c0ed406196ce 0x7840e9839d15e2 0x2b144a780f70d82) (w 0x18e1d383531166 0x384239829500cd 0xaf45e640678646 0x38403384730c9a)) (q (w 0x1ca43b686030646 0x180c1918b6b024a 0x25c0dc40678252 0x27404f818702e6) (w 0x249403b80af01ae 0x30408885330232 0x71c0e58861103a 0x22cc4ac80670376)))) (q (q (q (w 0x259447f804108be 0x220446885a90e22 0x21044b68003024e 0x3244a740678e1e) (w 0x256403380050bd6 0x1c444b2804111fe 0x19e38780bf0e1e 0x5cc07286d701cd)) (q (w 0x169404488a703c2 0x2d0c054409b86a6 0x26e30a809a813b 0x234409481250139) (w 0x23fc03384a3006a 0x27638788410082 0x12e0b98a8b0095 0x12c114865d0b79))) (q (q (w 0x253c33385f700e6 0x25c20d88b30136 0x218440e804b8512 0x2740dd81c70396) (w 0xd446881271102 0x25b402080030946 0x2104388896511fe 0x1ce38780671286)) (q (w 0x169403082250689 0x25e49a8ac5129e 0x17d40f0888f129d 0x18400283a500b6) (w 0x256404b857f1102 0x23fc1a9896d1166 0x210438889650082 0x1cc49a80671286)))))) (q (q (q (q (q (w 0x8a42de40618e1e 0x86c36b86df01ca 0x2b144a785a50112 0x70444083531166) (w 0x1840e388610ae2 0x19c4a188ff0006 0x210403989350082 0x2cc0da40978e1e)) (q (w 0x1b540b2826f0436 0x1674294852f1232 0x20742b880970aea 0x71c0e5888110c2) (w 0x152c03081bb0382 0x2104033894300e6 0x23fc02080031166 0x304c0a140618e1e))) (q (q (w 0xe9c0f18be714d2 0xc8c23840678a8a 0x25b421a807391a2 0x4dc4a74097837e) (w 0x23c2f485eb029a 0xc4ac8097000a 0x21841d3871112ca 0x19c440854516a6)) (q (w 0x1c3c02088ff00c2 0x25c01a8072812f 0x10d4251871112ca 0x19c44081bf12da) (w 0x23fc0308b5310c2 0xd6001870f0082 0x184001845f00c5 0xd449a804111fe)))) (q (q (q (w 0x5cc5e440738e1e 0x249405f89430452 0xdf41bf8af1021e 0x22040f18aa903c2) (w 0xd403985750afe 0x23fc1a98061074e 0x1c3c4b680411166 0x18638780df006b)) (q (w 0x64a039c70f0175 0x106c01780ff02d2 0x78c2a281150ae2 0xaac17c8a64805f) (w 0x35c166833f02d6 0x249405780db014e 0x2f94299810f022e 0x22e0f185450116))) (q (q (w 0x22e0458bed1039 0x10bc020802f10c2 0x2204191868900c2 0xc039845f0266) (w 0x1c3c468803512da 0x253c09b82c4812f 0x141dc85e90bd6 0x25640398689012e)) (q (w 0x25e030870f0082 0x2204191842f0115 0x117c46889650266 0x4cc440802f10c2) (w 0x25c4a180c50e22 0xd402088b300c2 0x106387896d0006 0x4bc14d86cb135d))))) (q (q (q (q (w 0x24d42838959026a 0x25b401a804100e6 0x25640d0870f0006 0x24d40398507006a) (w 0x1c0c387896d0082 0x250c049894e806b 0x6ca020c6010bea 0x29d437b406182ca)) (q (w 0x215408388dc80e7 0x238408388588117 0x250c23f8036812f 0x714633409d8e1e) (w 0x106c2b88009032e 0x49c42040098e22 0x240ee81eb1102 0x274387803501e6))) (q (q (w 0x27e21789568013 0x18a053c1e30241 0x23fc05388810afe 0x218404e80f3013e) (w 0x117c01a80090016 0x1c3c468832312da 0x1bc47f40638006 0x2c031899080df)) (q (w 0x259438180350012 0x23fa053c70f0e22 0xc8c033809f813e 0x1ba054c93500cf) (w 0x24d405488810266 0x2c04e80f300c6 0x25b401a800910c2 0x259438a89130e06)))) (q (q (q (w 0x29c38788d10e22 0x18e10585d28013 0x2aa4037c5751589 0xdfc12581e1129e) (w 0x22cc1d383531452 0x2b44b2409d813e 0xc07182930e22 0x18a04fc70f11a2)) (q (w 0x2fec24788d10c1a 0x15c04f894f0cce 0x1c0c4b6803701c6 0x234438a89130646) (w 0x42407c871112ca 0x1c3c01a88e90206 0x29432d8c66806f 0x5cc12c804b0196))) (q (q (w 0x12e0ee841b1166 0x12c02bc12b11fd 0x5840b1892501ca 0x22cc0ee8193032e) (w 0x253a025c41b0ae2 0x5cc04481b700de 0x2dc02b88b306a6 0x5840b1892501ca)) (q (w 0x7740258193126a 0x8a411681271102 0x2c2b8841b1656 0x22cc01a80f31082) (w 0x1c54381896d0012 0x1c3c388896511a2 0x2c346324009806e 0x220401789350c1a))))))) (q (q (q (q (q (q (w 0x245a988ff0266 0xc8c01b836102de 0x1c444b287151226 0xbe387803511a2) (w 0x12e46880671225 0x78c025809d1269 0xc8c381896d01e6 0x259446887151226)) (q (w 0x218400480370e22 0x2601a870f005e 0x220421a81bf08e1 0x25b401788610012) (w 0x1c5448983230e06 0x1c3c388896511a2 0x20fc4eb8a248013 0x4ea017c0f311fa))) (q (q (w 0x12449a403783c2 0x24083886101e6 0x1c3c01a81031082 0x18e6418a048097) (w 0x19e14182df026a 0x250c4a785a500aa 0x1c444b286010bea 0x98c07981331102)) (q (w 0x142f480031166 0x7ac08480f912b2 0x274408388610ae2 0xd408188410012) (w 0x1c3c06e804b0e1e 0x84342849e8097 0x1c0c4508c47197a 0x253c300894311fe)))) (q (q (q (w 0x1be49a89650bea 0x98c09980671101 0x15c408480f91166 0x17d44a785a500aa) (w 0x24d44b286011286 0x7dc388806f0bd2 0x41c43081eb0096 0x256400281031082)) (q (w 0xc01a80f30012 0x1c3c06e870f11d2 0xe9402b88408097 0x1c3c0048263132e) (w 0x77402f40578096 0x23fc09987111102 0xd4079857113ae 0x15c025870f0012))) (q (q (w 0x104162893480bf 0x17c005871112ca 0x3cc002804b00ae 0x1c3c4ac8009006a) (w 0x17cc2fd88ce800b 0x21fc305886a8013 0x2b2c5de81f48017 0x1060f48888806b)) (q (w 0x49c10c809b0015 0x7bc10a8009006a 0x1b141e583c90e22 0x4020800308be) (w 0x28741b8404b800a 0x42f4810707f6 0x7ac2f4811e80af 0x85c2d2805703f2))))) (q (q (q (q (w 0x864001804b074e 0x438881ef0012 0x16942f48281000a 0x1c440f780090432) (w 0x23f202fc0050002 0x7f2033c8bf0c16 0x1400087110e06 0x65c3c980a480df)) (q (w 0x78c08a841b0ae2 0x206c5528bec8113 0x5ac2c2826a8137 0x2fe204dc60b0136) (w 0x2fbc15b409d8a4a 0x233c04e80190b06 0x2240fc82230136 0x2c00cc1e30a8a))) (q (q (w 0x19c037842f0266 0x17c1e381df114e 0x86425185a513e6 0x1c440f78009006a) (w 0x42f486c50096 0x12e002800308be 0x17a413c830502a1 0x1cc2a0405f8002)) (q (w 0x86a039c4350afe 0x10432e86df00be 0x15c0fc85710096 0x1b04039800b042e) (w 0x7bc2d2870303fa 0xc2f480090432 0x16dc00280010e22 0x2410c85a50bd2)))) (q (q (q (w 0x14388800103de 0x77407985528113 0x4ac005819b042a 0xd240998135025e) (w 0x15c0fc808900ce 0x16a40258003042e 0x8642d280350946 0x438881ef0012)) (q (w 0x113c0734089800a 0x784072800b0dae 0x104360805f00e6 0x169404488a70096) (w 0x1c440f780090432 0xc03780010bd2 0x6410a4041800a 0x10bc099800b0256))) (q (q (w 0x77c037804100ce 0x16944f98089114e 0x2401a82190946 0x17a4001871103de) (w 0xa1a004c0050002 0x79c417400b83ba 0xd616f80628033 0x7fa020c5c30a81)) (q (w 0x19e2f4889f0c0a 0xe9401785ff0605 0x1be574823a805f 0x1c44000870315c1) (w 0x15dc5184089800a 0x118c04fc18d0137 0x6c40cd83f907f6 0x25040948125012a)))))) (q (q (q (q (q (w 0x457284a3127a 0x1592053c53d09ca 0xe843e984250136 0xdc41fd834719de) (w 0x29c2d884871456 0x1bc12a86c10112 0x274c29e84e50012 0x1400187110002)) (q (w 0x2240648ade8113 0x4388806f0012 0x4ac5714089800a 0x1c444e980890137) (w 0xba044c0050002 0x2b7c07e80f3070e 0x22404d89d30206 0x4388800913a6))) (q (q (w 0x166c25d402f800a 0x8d401c854503ee 0x17a460882910592 0x1bc12a8ae5011e) (w 0x401783af0e22 0x240648009000a 0x14000871100de 0x128c11381ae8073)) (q (w 0x2b8c5728adf0692 0x1400087110072 0x21dc2ff887e8113 0x26e57281331876) (w 0xe457180890772 0x143888001005e 0xd6410940398012 0x9540ea8c390d66)))) (q (q (q (w 0x19c164803b0113 0x9541d7828f0522 0x2b94047806f0bd2 0x17fc44f40678002) (w 0x5dc06740a7915e 0x19c57180a98266 0x2b940048adf020e 0xbc00280010e22)) (q (w 0x2b8a033c03901e6 0xbec6508c390136 0x9441478291039e 0x19c1dc80370556) (w 0x23c01c80f3014e 0x17a4572806f005e 0x1c4400480050002 0xde1828020805f))) (q (q (w 0xe647385f311c1 0x17c010803f0111 0x1542e080010bd2 0x1400085e90b4a) (w 0x241d7802f0e22 0x1c0c01b83a08043 0xa84103836f068e 0x9543608cbd0e22)) (q (w 0x209201bc02f0012 0x211441a80a300e6 0x40c30488290e06 0x17a401b815b05ca) (w 0x1b042d287110002 0xc01085410aea 0xbc0048c470916 0xcec0be4037800a))))) (q (q (q (q (w 0x21b410e849b0dce 0x182409388dd119a 0x8401b88e7105a 0x240028001188e) (w 0x28c2010c02f0e22 0x25a40e3846304ee 0x1c0c0cd81b1012a 0xbc2d48129024a)) (q (w 0x2554001853d09ca 0x15fc0ab40378e22 0x1c0c2a082c51736 0x21fc292848b0942) (w 0x23c0cf84bb096e 0xdc41f83af0a8a 0x314400485e91266 0x438880210072))) (q (q (w 0xfe404f4037800a 0x2544a981c708c6 0x494381819b0362 0x314401785a90252) (w 0xc29e84e50e22 0x1400085f31292 0x309c0f58b9a807f 0x12dc29284a1058a)) (q (w 0xebc2a2808f0976 0x17cc496803f1072 0x314400485e9006e 0x438880210072) (w 0x7ac0c14037800a 0x17cc49680971072 0x3cc0818107020a 0x846288039006e)))) (q (q (q (w 0x2413180050002 0x1ecc24b40218e22 0x15045188047107a 0x240c0c684c30aee) (w 0xdc41b783f90e06 0x13941508609040e 0xc3c29e88fd11f2 0x170438880090002)) (q (w 0xbc2d2802100ae 0x25a201bc0050006 0xaac16f821300c6 0x4d42b881eb0506) (w 0x23f442f815b10fe 0x1c4413188af15b2 0x17a400480550b82 0x169401080570002))) (q (q (w 0x3cc0028003005e 0xfe01b810901f2 0x15c4031800b0031 0xb944148845026a) (w 0xc01082630356 0x242d280550b82 0x1400085e9005e 0x42407c810301e6)) (q (w 0x234428400b806e 0x5dc01a82828033 0x171c43a889b1272 0x4d405481330116) (w 0x1704131800b0032 0x15c2f4800900aa 0xc01785a50042 0xdc08480f901e6)))))))) (q (q (q (q (w 0x14000803f0c12 0x78c050400b8e06 0x14cc419886d003a 0x12ec24d84990266) (w 0x16dc2a2808f039a 0x42f4812b105a 0x23744f9821d0b4a 0x2c47388d70c12)) (q (w 0x42f485a500aa 0x8401787110012 0xd240d7400b800a 0x56c02489328033) (w 0x20e201ac0f310be 0xd201bc92d0152 0x3cc08180370be6 0x25c41a48cb50032))) (q (q (w 0x40058c510072 0xbc2d487110012 0xe00280030042 0x16c11286e30b7d) (w 0xc01780090bd2 0x20fa005c0050002 0x24499812b018a 0x66001802f0e22)) (q (w 0xc01780930011 0x4ac06288388043 0x81400c85f3125a 0x17a400589710b76) (w 0x240178003044a 0x1c44000802118a2 0x80c18d4003800a 0x6da002c6c10496)))) (q (q (q (w 0x179a004c585016a 0x3182005c50b0a12 0x11b200cc2550d82 0xfec60e81c71676) (w 0x11ec23b89208043 0xd61d781d0805f 0x30a01bc3c50259 0x1aec63f4039876a)) (q (w 0x1060208c72807f 0x23aa010c0fb0041 0x236c4cc4047877a 0xf144698099008e) (w 0x11c2178022808f 0x16145ee859c8047 0xecc0118900808f 0x12630985ba8047))) (q (w 0xa3c0a38083005d 0xbe01a83af04aa 0x22da018c0f50061 0x17a400040358006) (w 0x177c3838a5a80ab 0x15e35c861314a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,253),(2,1040432681274671263),(3,1121531560635859113),(4,932349587209052305),(5,5152341178370925285346085134778534),(7,98966516727957),(8,72846303928364554415055010),(9,138553096519884),(10,5050889512643045728553145803702424),(12,70126220951334025176621190),(14,119860593524883),(15,1121497472822354068),(16,74355690162263947768733721),(17,9298280511172125073473),(19,74357461319985226751139983),(20,314468810276193489441056505862),(21,76171182104311845520310405),(22,8523669583),(23,70126220757662197494333593),(24,1121523313090568354),(26,163),(27,1121523315305160857),(28,7121289988699581685929),(29,76775645023126360369324201),(31,136905774383158),(32,572014883949494363),(33,138550545940501),(34,11342266472),(35,8117540283763920208031),(36,1121523316178043044),(37,16980058280),(40,869299743725289634),(42,1908857),(43,75264487748623469882228902),(44,1031424932129742981),(46,7121267464103301210269),(48,8191340761509778415773),(50,292756517445337105),(52,69822882502625414171869316),(54,596757225156310956348273868959),(55,1080990369707925609),(56,69822882502625414171885704),(60,477431043759243284),(63,8523251547150365376681),(73,127008962420905),(76,16913473648),(78,8117540283764658405535),(80,986376289995874448),(85,132504641413273),(88,1974336),(99,74355911604322505353085085),(100,127005875413161),(102,8523301086745326813319),(103,905316444572688532),(106,6494006103054195196039),(114,102266259734690),(115,75566387139594359240351927),(116,574473397570490594421332189317),(118,42208100642526010571310295726876237979),(119,1728667),(120,101167217795220),(127,905311496300560519),(133,138553096544457),(142,1071984270166769830),(145,1031423831812808851),(152,1085493418036633764),(158,121509860581523),(160,905324690909896839),(163,8560113501852780404871),(169,132506520494249),(172,8560325196876272959622),(174,27448352793),(175,1135044007711547416),(179,38387305910392953174638598),(182,9076626847213997514900),(185,860288145685758111),(186,4685950432912475308038),(187,88520953937948),(189,609126650177158998776142250116),(190,628946084029577244384978870431),(191,9298240004618901536972),(192,9076870067983295602854),(196,76775645023141753532113065),(197,314470926044064360372459683846),(199,56826191963905616159858828),(205,30225802060230612926742534),(206,9297920209457838096438),(207,905324141758111897),(210,918843738142531741),(212,9076883578784056991945),(214,69218419633349396719222920),(222,98967322140813),(233,76775866208405513500532884),(234,1148522920622260386),(236,9187451426842921345160),(239,1044961022799421573),(240,1139514621721690274),(253,70124818818631641123307656),(260,3800484171886811750438),(262,15053115172981817532478),(264,454899300049461268),(270,127008962322565),(272,8560329707621518287023),(279,810742502202318980),(280,75264044833085625088704680),(286,16912924697),(290,292766964349378585),(303,609136625549358428175966994566),(304,1035923583082487942),(306,9408668240540568223906),(307,5152237176899039540323917461823620),(310,7674638254518985408648),(316,8781695141208258961583),(318,454896551270432809),(319,869296994543542434),(337,1085493417768173721),(340,66497856775239681491280019),(344,16912678967),(382,1107986675685302447),(395,619027450555899340452879679642),(455,69823915520285844989608071),(459,104465954168998),(463,1107989974287311029),(492,1974398),(498,9298023808193998979227),(502,1108009767241474203),(514,1031430430090764457),(571,896305396087570564),(591,113263121064070),(592,126457663250566),(616,932334193106534532),(643,69826572312649),(645,1144046262788169902),(668,14631461010),(676,1121522214787014809),(709,262474420123940274566078980100),(835,1144046262788145326),(851,1135032463845695593),(911,1148555905367113890),(916,222652312633348),(918,224851335888900),(919,945855437886095507),(1019,138548264091780),(1043,1085494517279432839),(1054,14905541226988472623148),(1075,1139543212447015138),(1097,1085493417767805061),(1107,9335097462319832539309),(1108,571992890025443359),(1133,1134992872366907445),(1167,8560329705973257527462),(1171,32989040254996),(1219,2039872),(1221,972878685253345416),(1234,1121531562515046584),(1243,8191070527389791625358),(1247,846777897163399315),(1257,8855464059666629992472),(1263,8523301086745796616327),(1280,4169419059958408093734),(1288,846777897297813668),(1292,8449437548707872874653),(1299,1121499673590669445),(1300,828761849185280148),(1301,29140413874201),(1304,69825297104947),(1310,136904701452472),(1311,8191075032088595030158),(1313,3689691127897217089540),(1315,623979815286658158755778363540),(1321,1121523316177813670),(1325,1144046262788087982),(1328,7969822193993922060423),(1331,139654889455711),(1332,972878685320454277),(1333,1121523316177961144),(1343,9076843046387410083975),(1348,1040432681274720391),(1351,9298023808193663434908),(1355,4685981958109867147281),(1357,1040435979876753589),(1361,571992890360979485),(1364,8191183131675536392351),(1373,85772108734599),(1376,1085495068914893005),(1378,6912983113),(1383,16912924830),(1384,16913301704),(1393,8855464076159304409142),(1395,1135039062794510441),(1411,617050326775963684),(1421,9408979012556504359090),(1457,3837283095438648746009),(1459,328785314934104084),(1485,98966516703367),(1486,67102983767833649421090950),(1491,65288783476248604302254213),(1492,7969822189595405721735),(1501,8892375604550803300525),(1503,136905037242597),(1505,9187519006128649724039),(1519,32988906012701),(1520,8560320698772794704004),(1522,7969898750789071044753),(1524,292768063391268881),(1558,1148518522240155807),(1560,1031424932129874068),(1562,1144046262788145329),(1565,905324691513925785),(1594,999886538786611342),(1602,1135008822264774680),(1621,8523472969),(1631,113263121064073),(1637,463904850171043881),(1649,7969822201690503454867),(1662,1121515618052923526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x178c2ee83010d0d 0x17e30e825e80b7 0x5fa031c0030fed 0x1ae402f40678c4e) (w 0x187424c84b080bf 0x7ec1ac807e80e7 0x65a03fc3ab04aa 0x122041c19107ca)) (q (w 0x236c23540498b4a 0x1b9c0cc8a668113 0x218c083853c8117 0x209c0d487f7027a) (w 0x25442d288930d82 0x430385fb128a 0x220c0f1859d0abe 0x151446985750116))) (q (q (w 0x122c151408b8a62 0x430389450a82 0x2fa2045c8d30116 0xc475408d8386) (w 0x25e0898148812b 0x22a200fc10d003d 0x3b204dc3230382 0xc14343409f81de)) (q (w 0x29e0af88d28147 0x27604e85830025 0x2a62d282290b75 0xe540ea80a30bbd) (w 0xd4c36080e706fe 0x9e418283a0815b 0x2b2057c6c104b6 0x14441f1801d1582)))) (q (q (q (w 0x1694360891f0742 0x1ab4153801b06a6 0xdfa00ec53701d6 0x2b61a983e3072a) (w 0x39c54d83750b75 0x177a059c6ad0b4a 0x3ac05980ad003a 0x16ea00ec5a50d82)) (q (w 0xfa43978a9b06f2 0x1b0400e86b707da 0x39200ec3530b4a 0x7400d825b0152) (w 0x16e432c80a2815b 0x1adc07283790dfa 0x3ac05783a1073a 0x144400e801b06a6))) (q (q (w 0x169405685df123e 0xb641c140a38d82 0x392056c2290b72 0x7405180ad015e) (w 0x6e1a985a50036 0x178c02d825d09a1 0x169436081df02f6 0x12a00ec01b06a6)) (q (w 0x219c00e404b874a 0x762d280350096 0x80412e81df08ed 0x169436085df0bba) (w 0x78418b404b8036 0x1b4c34181d501de 0x1694453801d1636 0x5fa00ec04b06a6))))) (q (q (q (q (w 0x1c7c35b8539099e 0x6c1a985a50d82 0x28e025867b003a 0x247c52d86970b6d) (w 0x1fdc02585a504ba 0x2a4051801d0036 0xd4c05785a503be 0x14bc136401b806a)) (q (w 0x5942c18c74803b 0x15602a801a8097 0xd4c514826503a5 0x184c02a896a8147) (w 0x13ca00dc0030036 0x103c01c4055837a 0x260f280088073 0x28a02bc5a500ad))) (q (q (w 0x17e44a840a381e2 0xc42140a9926e 0x2ce10e8062815b 0x2d64a885ed1289) (w 0x48c112814700c5 0x334059405980b2 0x23c1df814e8167 0x259a05cc1f30a8a)) (q (w 0x2e405dc8d30c16 0x2ea05cc0010006 0x12d205fc0010006 0x42f4870d0a16) (w 0x474195806300fa 0x1bc24d825713be 0x17a4031807d035a 0x1f61da80350002)))) (q (q (q (w 0x306000800315cd 0x30e4b385f312a1 0x9fc072828b04a2 0x30411284050072) (w 0x17a4001807d06ae 0xe61da80350002 0xe404381ad0181 0xec5714039806a)) (q (w 0x1c344e9806f0256 0x21e42f9887e8077 0xd4386818900ba 0xec09581271202) (w 0x2e401c800f0006 0x2e400188430002 0xe6001823c801f 0x3c1d5803b815a))) (q (q (w 0x2e401d400f8172 0xc061800080bb 0xeac01a806880fb 0x142034c05d00fa) (w 0x1bc038807f043e 0xeac03480870056 0x42f4800300ba 0xc05d800f006a)) (q (w 0xb440cb400f8002 0x2fa015c1bd0106 0x126c0614051819e 0x4340898063096e) (w 0xc00085e900a2 0x14605f808f0a8a 0x48c0ef838f00c5 0xc47583b9044a)))))) (q (q (q (q (q (w 0x2fc04780010bd2 0xba02ec07d0b4a 0x249c1b88901040e 0x245443188db020e) (w 0x42f4805d005f 0x2fc001800f006a 0x4573807d00a2 0x48c05940518006)) (q (w 0xbc47583b9044a 0x1440f58ae70186 0x3c01a80010bd2 0xea007c0bf0006) (w 0xc57380c30036 0x30b40be402f8002 0x4a4092819b068e 0x49c01d888304aa))) (q (q (w 0x16a401788eb0086 0x44218ae70186 0x2fc00780030946 0xbe0f18ace801f) (w 0xc42180ab001d 0xee1ec800e806b 0x220a01cc0390069 0x17a4093815300da)) (q (w 0xc45b82550002 0x3c01a803900a3 0x195c02a813080bb 0x1a638d800e80ab) (w 0x169400085e90b6d 0x49c002888280df 0x1b1404588430796 0x1c6c00188eb001e)))) (q (q (q (w 0x1bc32c801b00ba 0x2742ce4005801e 0x126409e805500df 0x5dc15188630fee) (w 0x41c2a28893104e 0x220c47585310086 0x15140f1806e80e3 0x157c02a812b1086)) (q (w 0x4cc44180710a7a 0x3c29880031202 0x29202ac00500ba 0x5840c7819309de) (w 0x724235886307e2 0x2454217832108e2 0x52c5f283b7103e 0x1be087854503c6))) (q (q (w 0x1bc038c1331105 0x3c00188270fee 0xc46989010562 0x77c5dd800500ba) (w 0x15400085e90b4a 0x290a002c03b001e 0x49409484e5004a 0x3f40e3853d027e)) (q (w 0x6740f58862804b 0x23ac44189151546 0x128c02c819f0e36 0x15dc0204055870e) (w 0x3cc61880428083 0x164016807880b3 0x210c05880250082 0x17a4384896f00aa))))) (q (q (q (q (w 0x25742d4800f0946 0x144a885fb11a6 0x234a012c0030002 0x144a885fb0072) (w 0x1600180250002 0x1400180b50001 0x251430388d2804b 0x40018035005b)) (q (w 0xc0164035800a 0x23aa016c0050002 0x1b0400180210192 0x153c518402184aa) (w 0xacc2b28a2b107a 0x1b439487d311d6 0x494094815d0192 0x14f424385b10906))) (q (q (w 0x49c441895d116e 0x4ac480802104aa 0x8600180010bd2 0x240401080c90085) (w 0x3c00189150256 0x1a401a8139004a 0x140018945005a 0x18244b340058076)) (q (w 0xc384800f926e 0x3a010c0050002 0x3212007c0010006 0x2404001801100a2) (w 0x3e00b800f0006 0x4665583490051 0x1449b895d007a 0x1400785c10006)))) (q (q (q (w 0x23ac010800312de 0x234a007c0030126 0x3c00bc9370c1e 0x1a9c0008003000a) (w 0x3e00280010006 0x1400186a70001 0x240409a8010804b 0x257400785a50032)) (q (w 0x23ac49b85c112de 0x8401280170126 0xc00085e9000a 0x400180050152) (w 0x161528a8e8003 0x2542007c1d700c1 0x8fc50040118bce 0x18744a288d312a2))) (q (q (w 0x2f7a00bc6270c5e 0x7ac48a886311b6 0x11200cc34903e6 0x24dc4a880218bea) (w 0x1c5c61d803712ce 0x96469895d0a8e 0x254404c8021126d 0x240435d8031000e)) (q (w 0x257401288430256 0x2b12010c8d3116e 0x2544383893714ce 0x2b3c35d8031000e) (w 0x1e46988b70042 0xec4480812b014d 0x1502003c8d3000e 0x1c1c4b7842f041a))))))) (q (q (q (q (q (q (w 0x160c2c2801309ba 0x4d4097872d00e2 0x1c2010c4810aea 0x18a012c59d03c6) (w 0x4cc4418ba919c6 0x2b42014c1f1174e 0x128c54b895114d6 0x151c00380990642)) (q (w 0xb4014881e805b 0x151c1de870712de 0x97c289849e8053 0x184c04f8a7f136e) (w 0x2542018c6b90b4a 0x218c01880359996 0x98c07981070292 0x23ac37384a3070e))) (q (q (w 0x5fc27680248063 0x184c29e855f177e 0x5d44a885a50e2e 0x4d44ae812f0062) (w 0x844a281e3000e 0xa40998883085e 0x8623f812b1086 0x8601085470561)) (q (w 0x2452012c1eb11b5 0xecc1e189010042 0xc606980bc8053 0x199402681811511) (w 0x1aec4a88cbf0fee 0x53c00f8a690dee 0x24dc0148acf158a 0x166c383896f0a8e)))) (q (q (q (w 0xde53487f6803f 0x14cc01cc08d103d 0x6644c38007003e 0x7e383896f0afe) (w 0x22400f85290071 0x1c4c380990646 0xecc0a08036803f 0x2dc13340378a8e)) (q (w 0x3c1f889b7032a 0x3cc5cd892702ca 0x2841b087f701fe 0x594011400f9202) (w 0x3c0068a69173a 0x14ac29980a1006e 0x1c6438385470216 0x166c2c88595130e))) (q (q (w 0x2440698a3e801f 0x1acc00840398fee 0x13440f839d152e 0x2aa4285803900ea) (w 0x29a44808cbf0d76 0xa4010814f0296 0x151c131800f126e 0xc8c383896f0e2e)) (q (w 0x164400389870132 0x1acc005400f8b36 0x1344554804d1512 0x52c5348901147e) (w 0x844a8803f029e 0x207c49b8a970052 0x3c28685290a4a 0x151c45b801f1106))))) (q (q (q (q (w 0xc8c383896f0e2e 0x164400389870132 0x2984018400b8b36 0x2aa41cb81b7008e) (w 0x240444183b303b2 0x151c212842f086a 0x1654383896f130e 0x207a007c59b0b22)) (q (w 0x1ec03a8937005a 0x52c534810f0fee 0x1c1c4b78547029e 0x4604a83bd130e) (w 0x2e2cd800f0016 0x1fda007c085012d 0x52425c810d0936 0xaa4441401f801e))) (q (q (w 0x1ec3fb813d0266 0xfc446d800f003e 0x151c4a2807304fa 0x641a4800b000e) (w 0x25bc0108937002e 0x3e04c89870e0e 0x1264024813d0055 0x1ec0a287f700be)) (q (w 0x169401180e9003e 0x98c35c800f134a 0x2c38c8547000e 0x5c00c838706c2) (w 0x1c1c4b78021126e 0x10bc01a8099130e 0x1c1c4b78987000e 0x9f401280368017)))) (q (q (q (w 0x261c1ce834706b6 0x25141d986bb000e 0x8dc500400f8a92 0x15244a28007001e) (w 0x1fda007c099130e 0xd6c0f18a6914c2 0x10d41cd83971106 0x2f0c5684017884a)) (q (w 0x13c40f8a9712a2 0xecc0a7893700ea 0x1fdc08680888033 0xc8c0a58a690032) (w 0x7ac04440198766 0xecc00780170032 0x151c00589010d76 0x264191870712de))) (q (q (w 0x220a005c007130e 0x29844c581bb1152 0x43c08b87f7009a 0x1aec1a980a3073a) (w 0x1c1c4b787190a8e 0x1c4c380990646 0xbc0058095077a 0xac4005c00b0022)) (q (w 0x5cc50c8aba801f 0xe74441826102da 0x22dc093839f05fa 0x2b4400d83531086) (w 0x1aec13180950752 0x2c003800f1202 0x26428c818a8023 0x17f4383896f16c6)))))) (q (q (q (q (q (w 0x2c421895d091e 0x25440928129000e 0x4a00bc00b1086 0x177c0258c35003a) (w 0x33f465f825d00a6 0x3c48086bb00b6 0x5c38385a50c26 0x5fa009c717126e)) (q (w 0x220c00984cb0e2e 0x71c0e0881f10c6 0x184c00588430396 0x4fc49b80170b4a) (w 0x1c49b806b130e 0x4400588430206 0x236c122401195a2 0x97402b401390c6))) (q (q (w 0x4fa00bc613015e 0x1ac43181c701fa 0x6e1d480a28033 0x7e35d80f30086) (w 0x210c49b8b67000d 0x24044c3845f003e 0x59a010c00b001e 0x141c56281250252)) (q (w 0x32fc00e81a48047 0x294c0048221004e 0x29ac1c9839100ae 0x25bc01189510c26) (w 0x1aec4ae86b30e0e 0x72c40f8689126e 0x4456889870042 0x2c421800f1202)))) (q (q (q (w 0x2424f805a803b 0x2bc00b8057072a 0x1aec30985a514d6 0x2401189508013) (w 0x1a2449b895d12de 0x261c01081cb103e 0x3c480801115a2 0x1c1c00e800b1086)) (q (w 0x220c0e08b668013 0x1c00f80190012 0x3c480898708be 0x2640058843126e) (w 0x83c58384ba8013 0x822008c3230c06 0x121c4ae82110b16 0x14cc008861d12a2))) (q (q (w 0x242a18065103e 0x2c42180990646 0x2c4218a2b000e 0x464c38007041e) (w 0x12c401980490941 0x150c265852b0976 0x207a00bc00d0c4e 0x564040801980ca)) (q (w 0x3400b80670b4a 0x1c04c89870d12 0x251400485430c4e 0x3600588430022) (w 0x199c2fb83230d1d 0x144c03b84a0802f 0x7b406c84bb0962 0xb24032881f0a66))))) (q (q (q (q (w 0x19242df81bd045e 0x98c2d28951002e 0x261c1b08099000e 0x150c313870712de) (w 0x251400588430012 0x345f0800d0022 0x189c1b0800704c6 0x4c0048011128a)) (q (w 0x210c00389870646 0x982006c0990016 0xe6c523839d1576 0xea435d8015000a) (w 0x28f438c826306a6 0x25435d83a9134a 0x24006800b000e 0x31a002c00f1202))) (q (q (w 0x240435d83a9116e 0x3404a8005001e 0xe7406a80188023 0x26fc3fb82d30592) (w 0x445138a110462 0x26c441800503ba 0xd4c4c3896f134a 0x3404a87070752)) (q (w 0x2c421800704c6 0x2400789010d76 0x2c02140058132 0x1c6400d4007800a) (w 0x3c48086bb000e 0x25aa002c00501e6 0x180050002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u98 := (R u34 Z1712 34)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3895,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1524 u62 62),Z2659⟩,⟨⟨Z180,Z3978,Z180,Z180⟩,Z1023,(R u42 (R u34 Z1727 34) 42),Z2849⟩,⟨⟨(R u42 Z474 42),(R Z4063 u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R u128 Z3292 128)⟩,⟨(R Z692 u142 142),(R Z1338 u122 122),(R Z2406 u48 48),Z3553⟩⟩,⟨⟨⟨Z35,Z3917,Z35,Z35⟩,Z922,Z1548,Z2683⟩,⟨⟨Z290,Z4003,Z290,Z290⟩,(R u21 Z1057 21),(R Z1817 u107 107),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z510 u106 106),Z4094,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1199,(R Z2033 u48 48),Z3319⟩,⟨(R u11 Z731 11),(R Z1393 u75 75),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,Z946,Z1575,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4019,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1876 37),(R u121 Z3040 121)⟩,⟨⟨Z602,Z4144,Z602,Z602⟩,Z1232,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3390⟩,⟨Z783,Z1438,Z2594,Z3670⟩⟩,⟨⟨⟨Z152,Z3958,Z152,Z152⟩,Z985,Z1608,Z2802⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4043,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u128 Z3198 128)⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1288,(R u42 Z2336 42),Z3495⟩,⟨Z809,(R Z1470 u157 157),Z2643,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3900,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,Z1532,Z2664⟩,⟨⟨Z184,Z3982,Z184,Z184⟩,Z1036,(R u34 (R Z1735 u33 33) 34),Z2859⟩,⟨⟨(R u42 Z479 42),Z4071,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1180,(R u101 Z1985 101),(R u128 (R u112 Z3298 112) 128)⟩,⟨Z703,(R u11 Z1353 11),(R u112 Z2462 112),Z3560⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,Z1556,Z2688⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,(R u85 Z1064 85),(R u34 Z1831 34),(R u121 Z2938 121)⟩,⟨⟨(R u43 (R u11 Z521 11) 43),Z4102,(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,Z1206,(R u112 Z2046 112),Z3325⟩,⟨(R u11 Z741 11),Z1424,Z2541,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,Z1585,Z2753⟩,⟨⟨Z370,Z4027,Z370,Z370⟩,(R u85 Z1103 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3105⟩,⟨⟨(R Z613 u75 75),Z4148,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u57 Z1239 57),Z2269,Z3422⟩,⟨Z791,Z1445,Z2610,Z3742⟩⟩,⟨⟨⟨Z160,Z3962,Z160,Z160⟩,Z995,(R (R Z1627 u28 28) u160 160),Z2813⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),(R u37 (R u34 Z1912 34) 37),Z3225⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,Z1305,(R u112 Z2359 112),Z3501⟩,⟨Z814,(R u85 Z1488 85),Z2647,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,Z1538,Z2674⟩,⟨⟨Z190,Z3986,Z190,Z190⟩,Z1040,(R u43 Z1774 43),(R Z2882 u184 184)⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,Z1189,(R u101 Z1996 101),(R u128 (R u112 Z3304 112) 128)⟩,⟨Z719,Z1368,(R u128 (R u112 Z2469 112) 128),Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3925,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,Z1561,Z2695⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,(R u85 (R Z1075 u69 69) 85),(R Z1865 u98 98),(R u121 Z2942 121)⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z4109,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,Z1219,(R u112 Z2054 112),Z3351⟩,⟨(R Z772 u75 75),Z1429,(R u34 Z2557 34),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,Z1592,(R Z2777 u62 62)⟩,⟨⟨(R Z379 u136 136),Z4031,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1107 85),(R u101 Z1894 101),(R Z3129 u62 62)⟩,⟨⟨Z617,(R Z4152 u62 62),Z617,Z617⟩,Z1256,(R u37 Z2284 37),Z3428⟩,⟨(R Z801 u48 48),(R u21 Z1452 21),(R (R Z2618 u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,(R (R Z1014 u28 28) u148 148),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2824⟩,⟨⟨(R Z455 u75 75),Z4052,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z672,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2371 112),Z3517⟩,⟨(R u112 Z821 112),Z1500,Z2651,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,Z1544,Z2679⟩,⟨⟨(R Z272 u5 5),Z3993,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1048 21),Z1797,(R u128 Z2903 128)⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,Z1194,Z2017,(R u128 (R u112 Z3309 112) 128)⟩,⟨Z724,Z1389,(R u128 (R u112 Z2478 112) 128),Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,Z941,Z1569,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z344,Z4015,Z344,Z344⟩,(R u21 Z1079 21),Z1869,(R u121 Z3027 121)⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,Z1227,(R (R Z2112 u106 106) u107 107),Z3375⟩,⟨(R Z776 u75 75),Z1434,(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z979,Z1599,Z2792⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,(R u85 Z1111 85),(R u101 Z1901 101),(R u121 Z3144 121)⟩,⟨⟨(R Z639 u5 5),Z4156,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u121 Z1274 121),(R (R Z2299 u41 41) u173 173),Z3470⟩,⟨Z805,(R u21 Z1461 21),Z2627,Z3757⟩⟩,⟨⟨⟨Z175,Z3974,Z175,Z175⟩,Z1019,(R u101 (R u65 Z1703 65) 101),Z2832⟩,⟨⟨(R u42 Z469 42),Z4059,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z683,Z1328,(R u43 Z2395 43),Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1511,Z2655,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3896,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z873 65) 85),(R Z1525 u62 62),Z2660⟩,⟨⟨Z181,(R Z3979 u62 62),Z181,Z181⟩,Z1024,(R u42 (R u34 Z1729 34) 42),Z2850⟩,⟨⟨(R u42 Z475 42),Z4064,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u128 (R u112 Z3293 112) 128)⟩,⟨(R Z695 u142 142),(R Z1339 u122 122),(R u112 Z2412 112),Z3555⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1550,Z2685⟩,⟨⟨Z293,Z4004,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),Z1818,(R u121 Z2935 121)⟩,⟨⟨(R Z511 u106 106),Z4096,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1200,(R Z2035 u48 48),Z3321⟩,⟨Z734,Z1421,(R Z2511 u33 33),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3938 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,Z1579,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,(R u21 Z1084 21),(R u37 Z1879 37),(R Z3050 u107 107)⟩,⟨⟨Z604,Z4145,Z604,Z604⟩,Z1233,(R u112 Z2266 112),Z3412⟩,⟨Z785,Z1439,Z2600,Z3689⟩⟩,⟨⟨⟨Z155,(R Z3959 u62 62),Z155,Z155⟩,Z989,Z1609,Z2803⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u128 Z3199 128)⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,Z1293,(R u42 Z2347 42),Z3496⟩,⟨(R u112 Z810 112),(R u85 Z1475 85),Z2644,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3901,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z896,Z1533,Z2665⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,Z1037,Z1765,Z2863⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,Z1182,(R u101 Z1987 101),(R u128 Z3299 128)⟩,⟨Z704,(R u11 Z1355 11),(R u128 (R u112 Z2464 112) 128),Z3598⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3922,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,Z928,Z1557,Z2689⟩,⟨⟨(R Z323 u5 5),Z4008,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),(R (R Z1843 u44 44) u164 164),(R u121 Z2939 121)⟩,⟨⟨(R u43 (R u11 Z522 11) 43),Z4106,(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,Z1213,(R u112 Z2048 112),Z3326⟩,⟨(R Z748 u143 143),Z1425,(R u34 Z2547 34),Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3942,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,Z1586,Z2765⟩,⟨⟨(R Z375 u136 136),Z4028,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R u57 Z3117 57)⟩,⟨⟨(R Z614 u75 75),Z4149,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u57 Z1242 57),(R (R Z2273 u106 106) u107 107),Z3424⟩,⟨Z794,Z1446,Z2613,Z3743⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,Z1001,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2814⟩,⟨⟨(R u65 Z441 65),(R Z4048 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1141 21),(R u37 Z1913 37),Z3226⟩,⟨⟨Z660,(R Z4165 u62 62),Z660,Z660⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2365,Z3503⟩,⟨(R u112 Z816 112),(R u85 Z1490 85),Z2648,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z900,Z1539,Z2675⟩,⟨⟨Z247,Z3987,Z247,Z247⟩,Z1041,(R u43 Z1782 43),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,Z1190,(R u101 Z1997 101),(R u128 Z3305 128)⟩,⟨Z720,Z1369,(R u128 (R u112 Z2473 112) 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,Z933,Z1562,Z2698⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1076,(R Z1866 u98 98),(R u121 Z2943 121)⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z4110,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,Z1220,(R u112 Z2055 112),Z3352⟩,⟨(R Z773 u75 75),Z1430,(R u34 Z2560 34),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1596,(R Z2778 u62 62)⟩,⟨⟨Z386,(R Z4032 u62 62),Z386,Z386⟩,(R u85 Z1108 85),(R u101 Z1895 101),(R u121 Z3132 121)⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u121 Z1265 121),(R u37 Z2285 37),Z3445⟩,⟨(R Z802 u48 48),(R u21 Z1455 21),(R (R Z2619 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨Z165,Z3968,Z165,Z165⟩,(R (R Z1015 u28 28) u148 148),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2827⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R u21 Z1145 21),(R Z1957 u98 98),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z676,Z1322,Z2375,Z3519⟩,⟨(R u112 Z822 112),Z1501,Z2652,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,Z1545,Z2680⟩,⟨⟨Z284,Z3994,Z284,Z284⟩,(R u21 Z1050 21),Z1801,(R u57 Z2923 57)⟩,⟨⟨(R Z507 u106 106),Z4088,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1195,Z2023,(R u128 (R u112 Z3310 112) 128)⟩,⟨(R u11 Z725 11),(R Z1390 u75 75),(R u128 (R u112 Z2481 112) 128),Z3609⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3934,(R Z87 u98 98),(R Z87 u98 98)⟩,Z943,Z1571,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z4016,Z346,Z346⟩,(R u21 Z1080 21),(R Z1870 u98 98),(R u121 Z3029 121)⟩,⟨⟨(R u11 Z566 11),Z4141,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1228,(R u42 (R u34 Z2135 34) 42),Z3384⟩,⟨Z777,Z1435,(R (R Z2591 u98 98) u122 122),Z3665⟩⟩,⟨⟨⟨Z147,Z3955,Z147,Z147⟩,Z980,Z1601,Z2796⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121)⟩,⟨⟨(R Z640 u5 5),Z4157,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3471⟩,⟨Z806,(R u21 Z1462 21),Z2639,Z3765⟩⟩,⟨⟨⟨Z176,Z3975,Z176,Z176⟩,Z1020,(R u101 (R u65 Z1704 65) 101),Z2837⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u128 Z3246 128)⟩,⟨Z684,Z1331,(R u43 Z2399 43),Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1512,Z2656,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z875 65) 85),Z1527,Z2661⟩,⟨⟨Z182,Z3980,Z182,Z182⟩,Z1032,(R u42 (R u34 Z1730 34) 42),Z2851⟩,⟨⟨(R u42 Z477 42),Z4066,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u128 Z3294 128)⟩,⟨(R Z697 u142 142),(R Z1340 u122 122),(R u112 Z2417 112),Z3557⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3919,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,Z924,Z1553,Z2686⟩,⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1060 85),(R u34 Z1819 34),(R u121 Z2936 121)⟩,⟨⟨(R u43 (R u11 Z516 11) 43),Z4098,(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,Z1201,(R u112 Z2042 112),Z3322⟩,⟨(R u11 Z735 11),Z1422,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3939,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z957,Z1580,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z359,Z4022,Z359,Z359⟩,(R u21 Z1085 21),(R u37 Z1880 37),Z3052⟩,⟨⟨Z605,(R Z4146 u62 62),Z605,Z605⟩,Z1234,(R u112 Z2267 112),Z3415⟩,⟨Z788,Z1440,Z2606,Z3690⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z990,Z1614,Z2806⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4045,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u21 Z1132 21),(R u37 (R u34 Z1910 34) 37),(R Z3209 u122 122)⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,Z1294,(R (R Z2353 u48 48) u62 62),Z3498⟩,⟨(R u112 Z812 112),(R u85 Z1481 85),Z2645,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1536,Z2666⟩,⟨⟨Z186,Z3984,Z186,Z186⟩,Z1038,(R u43 Z1770 43),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,Z1187,(R u101 Z1988 101),(R u128 (R u112 Z3300 112) 128)⟩,⟨Z715,(R u11 Z1358 11),(R u112 Z2466 112),Z3599⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3923,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,Z929,Z1558,Z2692⟩,⟨⟨(R Z326 u5 5),Z4009,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1068 85),Z1853,(R u121 Z2940 121)⟩,⟨⟨(R u43 (R u11 Z525 11) 43),Z4107,(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,Z1215,Z2050,Z3327⟩,⟨Z765,Z1426,Z2548,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,Z1589,Z2766⟩,⟨⟨(R Z376 u136 136),Z4029,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1105 85),(R u101 Z1890 101),(R u57 Z3118 57)⟩,⟨⟨(R Z615 u75 75),Z4150,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u57 Z1245 57),Z2276,Z3425⟩,⟨(R Z799 u48 48),Z1447,(R (R Z2615 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z162,Z3964,Z162,Z162⟩,(R (R Z1011 u28 28) u148 148),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2815⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1142 21),(R u101 Z1934 101),Z3227⟩,⟨⟨(R Z669 u69 69),Z4166,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u112 Z2369 112),Z3505⟩,⟨(R u112 Z818 112),(R u85 Z1493 85),Z2649,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1540,Z2676⟩,⟨⟨Z262,Z3988,Z262,Z262⟩,(R u21 Z1044 21),(R u43 Z1785 43),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z497,(R Z4077 u62 62),Z497,Z497⟩,Z1191,(R u101 Z2000 101),(R u128 (R u112 Z3306 112) 128)⟩,⟨Z721,Z1372,(R u128 (R u112 Z2475 112) 128),Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3928,(R u65 Z66 65),(R u65 Z66 65)⟩,Z934,Z1563,Z2699⟩,⟨⟨Z335,(R Z4013 u62 62),Z335,Z335⟩,(R u21 Z1077 21),(R Z1867 u98 98),(R u121 Z2944 121)⟩,⟨⟨(R u43 (R u11 Z532 11) 43),Z4111,(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,Z1221,(R u112 Z2057 112),Z3359⟩,⟨Z774,Z1431,(R (R Z2563 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,Z1597,Z2790⟩,⟨⟨Z400,Z4033,Z400,Z400⟩,(R u85 Z1109 85),(R u101 Z1896 101),(R u121 Z3137 121)⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,(R u121 Z1268 121),(R u37 Z2290 37),Z3446⟩,⟨(R Z803 u48 48),(R u21 Z1456 21),Z2625,Z3752⟩⟩,⟨⟨⟨Z172,Z3969,Z172,Z172⟩,Z1016,Z1653,Z2829⟩,⟨⟨(R u42 Z463 42),Z4057,(R u42 Z463 42),(R u42 Z463 42)⟩,(R Z1154 u151 151),Z1958,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z677,Z1325,Z2382,Z3521⟩,⟨Z830,Z1503,Z2653,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3915,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,Z1546,Z2681⟩,⟨⟨Z287,Z4001,Z287,Z287⟩,(R u21 Z1052 21),(R Z1812 u107 107),(R u57 Z2925 57)⟩,⟨⟨(R Z508 u106 106),Z4090,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1196,Z2030,Z3317⟩,⟨(R u11 Z729 11),(R Z1391 u75 75),(R u112 Z2483 112),Z3611⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z944,Z1573,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),(R u37 Z1873 37),(R u121 Z3036 121)⟩,⟨⟨(R u11 Z567 11),Z4142,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1229,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3385⟩,⟨Z779,Z1436,(R (R Z2592 u98 98) u122 122),Z3666⟩⟩,⟨⟨⟨Z149,Z3956,Z149,Z149⟩,Z982,Z1603,Z2797⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,Z1128,Z1905,Z3155⟩,⟨⟨(R Z643 u5 5),(R Z4158 u62 62),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3475⟩,⟨(R u112 Z807 112),(R u21 Z1464 21),Z2641,Z3769⟩⟩,⟨⟨⟨Z177,Z3976,Z177,Z177⟩,Z1021,(R u42 (R u34 Z1723 34) 42),Z2838⟩,⟨⟨(R u42 Z472 42),Z4061,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1166 85),(R u37 Z1969 37),Z3252⟩,⟨Z687,(R Z1336 u122 122),(R u43 Z2400 43),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1514,Z2657,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3899,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,Z1529,Z2662⟩,⟨⟨Z183,Z3981,Z183,Z183⟩,Z1033,(R u42 (R u34 Z1732 34) 42),Z2856⟩,⟨⟨(R u42 Z478 42),Z4067,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u128 (R u112 Z3296 112) 128)⟩,⟨Z702,Z1341,(R u112 Z2418 112),Z3559⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3920,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,Z925,Z1554,Z2687⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u34 Z1822 34),(R u121 Z2937 121)⟩,⟨⟨(R u43 (R u11 Z519 11) 43),(R Z4100 u62 62),(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,Z1202,Z2044,Z3323⟩,⟨(R u11 Z736 11),Z1423,Z2537,Z3637⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3940,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z959,Z1584,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z365,Z4026,Z365,Z365⟩,(R Z1102 u150 150),(R u37 Z1885 37),(R Z3102 u122 122)⟩,⟨⟨(R Z612 u75 75),Z4147,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1235,(R u112 Z2268 112),Z3420⟩,⟨Z789,Z1442,Z2607,Z3696⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,Z992,Z1620,Z2811⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4046,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u21 Z1133 21),(R u37 (R u34 Z1911 34) 37),Z3211⟩,⟨⟨Z650,(R Z4163 u62 62),Z650,Z650⟩,Z1296,(R u112 Z2358 112),Z3500⟩,⟨(R u112 Z813 112),(R u85 Z1487 85),Z2646,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1537,Z2667⟩,⟨⟨Z187,Z3985,Z187,Z187⟩,Z1039,(R u43 Z1773 43),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,Z1188,(R u101 Z1995 101),(R u128 (R u112 Z3302 112) 128)⟩,⟨Z718,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u128 (R u112 Z2467 112) 128),Z3601⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3924,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,Z1560,Z2693⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,(R u85 Z1073 85),Z1864,(R u121 Z2941 121)⟩,⟨⟨(R u43 (R u11 Z528 11) 43),Z4108,(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,Z1218,(R u112 Z2052 112),Z3328⟩,⟨(R Z771 u75 75),Z1428,(R u34 Z2551 34),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,Z1591,(R Z2774 u62 62)⟩,⟨⟨(R Z377 u136 136),Z4030,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1106 85),(R u101 Z1891 101),(R u57 Z3124 57)⟩,⟨⟨(R Z616 u75 75),Z4151,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3427⟩,⟨(R Z800 u48 48),(R u21 Z1449 21),(R (R Z2616 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,(R (R Z1013 u28 28) u148 148),(R (R Z1630 u64 64) u160 160),Z2823⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1143 21),(R u101 Z1940 101),Z3231⟩,⟨⟨Z671,(R Z4167 u62 62),Z671,Z671⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2370 112),Z3506⟩,⟨(R u112 Z819 112),Z1496,Z2650,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1543,Z2677⟩,⟨⟨(R Z270 u5 5),Z3990,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1046 21),(R Z1788 u33 33),(R u128 Z2887 128)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,Z1193,Z2011,(R u128 (R u112 Z3307 112) 128)⟩,⟨Z723,(R Z1388 u75 75),(R u128 (R u112 Z2477 112) 128),Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,Z1566,Z2700⟩,⟨⟨Z343,(R Z4014 u62 62),Z343,Z343⟩,(R u21 Z1078 21),(R Z1868 u98 98),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u11 Z533 11),(R Z4112 u62 62),(R u11 Z533 11),(R u11 Z533 11)⟩,Z1225,(R u121 Z2109 121),Z3372⟩,⟨(R Z775 u75 75),Z1432,(R (R Z2588 u98 98) u122 122),Z3661⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3953,(R Z139 u75 75),(R Z139 u75 75)⟩,Z972,Z1598,Z2791⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,(R u85 Z1110 85),(R u101 Z1898 101),(R u121 Z3138 121)⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R u121 Z1271 121),(R u37 Z2296 37),Z3469⟩,⟨Z804,(R u21 Z1458 21),Z2626,Z3756⟩⟩,⟨⟨⟨Z174,Z3973,Z174,Z174⟩,Z1018,(R u101 (R u65 Z1698 65) 101),Z2830⟩,⟨⟨(R u42 Z466 42),Z4058,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z681,Z1326,(R u43 Z2394 43),Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),Z1506,Z2654,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3916 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,Z1547,Z2682⟩,⟨⟨Z288,Z4002,Z288,Z288⟩,(R u21 Z1053 21),(R Z1813 u107 107),(R u57 Z2927 57)⟩,⟨⟨(R Z509 u106 106),Z4093,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1197,(R Z2032 u48 48),Z3318⟩,⟨(R u11 Z730 11),(R Z1392 u75 75),Z2488,Z3612⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3936,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z945,Z1574,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z350 u69 69),Z4018,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1082 21),(R u37 Z1875 37),(R u121 Z3038 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4143,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1230,(R u43 (R u11 Z2188 11) 43),Z3388⟩,⟨Z780,Z1437,(R (R Z2593 u98 98) u122 122),Z3668⟩⟩,⟨⟨⟨Z151,Z3957,Z151,Z151⟩,Z983,Z1606,Z2799⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,Z1129,(R u37 (R u34 Z1906 34) 37),(R u128 Z3186 128)⟩,⟨⟨(R Z644 u5 5),(R Z4159 u62 62),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1282,Z2329,Z3488⟩,⟨Z808,(R u21 Z1467 21),Z2642,Z3773⟩⟩,⟨⟨⟨Z178,Z3977,Z178,Z178⟩,Z1022,(R u42 (R u34 Z1726 34) 42),Z2839⟩,⟨⟨Z473,Z4062,Z473,Z473⟩,(R u85 Z1167 85),(R u37 Z1970 37),Z3263⟩,⟨Z690,(R Z1337 u122 122),(R u43 Z2401 43),Z3547⟩,⟨(R u85 (R u65 Z862 65) 85),Z1517,Z2658,Z3872⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
