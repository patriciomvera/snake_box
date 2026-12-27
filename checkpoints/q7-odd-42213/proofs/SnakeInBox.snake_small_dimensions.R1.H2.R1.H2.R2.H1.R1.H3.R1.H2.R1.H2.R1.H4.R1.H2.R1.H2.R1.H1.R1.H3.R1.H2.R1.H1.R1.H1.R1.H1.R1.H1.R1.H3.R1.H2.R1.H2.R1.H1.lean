import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s798412 : Store4 := (node (node (node (node (node (lf 57349) (lf 468414498119122952) (lf 57349) (lf 57349)) (node (lf 8117414157133615890572) (lf 56631493189671) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 8658083953) (lf 4228259887) (lf 4228259887)) (node (lf 12685107357) (lf 3219847) (lf 12685107357) (lf 12685107357))) (node (node (lf 22541666164741) (lf 6376005711) (lf 22541666164741) (lf 22541666164741)) (node (lf 1351717) (lf 132506789404873) (lf 1351717) (lf 1351717)) (node (lf 35737416605713) (lf 3350935) (lf 35737416605713) (lf 35737416605713)) (node (lf 106115691405495) (lf 131952670539816) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 2951695242168969052172) (lf 770118) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 100617059377319) (lf 1144045712428351662) (lf 100617059377319) (lf 100617059377319)) (node (lf 483379) (lf 3195179) (lf 483379) (lf 483379)) (lf 35738221944865)) (node (node (lf 450585) (lf 6376087583) (lf 450585) (lf 450585)) (node (lf 8560118009301034107016) (lf 8255135803) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115288719513) (lf 3195211) (lf 106115288719513) (lf 106115288719513)) (lf 5167980613))) (node (node (node (lf 1409359877) (lf 647245) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 468430992672604198) (lf 35736342749213) (lf 35736342749213)) (node (lf 7449468967) (lf 17249067249) (lf 7449468967) (lf 7449468967)) (node (lf 1564735) (lf 83572547584016) (lf 1564735) (lf 1564735))) (node (node (lf 92919001391241) (lf 7449862223) (lf 92919001391241) (lf 92919001391241)) (node (lf 368677) (lf 1639371844329504812) (lf 368677) (lf 368677)) (node (lf 62125695639569) (lf 3211535) (lf 62125695639569) (lf 62125695639569)) (node (lf 106115691372703) (lf 1572928) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 172051) (lf 8255152219) (lf 172051) (lf 172051)) (node (lf 1384489) (lf 4722875450107926216752) (lf 1384489) (lf 1384489)) (node (lf 4093943829) (lf 3178801) (lf 4093943829) (lf 4093943829)) (lf 576496490592567344)) (node (node (lf 450591) (lf 12913288357382577569822) (lf 450591) (lf 450591)) (node (lf 12483674284) (lf 70927023824991) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 3342673) (lf 4228358203) (lf 4228358203)) (lf 5167947781))) (node (node (node (lf 4630814725) (lf 14631420108) (lf 4630814725) (lf 4630814725)) (node (lf 10625473221738958618640) (lf 1908841) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1450033) (lf 3187075) (lf 1450033) (lf 1450033)) (node (lf 69823350956087) (lf 86871619387416) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 9887797121271134789636) (lf 12396716465226540220488) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 30239724216359) (lf 69826572574823) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030849705) (lf 3293463) (lf 132503030849705) (lf 132503030849705)) (node (lf 140200686117023) (lf 131954818023496) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1946329093) (lf 1810525) (lf 1946329093) (lf 1946329093)) (node (lf 468400752277372936) (lf 9445818464107210014896) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 4026826772) (lf 3277117) (lf 4026826772) (lf 4026826772)) (lf 106115691421873)) (node (node (lf 17593863929864) (lf 7046996005) (lf 17593863929864) (lf 17593863929864)) (node (lf 7315267629) (lf 576530579479838782) (lf 7315267629) (lf 7315267629)) (node (lf 8254906427) (lf 3211615) (lf 8254906427) (lf 8254906427)) (lf 6912811079))) (node (node (node (lf 319495) (lf 7315497029) (lf 319495) (lf 319495)) (node (lf 106113677910173) (lf 925801) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737416622097) (lf 3260675) (lf 35737416622097) (lf 35737416622097)) (node (lf 69823216705591) (lf 109961766567966) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 26939175854089) (lf 753732) (lf 26939175854089) (lf 26939175854089)) (node (lf 56628540203047) (lf 13503584176538181550126) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607917) (lf 3227943) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200551833775) (lf 131956831289446) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 86321931657349) (lf 14832853149) (lf 86321931657349) (lf 86321931657349)) (node (lf 128105521160329) (lf 811059) (lf 128105521160329) (lf 128105521160329)) (node (lf 12752191671) (lf 3227975) (lf 12752191671) (lf 12752191671)) (lf 9445602264933595480224)) (node (node (lf 1286173) (lf 57181181870116) (lf 1286173) (lf 1286173)) (node (lf 3984766962290204639244) (lf 140754603065534) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 4362575917) (lf 3285391) (lf 4362575917) (lf 4362575917)) (lf 1646665)))) (node (node (node (node (lf 141838207991812) (lf 468418346611146760) (lf 141838207991812) (lf 141838207991812)) (node (lf 4228112411) (lf 61029808136231) (lf 4228112411) (lf 4228112411)) (node (lf 7449485359) (lf 8658083905) (lf 7449485359) (lf 7449485359)) (node (lf 106115557073053) (lf 3309947) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 40134926016521) (lf 6375989319) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020234789) (lf 132506789404841) (lf 3020234789) (lf 3020234789)) (node (lf 62126769446957) (lf 3178761) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115691405471) (lf 105565330604086) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 172051) (lf 1777864) (lf 172051) (lf 172051)) (node (lf 127005338443943) (lf 70926084186161) (lf 127005338443943) (lf 127005338443943)) (node (lf 417811) (lf 3244331) (lf 417811) (lf 417811)) (lf 70922862567473)) (node (node (lf 253971) (lf 8523604047) (lf 253971) (lf 253971)) (node (lf 385069) (lf 1702429936633724986) (lf 385069) (lf 385069)) (node (lf 101717107875993) (lf 3244363) (lf 101717107875993) (lf 101717107875993)) (lf 598085))) (node (node (node (lf 2483101701) (lf 745549) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749201) (lf 130857454854342) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228243471) (lf 17249067201) (lf 4228243471) (lf 4228243471)) (node (lf 35738356244511) (lf 109960827043856) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 110511187435657) (lf 6375989263) (lf 110511187435657) (lf 110511187435657)) (node (lf 303109) (lf 16175177933) (lf 303109) (lf 303109)) (node (lf 62126769446929) (lf 3244303) (lf 62126769446929) (lf 62126769446929)) (node (lf 140200686117047) (lf 126456722931776) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1677893637) (lf 6241869851) (lf 1677893637) (lf 1677893637)) (node (lf 26940786663433) (lf 4169459615997977296944) (lf 26940786663433) (lf 26940786663433)) (node (lf 4026941476) (lf 3244337) (lf 4026941476) (lf 4026941476)) (lf 576496490592567328)) (node (node (lf 450567) (lf 843875) (lf 450567) (lf 450567)) (node (lf 1417261) (lf 70927023824959) (lf 1417261) (lf 1417261)) (node (lf 4094124083) (lf 3178845) (lf 4094124083) (lf 4094124083)) (lf 565253))) (node (node (node (lf 11074084997) (lf 6241787981) (lf 11074084997) (lf 11074084997)) (node (lf 10625612834976808796184) (lf 7584161895) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737416622121) (lf 3195139) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356146207) (lf 1245208) (lf 35738356146207) (lf 35738356146207))) (node (node (lf 95118293082253) (lf 12396576851988690042896) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003282983) (lf 62129856897071) (lf 56628003282983) (lf 56628003282983)) (node (lf 132504104607919) (lf 3178785) (lf 132504104607919) (lf 132504104607919)) (node (lf 105015911309471) (lf 1884262) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 237589) (lf 6241869853) (lf 237589) (lf 237589)) (node (lf 468400752277356552) (lf 9445818464106941382832) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1499191) (lf 3309885) (lf 1499191) (lf 1499191)) (lf 141300197728433)) (node (node (lf 828750302635262088) (lf 7315431461) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094009381) (lf 576530578674532414) (lf 4094009381) (lf 4094009381)) (node (lf 4501284810151336230938) (lf 3318163) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 4899528711))) (node (node (node (lf 581639) (lf 7315628109) (lf 581639) (lf 581639)) (node (lf 106113677910169) (lf 7584161833) (lf 106113677910169) (lf 106113677910169)) (node (lf 62126769446959) (lf 3293443) (lf 62126769446959) (lf 62126769446959)) (node (lf 69823216705567) (lf 1294366) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 26940249612297) (lf 753684) (lf 26940249612297) (lf 26940249612297)) (node (lf 10846928735012546469894) (lf 140203907735783) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 132504104607913) (lf 3309863) (lf 132504104607913) (lf 132504104607913)) (lf 140200551833759)) (node (node (lf 204819) (lf 14832738461) (lf 204819) (lf 204819)) (node (lf 8560118009301034123428) (lf 8188084274) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12349530278) (lf 3293511) (lf 12349530278) (lf 12349530278)) (lf 9445602264933327044768)) (node (node (lf 51131384569883) (lf 59380205125668) (lf 51131384569883) (lf 51131384569883)) (node (lf 12684992677) (lf 140754602934462) (lf 12684992677) (lf 12684992677)) (node (lf 4362575901) (lf 3342703) (lf 4362575901) (lf 4362575901)) (lf 40136939708425)))) (node (node (node (node (lf 9798992004) (lf 8560226109437932765320) (lf 9798992004) (lf 9798992004)) (node (lf 3468267126628559306766) (lf 495453140528414790) (lf 3468267126628559306766) (lf 3468267126628559306766)) (node (lf 4228243495) (lf 8657969217) (lf 4228243495) (lf 4228243495)) (node (lf 12953559213) (lf 3342715) (lf 12953559213) (lf 12953559213))) (node (node (lf 79791760533807327459983364) (lf 7449731143) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751766533) (lf 132506789159081) (lf 2751766533) (lf 2751766533)) (node (lf 35737416572945) (lf 3178765) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200686117051) (lf 1490998) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1220629) (lf 1777816) (lf 1220629) (lf 1220629)) (node (lf 100616656707719) (lf 62129722499121) (lf 100616656707719) (lf 100616656707719)) (node (lf 3959873587) (lf 3260715) (lf 3959873587) (lf 3959873587)) (lf 70922862567457)) (node (node (lf 450579) (lf 6375989279) (lf 450579) (lf 450579)) (node (lf 483375) (lf 140753327849660) (lf 483375) (lf 483375)) (node (lf 106115288604825) (lf 3293515) (lf 106115288604825) (lf 106115288604825)) (lf 4899512325))) (node (node (node (lf 4630585349) (lf 745551) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 1071984270166769830) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040468655) (lf 17248952513) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956091) (lf 1179664) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 110512261177481) (lf 62127843418185) (lf 110512261177481) (lf 110512261177481)) (node (lf 11544076420) (lf 16175177901) (lf 11544076420) (lf 11544076420)) (node (lf 91882494649641645491191824) (lf 3293455) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 106115691307167) (lf 131954281152576) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 1677893637) (lf 8255168603) (lf 1677893637) (lf 1677893637)) (node (lf 468400752277372964) (lf 4722875450107657584688) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4026941460) (lf 3178813) (lf 4026941460) (lf 4026941460)) (lf 576496490592469024)) (node (node (lf 10256632915856673882118) (lf 7315677253) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 3288703013) (lf 576530579479969886) (lf 3288703013) (lf 3288703013)) (node (lf 4094124059) (lf 3244381) (lf 4094124059) (lf 4094124059)) (lf 1630279))) (node (node (node (lf 73735) (lf 7315529805) (lf 73735) (lf 73735)) (node (lf 10625612834976674545680) (lf 860263) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 26941189333009) (lf 3227907) (lf 26941189333009) (lf 26941189333009)) (node (lf 69823350956079) (lf 105563585773596) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 9961593105863934074886) (lf 132505178595529) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 56628540153895) (lf 13503521126143398363182) (lf 56628540153895) (lf 56628540153895)) (node (lf 106114751766697) (lf 3244321) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200551866551) (lf 1966192) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 172037) (lf 6241755165) (lf 172037) (lf 172037)) (node (lf 101716168335497) (lf 1007715) (lf 101716168335497) (lf 101716168335497)) (node (lf 34088551858214) (lf 3350935) (lf 34088551858214) (lf 34088551858214)) (lf 9445602264933595545776)) (node (node (lf 972865490711117960) (lf 59380608024644) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094009357) (lf 572024230268092478) (lf 4094009357) (lf 4094009357)) (node (lf 1548349) (lf 3342687) (lf 1548349) (lf 1548349)) (lf 6912860231))) (node (node (node (lf 4765048839) (lf 6241755149) (lf 4765048839) (lf 4765048839)) (node (lf 88521223381137) (lf 860233) (lf 88521223381137) (lf 88521223381137)) (node (lf 35737416605737) (lf 3318163) (lf 35737416605737) (lf 35737416605737)) (node (lf 69823216672815) (lf 131951999451166) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 2951623176328392572936) (lf 557076) (lf 2951623176328392572936) (lf 2951623176328392572936)) (node (lf 10847144907794660253702) (lf 132507192058031) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 132504104607889) (lf 3326247) (lf 132504104607889) (lf 132504104607889)) (lf 1581121)) (node (node (lf 253977) (lf 1826911) (lf 253977) (lf 253977)) (node (lf 8560081976655523119240) (lf 8523833435) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12752183462) (lf 3342663) (lf 12752183462) (lf 12752183462)) (lf 9445602263833815416992)) (node (node (lf 51131384602653) (lf 59380607778852) (lf 51131384602653) (lf 51131384602653)) (node (lf 15906218149) (lf 140203706269886) (lf 15906218149) (lf 15906218149)) (node (lf 11658630518499585654812) (lf 3252619) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 44535120453641)))) (node (node (node (node (lf 1089541) (lf 8560262138234951729288) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 495453140528414758) (lf 1318945) (lf 1318945)) (node (lf 3154436111) (lf 1729453183866896448) (lf 3154436111) (lf 3154436111)) (node (lf 12684992669) (lf 3342721) (lf 12684992669) (lf 12684992669))) (node (node (lf 79791760605869319544422404) (lf 5302181903) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 335909) (lf 1941613) (lf 335909) (lf 335909)) (node (lf 62126769446953) (lf 3244301) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115691372719) (lf 131953610063926) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1946329107) (lf 6376104027) (lf 1946329107) (lf 1946329107)) (node (lf 127005875314855) (lf 4722875450107926216784) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094058517) (lf 3309867) (lf 4094058517) (lf 4094058517)) (lf 292768064666468384)) (node (node (lf 253959) (lf 8523603999) (lf 253959) (lf 253959)) (node (lf 163831125229612) (lf 2089087) (lf 163831125229612) (lf 163831125229612)) (node (lf 101717040758936) (lf 3342667) (lf 101717040758936) (lf 101717040758936)) (lf 630853))) (node (node (node (lf 4630683653) (lf 181425459019852) (lf 4630683653) (lf 4630683653)) (node (lf 35736342700049) (lf 1071984270166769830) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040452263) (lf 3162371) (lf 16040452263) (lf 16040452263)) (node (lf 35738356211759) (lf 85772107743256) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 110512261243017) (lf 62127843385361) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 1957999) (lf 1368103) (lf 1368103)) (node (lf 106114751783081) (lf 3277079) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200686117039) (lf 1638472) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 204821) (lf 549490837760466970) (lf 204821) (lf 204821)) (node (lf 468396903785332744) (lf 4722875449008145956912) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 3355738132) (lf 3244349) (lf 3355738132) (lf 3355738132)) (lf 576496490458251296)) (node (node (lf 1253401) (lf 6644342821) (lf 1253401) (lf 1253401)) (node (lf 4094042157) (lf 576530579479969854) (lf 4094042157) (lf 4094042157)) (node (lf 8254890043) (lf 3342685) (lf 8254890043) (lf 8254890043)) (lf 5302198343))) (node (node (node (lf 4764803079) (lf 6241755205) (lf 4764803079) (lf 4764803079)) (node (lf 88521357631641) (lf 7047274537) (lf 88521357631641) (lf 88521357631641)) (node (lf 62125695688745) (lf 3252619) (lf 62125695688745) (lf 62125695688745)) (node (lf 69823350956063) (lf 1277980) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 9961593105864873598982) (lf 6241689621) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 56627600613383) (lf 13503584177088541343790) (lf 56627600613383) (lf 56627600613383)) (node (lf 132503030833321) (lf 3211559) (lf 132503030833321) (lf 132503030833321)) (node (lf 105015642808479) (lf 2080894) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 86321931657363) (lf 1567303803656044572) (lf 86321931657363) (lf 86321931657363)) (node (lf 128105521160359) (lf 1007667) (lf 128105521160359) (lf 128105521160359)) (node (lf 104465954168998) (lf 3211591) (lf 104465954168998) (lf 104465954168998)) (lf 9445602264933595545760)) (node (node (lf 972878685320454292) (lf 59380608024612) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 7315365933) (lf 140754603065566) (lf 7315365933) (lf 7315365933)) (node (lf 4362575931) (lf 3342701) (lf 4362575931) (lf 4362575931)) (lf 12027736546106405347334))) (node (node (node (lf 1122313) (lf 5436465223) (lf 1122313) (lf 1122313)) (node (lf 106113677893785) (lf 860201) (lf 106113677893785) (lf 106113677893785)) (node (lf 26941055115281) (lf 3326211) (lf 26941055115281) (lf 26941055115281)) (node (lf 69823216607263) (lf 1376296) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 2951695233922430500872) (lf 778311) (lf 2951695233922430500872) (lf 2951695233922430500872)) (node (lf 10847144912193109417990) (lf 140203907735759) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 450611) (lf 3162411) (lf 450611) (lf 450611)) (lf 35738356260913)) (node (node (lf 204807) (lf 8523604059) (lf 204807) (lf 204807)) (node (lf 8560118009301034123400) (lf 8523833403) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288719529) (lf 3162443) (lf 106115288719529) (lf 106115288719529)) (lf 1613893)) (node (node (lf 51131384569869) (lf 1892455) (lf 51131384569869) (lf 51131384569869)) (node (lf 3288719399) (lf 2105473) (lf 3288719399) (lf 3288719399)) (node (lf 12953559227) (lf 3187075) (lf 12953559227) (lf 12953559227)) (lf 468418346611163204)))))
set_option maxRecDepth 65536 in
private def p798412 : Prog := (q (q (q (q (q (q (q (q (w 0x6960d281af01d1 0x6e417c810f02b9 0xb940c0818701d2 0x68c0d680e8821f) (w 0x6b613582848347 0xbc21ddc09b0735 0xaec17c43bd8606 0xf060dd8158877f)) (q (w 0x3a21e1c19105e1 0x41c0aa43c5826a 0x4fc0a7410b8216 0xc7618e8330878f) (w 0x83c1a3837306c9 0x3140ab433181ce 0xf2616c8278818b 0x96e12d82ab05c9))) (q (q (w 0x3a2155c0c102ad 0x27c1d441b5836a 0x25e04b839a8797 0x37a1e6c2a705c9) (w 0xd1c07343cf826e 0xf46063815a868f 0xa9407080fd05a1 0xa9409d80de87a7)) (q (w 0xf5e1be831487ab 0xd8a1ecc0030686 0xf5e107800307ae 0x3a21edc13f02a9) (w 0x9e20c0c181030e 0xc8418f4279814e 0xc8605380cc863f 0x6441ed429b8536)))) (q (q (q (w 0x76c0c181a287bb 0x8e204cc09903ba 0xc54001418383c6 0x30c0744315862e) (w 0xc5e1ec80e68187 0x1c21a1c34301cd 0xd8c10743d9810e 0x49e093829a86c7)) (q (w 0xbc21efc04f029d 0xc3c00143e185ae 0x12c038430f8622 0xc460f682408097) (w 0x4fc057818902a9 0xc4612e831087c7 0xf96133819705e1 0xf9e0a782d904ed))) (q (q (w 0xb321f4c2b105d9 0x4e407443eb83fa 0x75c0ee81a1034e 0xfbe157828a87db) (w 0xa086c10d05f1 0x6e40da42f9863e 0xc7e1358286836b 0xfc6057818902ad)) (q (w 0x3a20acc1b502b1 0xfba1f9c18502fe 0x4341f943ef83da 0xf4e09b83d2821b) (w 0xa086c1d30219 0xc4c00141d38636 0xe18c80028627 0x39a18cc33f01cd))))) (q (q (q (q (w 0xd14073431b8682 0xcfe1af820e81cf 0x83a1a0c361041d 0xd9c107434586ca) (w 0xd7e1c282e2841f 0xc62171c38305c5 0xdfc19f431986fe 0xc4e1c08312867f)) (q (w 0xd0218dc3810635 0xdf419c43418702 0xd661be83588673 0x39a001c3790005) (w 0xdcc19640e786f2 0xd6e1b9835a865b 0xd120e9c37303a5 0xd5419e434586e6))) (q (q (w 0x4360e8810c867b 0x9f20e8c0a707cd 0xf240a54355814e 0x50418b4361814e) (w 0x65c0e543658286 0x5ec0e743678606 0xd9e0bd836686e7 0xde6182812b0399)) (q (w 0xee21bec299074d 0x76a1bfc2950532 0x4361f9810d035e 0x75a0d3c1a703b5) (w 0x2dc18b410d821a 0x9441e640b78166 0xe0616b8154835f 0xbc21c1c30b05f5)))) (q (q (q (w 0x40c177419b8336 0x68c0ec43858202 0xe041c243b9855a 0xaa21c0c10101fe) (w 0x6ec17d43c981e2 0xf9e15d82f6879b 0xc7a144c01b0511 0x12a081c10301fe)) (q (w 0x9ac13b43f58042 0xa2600c828887ef 0xe9a10ac2150791 0x9f21d1c3a3061a) (w 0xb921d3c2170436 0xb7c1de43b98772 0x86c13a43c9831a 0xfee135828887f3))) (q (q (w 0xee21fec26b05b5 0xe2c1cc830d027a 0x64c0e6413d8762 0x44c08e83468717) (w 0x4e409980e88227 0x46608c838a8267 0x4e60c780b902a9 0xe001832f00d9)) (q (w 0x69a086c1ab0219 0xfb40bf83f30266 0x69e14c83a08267 0x4ca086c30b0219) (w 0xac41794133861a 0xe2e09582cc865f 0xa4e135829304ed 0x5321ccc2470475)))))) (q (q (q (q (q (w 0x6440e443a180a6 0xb4e11a82d28773 0xd9a1f6c1f90485 0x4bc1e243678112) (w 0xaf409882d0825f 0x83a098c2e50302 0xa3a15ec21b048e 0x15417c428f8576)) (q (w 0xd940a642d18092 0x1dc015824286cb 0x44001402b80e6 0x5340a8813f0286) (w 0x87c0fb43c5846e 0xb8e1a282e287ff 0xb4a200c09b03ad 0xbc12142d3857e))) (q (q (w 0x1002201c07700e6 0x5d40d7440182ca 0xf6600f83d8835f 0xefa10ac2c50429) (w 0xa5418f42c58612 0xfee14a83fa877f 0x4621fbc29507ed 0xa8c09841198116)) (q (w 0xa8e05383c68263 0xd5213cc26b04f1 0xa741b08183035e 0x10c1448316835f) (w 0x53c0a5810102d2 0x2d409f83db019a 0x334077814a8203 0x40605a813f0202)))) (q (q (q (w 0x4fc0808009029d 0x9ac05a8297019e 0x2ae055814e8203 0x5ae0b4816b02a9) (w 0x90402d81f507ad 0xd041b882688513 0xc5e08482b8852f 0xdc614c829d0761)) (q (w 0x55a1d8c26b0765 0xb32202c1a902be 0x742203c0ff0212 0x97c1764409809e) (w 0xd740fb42ed85ba 0x97c13183308817 0x74c19d80bc881b 0xd601a8084881f))) (q (q (w 0xaa21c4c02d0711 0x9ac13c82770432 0xc3c1914219814e 0x104e13182f28823) (w 0xb6c11d824905c5 0x37c00980da85c7 0x98c0f782408027 0x2c0768364882b)) (q (w 0x2e038815100be 0xe8217ec1b505f9 0x7841eb436582f6 0xd8c1ac81f68743) (w 0x105e027823a86b3 0xa2a205c2f90815 0xc0c1dc428b8622 0xee61f081548623))))) (q (q (q (q (w 0x9da20cc16302ad 0x9220dc0f301ee 0x2dc06640258822 0x1076131820e8823) (w 0x107e02d805f05f1 0x55a210c17505c9 0x84c1674423818e 0x6540c68346859f)) (q (w 0x65605180b6831b 0xd82212c225041d 0xb54143442783c6 0xb321f4c2b107d2) (w 0xffc0fb8429844a 0x16c02f831306ae 0xdac12b442b8482 0x74068433f867e))) (q (q (w 0xd0200bc1f7002e 0x5c1c7835704a6 0x10a200ec2410856 0x76120801d043e) (w 0xd5e11482210599 0xd7400b83ff0851 0x5e120801b05f2 0x8e21b5c20d04ad)) (q (w 0x95a1fcc1e707f2 0x10a620f839906de 0x7da215c245040d 0xd741b78257041a) (w 0x1c402f841f011a 0x1bc0f6842b003e 0x34c07f80be885b 0x85c214442f819e)))) (q (q (q (w 0x5f2214c23b047a 0x29c0a881410836 0x5440bc82188863 0x2dc0934433814e) (w 0x5440a0843302f2 0x9ac16d8431014e 0x95c10682490816 0x542218c1d306a6)) (q (w 0x10c41d480a702f6 0xdbc02f823b042e 0x16c120841f06ee 0xd42218c23d03c6) (w 0x504077817d01ce 0x542073c3df02a2 0x1f40a843518382 0x8ec1a880e70867))) (q (q (w 0xfd406780d301fe 0x8f4218800d0022 0xbfc17240e7809e 0x45c144801d06a3) (w 0x5f41a3807904a6 0x3dc0a081750552 0x29c1ef8151054e 0x6f403781e30812)) (q (w 0x74c1a9841f06ee 0x85c128805f00b6 0x76027823b047a 0x7402681eb0479) (w 0xd441ab401d81ce 0xddc10782a9022e 0x106c20f81d3068e 0x5440a1814102ea))))))) (q (q (q (q (q (q (w 0x29c153826d07be 0x9441cc805f0812 0x7411d823d042e 0xa142174079809e) (w 0xcc418d8229066e 0x3bc06780d301fe 0xf7c0a882d90282 0x85c008823f01a6)) (q (w 0x8ec11e839900c2 0x1e4000804d0042 0x2a40a84001803a 0x924212401d82f2) (w 0xc0c0c683bd05e6 0x7420f802183a6 0x16c10b804f03d6 0x41cf404d80be))) (q (q (w 0x7940f783d68003 0x17e094823280b7 0xcc2010c2f90041 0xb6a03cc1f50166) (w 0xfc419740b382de 0x9541eb40e787d2 0xa3a028c05104a6 0x89416342858542)) (q (w 0x4541a1421f843e 0x28c0bc8150822b 0x34c0df83e08513 0x34008814f02a2) (w 0x33408483428543 0x724179814902f2 0x74c0018113032e 0xc6e02a8049062a)))) (q (q (q (w 0xa2410b82a10041 0xc42010c303047a 0x74c1a1811302f2 0x3bc0a842a1862a) (w 0xb7c0cd432f8146 0x89416e820e8337 0x106a1a8c2f305e2 0x28c0a7815105b2)) (q (w 0x66c1a8819f0686 0xb74112833e8147 0x67e18183bd05e6 0xd4e0a180a7029d) (w 0x90400d83a90042 0x3dc0be40218476 0xc6a1ccc27d06c2 0xa8218dc3c90606))) (q (q (w 0xea41e483dd0162 0x12402a82410036 0xa8418d83a88543 0x90400d80010042) (w 0x2d411282b48043 0x51416f815505ea 0xaa2150c0e50332 0x29c0e8815101ee)) (q (w 0x85c05183010637 0xddc18a823b047a 0xc120801b05f2 0x10ba051c2410036) (w 0x920fdc1fb03e2 0x3d41dec0d30082 0xb7c17a40f581de 0x89c07a817d0332))))) (q (q (q (q (w 0xd3c1ff840b044a 0xc0417843c9862a 0xa860cc82df0542 0x7ac0a781430145) (w 0x28e151823d014e 0x34c0688195002d 0x7e418081290336 0x90c00f83b5071a)) (q (w 0x1dc03981330056 0x6c1d2800302c2 0x12402a80450482 0x28c02983970796) (w 0xf22015c1bd0726 0x7c05a807507da 0x5f407780d3019a 0xa8404980a70296))) (q (q (w 0xd3c0158069027e 0xd741bd83cb066a 0x1241688397062a 0x28c022805300aa) (w 0x401081bd0726 0x5f2010c2410036 0x10bc03c802b84a6 0xd0c18c8339069a)) (q (w 0x10ba03bc0ff065e 0x33c1a180790672 0xb7c0b482f08147 0x1f403d8084816b) (w 0xd1c0be8107020a 0x106c18282c30536 0xb640a081d10636 0xd3c053814f02a2)))) (q (q (q (w 0xbe418a81d306ee 0x8ec11e82170006 0xaa03dc2410036 0x70c18c80a3069a) (w 0x34c0a0832f01fe 0x340a78151019e 0x6c10b807b014a 0x8ec11e824106a6)) (q (w 0x7ec01280d28057 0xd0c19b81130232 0xc18a831303a6 0xd4036407b8036) (w 0xcb418e820d0496 0x4940df81c10146 0x33c06980ff0226 0x5440a0807b001a))) (q (q (w 0x85c14480a7029e 0x1e400b406d8036 0x5f408b8253019a 0x74420d82a90686) (w 0xddc1a7833703f6 0x85c17c83150626 0x90400d823b047a 0x53c0a082d902a2)) (q (w 0x33c03b80d2802f 0x5440a08017001a 0x85c03680a7029e 0x90400d823b047a) (w 0x5e00083530056 0x64c012808b038d 0xc54089834301a2 0x452015c0b703a6)))))) (q (q (q (q (q (w 0xa9c210406d823e 0x8dc053827d06c2 0xaa03bc2ff04a2 0x5040a3811301f2) (w 0x20c127402b83a6 0x22c0fa81c7041e 0x3340718025017e 0x9dc08982a901a6)) (q (w 0xb5c16c8141028e 0xcdc1bb81d30006 0x1e6053801b0626 0x941ff81070081) (w 0x33410c80310686 0x7140bc817701a6 0x79c03c814b0386 0x14c18280a703c6))) (q (q (w 0xc9c168837706ba 0x154024801b062a 0x10612080770472 0xea201ac0950069) (w 0x334057815d0356 0x3fc01280ce80f3 0x20e18a834300da 0x6c1688387060d)) (q (w 0x8400b82410082 0xff405f40958002 0xe92051c0e502de 0xedc05380d180f2) (w 0x9421740e38042 0x38c16181290526 0x10405381e3012a 0xc4c19b80770472)))) (q (q (q (w 0x15402482410036 0xd0a020c0170002 0x2fa03bc18b0326 0x44c06681c90326) (w 0xdaa04ac141028e 0x51c0e740bf8412 0x94140808b05b6 0x5ca071c0d3019a)) (q (w 0x44c03b81770282 0x92412580e3023a 0x104207cc1d3062a 0x52c0bc81770226) (w 0x95c10e821b0056 0x2fc20581d301f2 0x7f420381268057 0x5dc01582a90686))) (q (q (w 0xd841d3842f02f2 0x8dc053835504f2 0xdbc18a800300a6 0xc4c19b82d106ee) (w 0xae021801b00aa 0x1ee0bc817700f5 0x50404a811301c5 0x60c03d814b05ae)) (q (w 0xc0158239014e 0x154189833703a6 0x4b2015c0430036 0x256118807b807a) (w 0x17e04a805f058d 0x25605b80830199 0xe601d80390109 0x92c07281690069))))) (q (q (q (q (w 0xe9c12b83990046 0x78c0c18427085e 0xcd419581ef03e2 0x102a011c0a7069e) (w 0x14c11b8279017e 0xd6168836f00aa 0x941d2806d00f1 0x8c1db80a7085e)) (q (w 0xdbc18983370056 0x154001831505a2 0x90400d802100a6 0x10400080170086) (w 0x25407880d08077 0x8c1db80a707ee 0xdbc18983370056 0x154001831505a2))) (q (q (w 0x90400d802100a6 0x10400080170086 0xe4012403b8076 0x5a40b68321019e) (w 0xec0a0814b0146 0xcdc01580a70046 0xc18a831306de 0x4029805505a2)) (q (w 0x90400d80170086 0x2c41a140178082 0x5e40bb8023819a 0x29c09f814b0386) (w 0x5bc1af4025862a 0x8dc0d7402b8492 0xe6151818305fe 0xe3c0b380990721)))) (q (q (q (w 0x1060d8839a8077 0xec1dd81d9076e 0xb6c13682cb0222 0xc1c1d4817d02de) (w 0x3d401dc17505fe 0x102c1ff8225044e 0x52c01a81010472 0xa8c0298093014e)) (q (w 0xcd41a780250072 0xbe418a835d070e 0x1a403281530002 0xf1a012c13f00d6) (w 0x8a01cc055014a 0x52c0bc81770226 0xc540538023827e 0x194035803903a6))) (q (q (w 0x1e61f580d280db 0x1e406582150405 0xaa4072816b0572 0xd541d380f70732) (w 0x29c0f18183084e 0xddc0f781f100da 0xc541a782f906f6 0x1ac15180530072)) (q (w 0xc402f406d80ca 0x3bc0b5808280bf 0xef4065807a80f3 0x5bc16d826d058e) (w 0xc40be80e502d6 0x79c112822701ea 0x8e420583ff0126 0xd4080814b0046)))))))) (q (q (q (q (q (q (q (w 0xd740e9813f014e 0xd2c19a832705f2 0x1b40298315069e 0x401c80250546) (w 0x904035806900ca 0xb6a00bc0170042 0xed2010c15502e2 0x7cc02d40258612)) (q (w 0x19c168403583c2 0x9840f0805b841e 0xf341cd406d84ca 0x98402d407b874a) (w 0x54067405b84ca 0xc341d440198032 0xcfc10d82ce8107 0x1ee03d83b6810b))) (q (q (w 0x2161ab82470109 0xeda04ac1ab0705 0xbe204cc3a90616 0x53c0f582bd0286) (w 0x29c11d823d03a2 0x50c13280028147 0x8f40a780a303d6 0x16c00140a3814e)) (q (w 0x28c024805503ce 0x95a02dc0a70032 0x8e4052c3a7048e 0x14c168836f00b6) (w 0x405380190146 0x19418a4019802e 0xef4065805e80b7 0xc1c11880f50062)))) (q (q (q (w 0x17e1878349064a 0xd3407a803b058d 0xee18783330126 0xbfc1db804105f5) (w 0xec11981290592 0x2c418b803700be 0x4fc053810102a6 0xea40f383130652)) (q (w 0xc3c199809303c6 0x29c03c8320806f 0xb6c13680368083 0xda412e820f049a) (w 0x1040f3838706f6 0x4b201bc13f03c6 0xb6c01e826d0076 0x5f41de816f0196))) (q (q (w 0x8ac11480f50062 0x10405880370442 0x78c0f380690126 0x14c053813f02a6) (w 0xccc19282d1070e 0x124187834d0692 0xde12f841c8063 0x29411c81e70062)) (q (w 0xb441b78053014e 0x1240e983150046 0x1ac05383c70296 0x400c813f0072) (w 0x26403d4001802e 0x5e12e826304ca 0x80a00cc04700a1 0x51401040238012))))) (q (q (q (q (w 0xc60a280b28043 0xe4a01cc0430005 0x27c1cb403b8776 0x6600c823c8083) (w 0xb42000c0c90001 0x4d40d2404780d6 0x102028c1d703ba 0x82c134405f80a6)) (q (w 0x13c1c940798412 0xe7a04cc23b0127 0x4bc0ed409f8002 0x6140bf81a50147) (w 0x17c028c30b00a2 0x26404f823b02ca 0x75c0d0812e814b 0x2941db40a783ba))) (q (q (w 0x5e41a340a58752 0xf9c1d940b182ee 0x6b405bc3b50167 0x9412e82230452) (w 0xb6c13580b68197 0x940658297049a 0xd0a05bc06904ba 0x48c13680bd0042)) (q (w 0xd5c16381ad0236 0x8611182210452 0x46c1ed81090591 0x5dc0bc8343031e) (w 0xb6c136826f0296 0x4fc0108297049a 0xc5400080b7060a 0xcec023837500f2)))) (q (q (q (w 0x8e4007806b03a6 0x4fc034823b0092 0xe5a007c0a5074a 0x3c1db4021812e) (w 0xb9412c8210801f 0xafc0c082ad04b6 0x941da8397036a 0xbec11d80530372)) (q (w 0x974007802505ee 0x58c1e0839a80f3 0x79c0bc8330816f 0x4ac08c818b039e) (w 0x21c04e838d06f2 0x9940298397060a 0xebc017807304c2 0xe7c0b180b700da))) (q (q (w 0x8ec11c80450002 0x3c052809900f2 0x164002400f876e 0x4402d400580ae) (w 0x4fc023814f047a 0x7ac214405780d6 0x46c0054059847a 0x94046817b06e6)) (q (w 0xa5c03d801705fe 0x18402c805d04ba 0xe4c049823d042e 0xb8a005c00f048e) (w 0xc540a1814d02ee 0x5e11e81eb04d6 0x43202cc0b70749 0x2ca02dc3a90796)))))) (q (q (q (q (q (w 0xed401282b7063e 0x1b4095808480db 0xc4c1bd83370176 0xe3408c806705a2) (w 0x58c1cb805b013a 0x8f40248055074a 0x164132833f042e 0x91c12e8001073e)) (q (w 0xec2033c00f0016 0xed401283f907ce 0xcc0c3808080db 0x4ac157838d05fa) (w 0x19c0368085058e 0x86c128823d008a 0x99419f82170426 0x3c123825d00b2))) (q (q (w 0xe7c0b1839700b6 0xce00583a50002 0x16c019830500d9 0x3c1238397067e) (w 0x16413283a502c6 0x9740058001073e 0x3b40c983308067 0x5440e781cb0282)) (q (w 0x2240bd805306ca 0x504081833080b7 0xd9400e83b3038e 0xbec1da82bb0312) (w 0x16c17f830505ee 0x2541d4817b0112 0x994019805304aa 0x91c12e83a500b2)))) (q (q (q (w 0x41cf800b001e 0xdd4168823c8067 0x91c14b8269042e 0xdbc02b836c80b7) (w 0x1a4035805b017e 0xc54132836280af 0x59402880650776 0xf1c11e83a90022)) (q (w 0x15c029825506ca 0xe7c019806b027e 0x3c12380010016 0x6dc0d980e88017) (w 0x2e00583b6801f 0x43a019c0550071 0xac16d4039855a 0x53405582f904de))) (q (q (w 0xe2015c23d029e 0xf8c16240398612 0x3ec1724057850a 0xa9409b82ad01c2) (w 0xd400c405b8612 0xf0200cc25303de 0x41cf83a902be 0x35c0ae40358736)) (q (w 0x1c4047838c80cf 0x19c103801f005a 0xeba016c23d03be 0xf04016806783c6) (w 0xe6c0f681bb006a 0xe9402e823d0482 0x9141c9809300c2 0xb6000839f0016))))) (q (q (q (q (w 0x752002c0050805 0x56409a830b030a 0xe7c1d481650356 0xeec02840358002) (w 0x59401a83a500d2 0xd6000839f0752 0x8441d782a505a5 0x96c12882590306)) (q (w 0xed40128039026e 0x2740c3838d06f2 0xe5c18a8077010e 0x14c02a80330806) (w 0x3ac03780450086 0xe7c1d2816302b2 0xac11d40258002 0xacc00b83428057))) (q (q (w 0xecc05781f5050e 0xb640a083d102b6 0xbc02d83b50056 0xe940b1815901d6) (w 0x164031821704a2 0x6c012823b047a 0xd4000839f0482 0x8f4033800b005a)) (q (w 0xd4120801b004a 0xaa00bc02d0016 0xd1a012c403008a 0x4e410782db05c2) (w 0xd1a01cc1f504d6 0x46c16d814b02de 0x87c166826d04e6 0xe420583ff044a)))) (q (q (q (w 0x10e1ae81d3027e 0x5e4028c0a90295 0xed4182804280b3 0x16401c83b300ae) (w 0xb4409f81ed03ce 0x10e0fc805503a6 0x16413583f90071 0x8e405f840b027e)) (q (w 0x4fc1b281f90086 0xb441b7805503a6 0xc14117838a8073 0xa3c14683b5055e) (w 0xa406a83b3071a 0xebc03a81f101b2 0xe7c02280390486 0xd9401081ed0002))) (q (q (w 0x84012802b027e 0x4fc034806506ca 0xd4120801b002e 0x2c000839f005a) (w 0x72c09080768017 0x24200bc08b039e 0x2c400b4025807e 0x2c1db40178232)) (q (w 0x77409a81a28017 0x42405e40298802 0x8f400482008057 0x7941d0400983ca) (w 0x8f41168022805b 0xdec0f481f7056a 0xcf41a0831306b6 0x42405e83370676))))))) (q (q (q (q (q (q (w 0xee416e82250506 0x6441e1806505e6 0xc0c120801b0002 0x5410040238016) (w 0x3c20c401583e6 0xd613583f8801f 0x5600a80330479 0xea41da83bb0265)) (q (w 0xe6049823c8067 0x99c01c806f0029 0x8403940158016 0x8f401fc04500a6) (w 0x2c13383af005e 0xe9401c8163002a 0x72200ac001073e 0x740c6840d070a))) (q (q (w 0xbe41fd83b2803b 0x5440a1801107a2 0x10e107817b06ca 0x31c1d982b1077d) (w 0xcc1d48405015e 0xe6c0b1800b0086 0x97c11b8217067e 0x10e005826704c6)) (q (w 0x11402980210805 0x99c0b180430476 0x10e1d280150016 0xd9416b81410039) (w 0xd1411b830302f6 0x2c12f8263042e 0x44219804a803b 0x83c11b841f001a)))) (q (q (q (w 0x2c131825f042e 0x97c10b833f0726 0x10c00a800b04c6 0xcfa006c0430132) (w 0x98c12f8217003a 0x341cf40158016 0x4c41d6400d8002 0xc0c17f83950756)) (q (w 0x5c1c6401d8602 0xc541cb83cb013a 0x6c201800303a6 0x114024805300aa) (w 0x1bc006823d0482 0x17c11e400382c6 0xc041d483b50266 0x2c0b180030606))) (q (q (w 0xf12001c039074a 0x36a01cc36702f6 0xa009c013015a 0x85c19f404383c6) (w 0x25c06280048097 0xe5c0cf83e50312 0x12a002c16305ba 0x31c1d9404b83ea)) (q (w 0x894179818902ae 0xe4002804b06b2 0x6c0b1806f042e 0x10409983b4800b) (w 0x2b201cc1630752 0xb0417c83d3000e 0x7d411a80c1041e 0x3841d9820501be))))) (q (q (q (q (w 0x4ec1e882a5005e 0xed404183af00c6 0xe412980330752 0x58c10b81df05ce) (w 0xeca003c01b03da 0x1c073816307a2 0x2c1208043000a 0x160b18003001a)) (q (w 0xb940d080fd01d1 0x38406083f303aa 0xebc01782a507aa 0xea41da813b03c6) (w 0x1417f83030602 0xc128800b02c6 0x9040268392800b 0x4ec18681d4800f))) (q (q (w 0xaac07383f3076a 0xe6c1e881a90766 0xe4c1d4805d02be 0x340018005000e) (w 0xf6409940078016 0xebc152815f0856 0xc041da83930752 0x7b40f180070606)) (q (w 0x3400580050482 0xe94001823703be 0xc540e980168007 0x25c1e5801b071a) (w 0x100c1cb8241013a 0x114024805300aa 0x17c11d40058476 0xc041d483b50266)))) (q (q (q (w 0x2c0b180050606 0x262002c003001a 0xe7c1d280050006 0x84c0ff40038002) (w 0x19417c802d041e 0xc035823f0012 0x16005826304be 0xe0408580250399)) (q (w 0xd405e40078322 0xc8c19b8027000e 0xc4c109821d066a 0x15419f8315061e) (w 0x4fc1b283dd047a 0x98c12f8069002a 0x2c035800500ca 0xf5a003c0030002))) (q (q (w 0x8f40a782170022 0xd0c0ce83508013 0x4407982f9062a 0xfc004400d816a) (w 0x1941d4802f02ca 0xebc03080070726 0x4fc12f8263000a 0xc005806900d6)) (q (w 0x53410b800c800b 0x1e09f823d029e 0xea401081650805 0x11402980930013) (w 0x9040118065000e 0x2c034806b000a 0x241c940058006 0x98c0f3820e800f)))))) (q (q (q (q (q (w 0x11c11c800b04be 0x2600180050476 0x8c003c045000d 0x105c11d80530012) (w 0x27c0018069000a 0x8f4137814e800b 0x14c003839e8013 0x1a40008009001b)) (q (w 0x18417482db0606 0xc09f80050016 0x36006823a802b 0x5e1ed802b05e9) (w 0x5c0ce81990685 0x9d413e82d50152 0x14200dc01d054e 0x6640eb834302ea))) (q (q (w 0xb7400b8189033a 0x7c1018213067e 0xcdc00d8165007e 0x15411b83150626) (w 0x94417f813f0002 0x6401081f1082a 0x54032806b0482 0xc0058069000a)) (q (w 0x78c11e8393073e 0x5e00180610002 0xe22003c053000d 0xa940ee80dd02ca) (w 0xf409e83b50276 0xea403e807f0076 0xffc12b8027015e 0xc8c1ed80b90216)))) (q (q (q (w 0xbac1a1835d06de 0xbe418a830f05ba 0x5d407982db0062 0x2410b80a10022) (w 0x1c11e814f029a 0xe7c12882ff027e 0x1a40358001002e 0x2c00283010606)) (q (w 0x54032824100c2 0xc0c030800d0006 0x2c0018069000a 0x68c05140018002) (w 0x26c014818502fe 0x1614f839e8007 0xa7c0d340078002 0xec03483a48013))) (q (q (w 0x4ec0ee800b87a2 0x30c009400d82ca 0x4ec006818502fe 0xa641ce400d82ca) (w 0xdf2001c1650006 0x594053800300d2 0x1c00681650016 0xe00082910726)) (q (w 0xdc2005c12f01bd 0x5fc061800b005e 0x5940068003030a 0xe4c0008291000e) (w 0xa641da40038766 0x2600480008017 0x4001830d0015 0xc14a80008007))))) (q (q (q (q (w 0x7540d4839a8007 0x4ec02e83a502be 0xa641da800700c2 0x9c411e400d8002) (w 0x340014011878e 0x57c0608012801b 0x4c03083a48027 0x1409780010522)) (q (w 0x5fc0c283f30002 0x108a002c003001a 0xe741d181a902be 0xa641bf805d00c2) (w 0xc3400180090002 0x2001c3a9000a 0xfbc17940058022 0x260cb82670482))) (q (q (w 0xc2415d828b07cd 0x360008291076e 0x4600082950765 0x107c01b400d801a) (w 0x85c0f5842d0482 0x13c11e823b03be 0x4e000829d0522 0xbc0078163079d)) (q (w 0xa441d780130726 0x414e80c704fe 0x8e415e827a801f 0x52410782d503ce) (w 0xbb4179841305de 0x103c1c081090622 0x1ac032805505a2 0xe940c883dd000a)))) (q (w 0xe6a002c30304fe 0x418182910012 0x1c0648005001e 0xe0088003001a) (w 0x1800b0001 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok798412 : (runProg 5 (evenMask 217) (s798412,get4 s798412 0) p798412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h11 h28 h33 h42 h43 h44 h48 h58 h59 h62 h112 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u126 := (R (R (R Z4139 u48 48) u62 62) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4041 u48 48) u90 90) u112 112)
  have u50 := (R (R (R Z4133 u48 48) u112 112) u114 114)
  have u60 := (R (R (R Z4138 u48 48) u112 112) u124 124)
  have good : Claims4 f s798412 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1842 u44 44) u164 164),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z723,Z2610,Z723,Z723⟩,⟨(R u21 Z1131 21),(R u60 Z3269 60),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u126 Z1536 126),Z3868,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z155,(R u37 Z1960 37),Z155,Z155⟩,⟨Z883,Z2679,Z883,Z883⟩,⟨Z1196,Z3328,Z1196,Z1196⟩,⟨Z1580,Z4030,Z1580,Z1580⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R Z377 u136 136),(R Z377 u136 136)⟩,⟨Z967,(R Z2858 u117 117),Z967,Z967⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3519,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z1620⟩,⟨⟨(R u43 (R u11 Z522 11) 43),(R u43 Z2395 43),(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,⟨Z1041,(R u57 Z3124 57),Z1041,Z1041⟩,⟨Z1426,Z3663,Z1426,Z1426⟩,(R u42 Z1723 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1873 37),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,(R (R Z2618 u59 59) u179 179),Z780,Z780⟩,⟨(R u21 Z1142 21),(R u126 Z3292 126),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1553,Z3895,Z1553,Z1553⟩⟩,⟨⟨Z184,(R u37 Z1972 37),Z184,Z184⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R Z2777 u53 53) u62 62),(R u50 (R u26 Z901 26) 50),(R u50 (R u26 Z901 26) 50)⟩,⟨Z1201,Z3384,Z1201,Z1201⟩,⟨Z1585,(R (R Z4070 u48 48) u112 112),Z1585,Z1585⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R u37 Z2284 37),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨Z989,(R Z2881 u184 184),Z989,Z989⟩,⟨(R u26 Z1305 26),Z3545,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R (R Z1628 u28 28) u160 160)⟩,⟨⟨(R u43 (R u11 Z531 11) 43),(R Z2406 u48 48),(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3214,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z3696,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u42 Z1730 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z799 u48 48),Z2647,(R Z799 u48 48),(R Z799 u48 48)⟩,⟨Z1182,Z3318,Z1182,Z1182⟩,⟨Z1560,Z3919,Z1560,Z1560⟩⟩,⟨⟨(R Z272 u5 5),(R Z2032 u48 48),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z941,Z2811,Z941,Z941⟩,⟨Z1215,Z3428,Z1215,Z1215⟩,⟨Z1589,Z4110,Z1589,Z1589⟩⟩,⟨⟨(R u42 Z477 42),Z2329,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2907,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z3602,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩,Z1634⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u50 Z2557 50),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R (R Z3234 u59 59) u191 191),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u21 Z1462 21),Z3752,(R u21 Z1462 21),(R u21 Z1462 21)⟩,(R u43 Z1773 43)⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R u37 Z1911 37),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z806,(R u60 (R u50 Z2658 50) 60),Z806,Z806⟩,⟨Z1190,Z3323,Z1190,Z1190⟩,⟨Z1566,Z3969,Z1566,Z1566⟩⟩,⟨⟨Z359,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z359,Z359⟩,⟨Z954,(R Z2832 u53 53),Z954,Z954⟩,⟨Z1223,Z3501,Z1223,Z1223⟩,⟨Z1597,Z4150,Z1597,Z1597⟩⟩,⟨⟨Z496,(R u126 Z2365 126),Z496,Z496⟩,⟨Z1035,(R u57 Z2927 57),Z1035,Z1035⟩,⟨(R (R (R Z1390 u75 75) u89 89) u123 123),Z3645,(R (R (R Z1390 u75 75) u89 89) u123 123),(R (R (R Z1390 u75 75) u89 89) u123 123)⟩,Z1656⟩,⟨⟨Z671,(R (R (R u50 Z2565 50) u58 58) u178 178),Z671,Z671⟩,⟨(R Z1102 u150 150),(R (R Z3259 u123 123) u125 125),(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R u26 Z1511 26),Z3823,(R u26 Z1511 26),(R u26 Z1511 26)⟩,Z1818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1844 u44 44) u164 164),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u11 Z736 11),Z2613,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u21 Z1133 21),(R u60 Z3271 60),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1540,Z3871,Z1540,Z1540⟩⟩,⟨⟨Z160,(R u37 Z1969 37),Z160,Z160⟩,⟨(R u26 Z894 26),Z2680,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1197,Z3351,Z1197,Z1197⟩,⟨Z1582,Z4050,Z1582,Z1582⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R (R (R (R Z2270 u106 106) u107 107) u112 112) u124 124),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z969,Z2874,Z969,Z969⟩,⟨(R u57 (R u26 Z1245 26) 57),Z3521,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z1621⟩,⟨⟨(R u43 (R u11 Z525 11) 43),(R u43 Z2399 43),(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,⟨(R u21 Z1044 21),(R (R Z3129 u53 53) u62 62),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1428,Z3665,Z1428,Z1428⟩,(R u50 (R u42 Z1726 42) 50)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1875 37),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R (R Z2641 u113 113) u123 123),Z785,Z785⟩,⟨(R u21 Z1143 21),(R u126 Z3294 126),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1556,Z3906,Z1556,Z1556⟩⟩,⟨⟨Z185,(R u37 Z1973 37),Z185,Z185⟩,⟨(R u50 (R u26 Z903 26) 50),(R u126 Z2793 126),(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨Z1202,Z3385,Z1202,Z1202⟩,⟨Z1586,Z4072,Z1586,Z1586⟩⟩,⟨⟨(R u26 Z473 26),(R u37 Z2285 37),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z995,(R Z2882 u184 184),Z995,Z995⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z3547,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,(R (R Z1629 u28 28) u160 160)⟩,⟨⟨(R u43 (R u11 Z532 11) 43),(R u57 (R u50 Z2490 50) 57),(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,⟨Z1076,Z3215,Z1076,Z1076⟩,⟨(R u21 Z1452 21),Z3742,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u50 (R u42 Z1732 42) 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1907 37),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z800 u48 48),(R u50 Z2648 50),(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1187,Z3319,Z1187,Z1187⟩,⟨Z1561,(R (R Z3931 u48 48) u112 112),Z1561,Z1561⟩⟩,⟨⟨Z287,(R Z2033 u48 48),Z287,Z287⟩,⟨Z943,Z2813,Z943,Z943⟩,⟨Z1217,Z3469,Z1217,Z1217⟩,⟨Z1591,(R (R Z4134 u48 48) u112 112),Z1591,Z1591⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u42 Z2336 42),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2910,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1341,Z3603,Z1341,Z1341⟩,Z1647⟩,⟨⟨(R Z612 u75 75),(R u50 Z2560 50),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u21 Z1081 21),(R (R Z3236 u59 59) u191 191),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1470 u157 157),Z3756,(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R u43 Z1774 43)⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R u37 Z1913 37),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z809,(R u50 Z2660 50),Z809,Z809⟩,⟨Z1191,Z3325,Z1191,Z1191⟩,⟨Z1569,(R (R Z3972 u48 48) u112 112),Z1569,Z1569⟩⟩,⟨⟨Z370,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z370,Z370⟩,⟨(R Z957 u17 17),Z2837,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1226,Z3505,Z1226,Z1226⟩,Z1598⟩,⟨⟨(R u43 (R u11 Z516 11) 43),(R u126 Z2375 126),(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,⟨Z1037,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z1037,Z1037⟩,⟨(R (R (R Z1391 u75 75) u89 89) u123 123),Z3649,(R (R (R Z1391 u75 75) u89 89) u123 123),(R (R (R Z1391 u75 75) u89 89) u123 123)⟩,Z1657⟩,⟨⟨Z681,(R (R (R u50 Z2566 50) u58 58) u178 178),Z681,Z681⟩,⟨(R u85 Z1107 85),(R (R Z3260 u123 123) u125 125),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u26 Z1512 26),Z3825,(R u26 Z1512 26),(R u26 Z1512 26)⟩,Z1822⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1867,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z748 u143 143),(R (R Z2615 u59 59) u179 179),(R Z748 u143 143),(R Z748 u143 143)⟩,⟨(R u21 Z1140 21),(R u60 Z3282 60),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u126 Z1541 126),Z3872,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z163,(R u37 Z1970 37),Z163,Z163⟩,⟨(R u26 Z897 26),Z2692,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1199,Z3372,Z1199,Z1199⟩,⟨Z1583,(R (R Z4056 u48 48) u112 112),Z1583,Z1583⟩⟩,⟨⟨Z459,(R (R (R (R Z2272 u106 106) u107 107) u112 112) u124 124),Z459,Z459⟩,⟨Z970,Z2875,Z970,Z970⟩,⟨(R u57 Z1248 57),Z3522,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z1622⟩,⟨⟨(R u43 (R u11 Z528 11) 43),(R u43 Z2400 43),(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,⟨(R u21 Z1050 21),(R u126 (R Z3208 u125 125) 126),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1437,Z3668,Z1437,Z1437⟩,(R u42 Z1727 42)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1879 37),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z789,(R Z2643 u113 113),Z789,Z789⟩,⟨(R u85 Z1159 85),(R u126 Z3305 126),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1557,(R (R Z3909 u48 48) u112 112),Z1557,Z1557⟩⟩,⟨⟨Z186,Z2023,Z186,Z186⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u126 Z2794 126),(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1206,Z3388,Z1206,Z1206⟩,⟨Z1587,Z4075,Z1587,Z1587⟩⟩,⟨⟨(R u42 Z474 42),(R u37 Z2290 37),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2884 u184 184),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z3598,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩,(R (R Z1631 u28 28) u160 160)⟩,⟨⟨(R u11 Z533 11),(R u50 Z2547 50),(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u21 Z1077 21),(R (R Z3232 u59 59) u191 191),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u21 Z1455 21),Z3745,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z1765⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R u37 Z1908 37),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R Z803 u48 48),(R u60 (R u50 Z2649 50) 60),(R Z803 u48 48),(R Z803 u48 48)⟩,⟨Z1188,Z3321,Z1188,Z1188⟩,⟨Z1562,Z3946,Z1562,Z1562⟩⟩,⟨⟨(R Z323 u5 5),Z2043,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z945,(R Z2829 u53 53),Z945,Z945⟩,⟨Z1219,Z3471,Z1219,Z1219⟩,⟨Z1592,(R (R Z4137 u48 48) u112 112),Z1592,Z1592⟩⟩,⟨⟨(R u42 (R u26 Z479 26) 42),(R u42 Z2347 42),(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,⟨Z1023,(R u57 Z2923 57),Z1023,Z1023⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3613,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,Z1654⟩,⟨⟨(R Z613 u75 75),(R (R (R u50 Z2562 50) u58 58) u178 178),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u21 Z1084 21),(R (R Z3237 u59 59) u191 191),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1500,Z3757,Z1500,Z1500⟩,(R u43 Z1782 43)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u37 Z1914 37),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z814,(R u60 (R u50 Z2661 50) 60),Z814,Z814⟩,⟨Z1193,Z3326,Z1193,Z1193⟩,⟨Z1571,Z3977,Z1571,Z1571⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R Z375 u136 136),(R Z375 u136 136)⟩,⟨(R Z959 u17 17),Z2839,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1228,Z3506,Z1228,Z1228⟩,Z1606⟩,⟨⟨(R u43 (R u11 Z519 11) 43),Z2382,(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,⟨Z1038,(R u57 Z3117 57),Z1038,Z1038⟩,⟨(R (R (R Z1393 u75 75) u89 89) u123 123),Z3651,(R (R (R Z1393 u75 75) u89 89) u123 123),(R (R (R Z1393 u75 75) u89 89) u123 123)⟩,Z1658⟩,⟨⟨Z687,(R (R (R u50 Z2567 50) u58 58) u178 178),Z687,Z687⟩,⟨(R u85 Z1109 85),(R (R Z3263 u123 123) u125 125),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1524 u62 62),Z3854,(R Z1524 u62 62),(R Z1524 u62 62)⟩,Z1825⟩⟩⟩,⟨⟨⟨⟨Z35,Z1868,Z35,Z35⟩,⟨Z777,(R (R Z2616 u59 59) u179 179),Z777,Z777⟩,⟨(R u21 Z1141 21),(R (R Z3288 u48 48) u62 62),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u126 Z1546 126),Z3892,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z165,(R u37 Z1971 37),Z165,Z165⟩,⟨(R u50 (R u26 Z898 26) 50),Z2753,(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1200,Z3375,Z1200,Z1200⟩,⟨Z1584,Z4061,Z1584,Z1584⟩⟩,⟨⟨(R u42 Z466 42),(R u37 Z2278 37),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z971,(R Z2880 u184 184),Z971,Z971⟩,⟨(R u26 Z1294 26),Z3524,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R (R Z1627 u28 28) u160 160)⟩,⟨⟨(R u43 (R u11 Z530 11) 43),(R u43 Z2401 43),(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3211,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1444 u90 90) u124 124),Z3670,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R u50 (R u42 Z1729 42) 50)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z794,(R Z2645 u123 123),Z794,Z794⟩,⟨(R u85 Z1168 85),Z3317,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1558,Z3918,Z1558,Z1558⟩⟩,⟨⟨Z187,Z2030,Z187,Z187⟩,⟨Z936,Z2806,Z936,Z936⟩,⟨Z1213,Z3427,Z1213,Z1213⟩,⟨Z1588,(R (R Z4105 u48 48) u112 112),Z1588,Z1588⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z2299 u41 41) u173 173),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2885 u184 184),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z3601,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,(R (R Z1632 u28 28) u160 160)⟩,⟨⟨Z565,(R u50 Z2551 50),Z565,Z565⟩,⟨(R u21 Z1078 21),(R (R Z3233 u59 59) u191 191),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),Z3749,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u43 Z1770 43)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1910 37),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z804,(R u50 Z2651 50),Z804,Z804⟩,⟨Z1189,Z3322,Z1189,Z1189⟩,⟨Z1563,(R (R Z3952 u48 48) u112 112),Z1563,Z1563⟩⟩,⟨⟨(R Z326 u5 5),(R u42 Z2135 42),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z946,(R Z2830 u53 53),Z946,Z946⟩,⟨Z1221,Z3500,Z1221,Z1221⟩,⟨Z1596,(R (R Z4140 u48 48) u112 112),Z1596,Z1596⟩⟩,⟨⟨Z486,(R (R Z2353 u48 48) u62 62),Z486,Z486⟩,⟨Z1024,(R u57 Z2925 57),Z1024,Z1024⟩,⟨(R (R Z1388 u75 75) u89 89),Z3644,(R (R Z1388 u75 75) u89 89),(R (R Z1388 u75 75) u89 89)⟩,Z1655⟩,⟨⟨(R Z614 u75 75),(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u21 Z1085 21),(R (R Z3258 u123 123) u125 125),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u26 Z1501 26),Z3817,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R Z1788 u33 33)⟩⟩,⟨⟨⟨Z141,(R u37 Z1959 37),Z141,Z141⟩,⟨Z815,(R u60 (R u50 Z2662 50) 60),Z815,Z815⟩,⟨Z1194,Z3327,Z1194,Z1194⟩,⟨Z1573,(R (R Z4025 u48 48) u112 112),Z1573,Z1573⟩⟩,⟨⟨(R Z376 u136 136),(R u43 (R u11 Z2188 11) 43),(R Z376 u136 136),(R Z376 u136 136)⟩,⟨(R Z962 u17 17),Z2840,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3517,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z1608⟩,⟨⟨(R u43 (R u11 Z521 11) 43),(R u43 Z2394 43),(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,⟨Z1040,(R u57 Z3118 57),Z1040,Z1040⟩,⟨Z1425,Z3661,Z1425,Z1425⟩,Z1712⟩,⟨⟨Z691,Z2594,Z691,Z691⟩,⟨(R u21 Z1130 21),Z3264,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u126 Z1530 126),Z3866,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z1839 u44 44) u164 164)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p798412 ok798412)
